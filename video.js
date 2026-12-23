/* 从视频的声音里数击发次数，算射速。全部在本机浏览器里跑，不上传。
   这个文件同时当页面脚本和后台线程（Worker）用：前半是算法，后半是页面。

   算法：
   1. 找出响的几段（连发段）。
   2. 每 0.5 毫秒看一次 24 个频段的响度变化，得到“哪一刻有东西突然响了”。
   3. 看这种变化每隔多久重复一次（自相关），得到大致的间隔。
   4. 按这个间隔一发一发往后跟（动态规划），跟出来的平均声音当样板，再跟一遍，直到不变。
   5. 射速 = 间隔个数 ÷ 首尾时间差；再和第 3 步的结果互相核对，给出可信度。 */
(function (root) {
  'use strict';

  var CFG = {
    hop: 0.0005, win: 256,
    bands: 24, fLo: 150, fHi: 14000, bandMin: 190,
    diff: 0.003,                       // 和 3 毫秒前比响度
    rpsMin: 5, rpsMax: 75, sub: 0.75, subLow: 0.45, altDiff: 2.6,
    extA: 0.8, extB: 2.5,              // 响的一段前后再多听这么久，免得手机压低音量后把后半段漏掉
    dropDb: 15,                        // 比最响处低这么多以内算“在连发”
    gap: 0.22, minLen: 0.12,           // 间隔小于 0.22 秒并成一段
    maxLen: 20, maxSegs: 8
  };

  /* ---------- 傅里叶变换：左右声道塞进实部、虚部，一次算两路 ---------- */
  var N = CFG.win, COS = new Float64Array(N / 2), SIN = new Float64Array(N / 2), REV = new Uint16Array(N), HANN = new Float64Array(N);
  (function () {
    var bits = Math.log2(N), i, j, r;
    for (i = 0; i < N / 2; i++) { COS[i] = Math.cos(2 * Math.PI * i / N); SIN[i] = Math.sin(2 * Math.PI * i / N); }
    for (i = 0; i < N; i++) { for (r = 0, j = 0; j < bits; j++) r |= ((i >> j) & 1) << (bits - 1 - j); REV[i] = r; HANN[i] = 0.5 - 0.5 * Math.cos(2 * Math.PI * i / N); }
  })();
  function fft(re, im) {
    var i, j, k, t, size, half, step, c, s, a, b;
    for (i = 0; i < N; i++) { j = REV[i]; if (j > i) { t = re[i]; re[i] = re[j]; re[j] = t; t = im[i]; im[i] = im[j]; im[j] = t; } }
    for (size = 2; size <= N; size <<= 1) {
      half = size >> 1; step = N / size;
      for (i = 0; i < N; i += size) for (j = 0, k = 0; j < half; j++, k += step) {
        c = COS[k]; s = SIN[k]; var p = i + j, q = p + half;
        a = re[q] * c + im[q] * s; b = im[q] * c - re[q] * s;
        re[q] = re[p] - a; im[q] = im[p] - b; re[p] += a; im[p] += b;
      }
    }
  }

  /* ---------- 1. 响的段落 ---------- */
  function level(chs, sr) {
    var h = Math.round(0.005 * sr), n = Math.floor(chs[0].length / h), out = new Float32Array(n);
    for (var i = 0; i < n; i++) {
      var s = 0;
      for (var c = 0; c < chs.length; c++) { var x = chs[c], prev = i ? x[i * h - 1] : 0; for (var k = i * h; k < (i + 1) * h; k++) { var d = x[k] - 0.95 * prev; prev = x[k]; s += d * d; } }  // 压低低频，风声、脚步不算响
      out[i] = 10 * Math.log10(s / h / chs.length + 1e-11);
    }
    return { db: out, step: h / sr };
  }
  function findSegments(chs, sr, drop, L) {
    L = L || level(chs, sr); var db = L.db, n = db.length, sm = new Float32Array(n), i, k, hi = -200;
    for (i = 0; i < n; i++) { var s = 0, m = 0; for (k = Math.max(0, i - 3); k <= Math.min(n - 1, i + 3); k++) { s += Math.pow(10, db[k] / 10); m++; } sm[i] = 10 * Math.log10(s / m); if (sm[i] > hi) hi = sm[i]; }
    var sorted = Array.prototype.slice.call(sm).sort(function (a, b) { return a - b; }), floor = sorted[Math.floor(n * 0.1)] || -110;
    if (hi < -75) return { segs: [], level: L, silent: true };
    var thr = Math.max(hi - (drop || CFG.dropDb), floor + 0.45 * (hi - floor)), raw = [], cur = null;
    for (i = 0; i < n; i++) if (sm[i] >= thr) { var t = i * L.step; if (cur && t - cur[1] <= CFG.gap) cur[1] = t + L.step; else { cur = [t, t + L.step]; raw.push(cur); } }
    var dur = chs[0].length / sr;
    var segs = raw.filter(function (q) { return q[1] - q[0] >= CFG.minLen; }).map(function (q) { return [Math.max(0, q[0] - 0.03), Math.min(dur, q[1] + 0.03)]; });
    segs.sort(function (a, b) { return (b[1] - b[0]) - (a[1] - a[0]); });
    segs = segs.slice(0, CFG.maxSegs).sort(function (a, b) { return a[0] - b[0]; });
    return { segs: segs, level: L, silent: false };
  }

  /* ---------- 2. 各频段的突然变响 ---------- */
  function novelty(chs, sr, from, to, coreA, coreB, useHop) {
    var len = to - from, hop = useHop || Math.max(CFG.hop, len / 18000), F = Math.floor(len / hop), two = chs.length > 1;
    var B0 = [], edges = [], b, i, k;
    for (i = 0; i <= CFG.bands; i++) edges.push(CFG.fLo * Math.pow(CFG.fHi / CFG.fLo, i / CFG.bands));
    for (i = 0; i < CFG.bands; i++) {
      var lo = edges[i], hi = Math.max(edges[i + 1], lo + CFG.bandMin), k0 = Math.ceil(lo * N / sr), k1 = Math.ceil(hi * N / sr);
      if (k0 < 1) k0 = 1; if (k1 > N / 2) k1 = N / 2;
      if (k1 > k0) B0.push([k0, k1, lo]);
    }
    var nb = B0.length, B = two ? nb * 2 : nb, E = []; for (b = 0; b < B; b++) E.push(new Float32Array(F));
    var env = new Float32Array(F), re = new Float64Array(N), im = new Float64Array(N), x = chs[0], y = two ? chs[1] : null, P = new Float64Array(N / 2 + 1), Q = new Float64Array(N / 2 + 1), max = 0;
    for (var f = 0; f < F; f++) {
      var s0 = Math.round((from + f * hop) * sr) - N / 2;
      for (i = 0; i < N; i++) { var p = s0 + i, ok = p >= 0 && p < x.length; re[i] = ok ? x[p] * HANN[i] : 0; im[i] = ok && two ? y[p] * HANN[i] : 0; }
      fft(re, im);
      for (k = 1; k < N / 2; k++) {
        var a = re[k], c = im[k], d = re[N - k], e = im[N - k];
        var lr = a + d, li = c - e, rr = c + e, ri = d - a;
        P[k] = (lr * lr + li * li) / 4; Q[k] = (rr * rr + ri * ri) / 4;
      }
      var show = 0;
      for (b = 0; b < nb; b++) {
        var sp = 0, sq = 0; for (k = B0[b][0]; k < B0[b][1]; k++) { sp += P[k]; sq += Q[k]; }
        E[b][f] = sp; if (two) E[nb + b][f] = sq;
        if (sp > max) max = sp; if (sq > max) max = sq;
        if (B0[b][2] >= 350 && B0[b][2] < 5000) show += sp + sq;
      }
      env[f] = Math.sqrt(show);
    }
    var c0 = Math.max(0, Math.round((coreA - from) / hop)), c1 = Math.min(F, Math.round((coreB - from) / hop));
    var L = Math.max(1, Math.round(CFG.diff / hop)), eps = max * 1e-6 + 1e-12, M = [];
    for (b = 0; b < B; b++) {
      var g = E[b], m = new Float32Array(F), mean = 0, sd = 0;
      for (f = 0; f < F; f++) g[f] = Math.log10(g[f] + eps);
      for (f = L; f < F; f++) m[f] = g[f] - g[f - L];
      for (f = c0; f < c1; f++) mean += m[f];
      mean /= c1 - c0; for (f = c0; f < c1; f++) sd += (m[f] - mean) * (m[f] - mean);
      sd = Math.sqrt(sd / (c1 - c0)) + 0.02; for (f = 0; f < F; f++) m[f] = (m[f] - mean) / sd;
      M.push(m);
    }
    return { M: M, F: F, hop: hop, env: env, c0: c0, c1: c1 };
  }

  /* ---------- 3. 每隔多久重复一次 ---------- */
  function acf(nv, l0, l1, w) {
    var out = new Float32Array(l1 + 1), M = nv.M, F = nv.F, W = 0;
    for (var b = 0; b < M.length; b++) {
      var wb = w ? w[b] : 1; if (wb <= 0) continue; W += wb;
      var m = M[b];
      for (var l = l0; l <= l1; l++) { var s = 0, n = F - l; for (var f = 0; f < n; f++) s += m[f] * m[f + l]; out[l] += wb * s / n; }
    }
    for (var i = l0; i <= l1; i++) out[i] /= W || 1;
    return out;
  }
  function peakNear(r, c, tol, l0, l1) {
    var a = Math.max(l0 + 1, Math.floor(c * (1 - tol))), z = Math.min(l1 - 1, Math.ceil(c * (1 + tol))), best = -1, v = -9;
    for (var i = a; i <= z; i++) if (r[i] >= r[i - 1] && r[i] >= r[i + 1] && r[i] > v) { v = r[i]; best = i; }
    return best;
  }
  function refine(r, i) { var a = r[i - 1], b = r[i], c = r[i + 1], d = a - 2 * b + c; return d < 0 ? i + 0.5 * (a - c) / d : i; }
  function findPeriod(nv, wantRps) {
    var h = nv.hop, ls = Math.max(3, Math.round(0.0028 / h)), l0 = Math.max(2, Math.floor(1 / CFG.rpsMax / h)), l1 = Math.min(Math.ceil(1 / CFG.rpsMin / h), Math.floor(nv.F * 0.45));
    if (l1 <= l0 + 4) return null;
    var r = acf(nv, ls, l1, null), best = -1, i, k;
    if (wantRps) best = peakNear(r, 1 / wantRps / h, 0.12, l0, l1);
    else {
      for (i = l0 + 1; i < l1; i++) if (r[i] >= r[i - 1] && r[i] >= r[i + 1] && (best < 0 || r[i] > r[best])) best = i;
      if (best < 0) return null;
      /* 两倍、三倍间隔也会重复，取最短的那个；真正的间隔处相关只会略低 */
      for (k = 5; k >= 2; k--) { var c = peakNear(r, best / k, 0.05, l0, l1); if (c > 0 && r[c] >= CFG.sub * r[best]) { best = c; break; } }
    }
    if (best < 0) return null;
    /* 说话、马达嗡嗡声也有规律，但它们在更短的间隔（每秒 75 次以上）上重复得更明显；连发不会 */
    function toneOf(i) { var v = 0; for (var k = 2; k <= 8; k++) { var c = i / k; if (c >= l0 || c <= ls + 1) continue; var q = peakNear(r, c, 0.06, ls, l1); if (q > 0) v = Math.max(v, r[q] / r[i]); } return v; }
    var out = { P: refine(r, best), r: r[best], maybe: [], tone: toneOf(best) };
    if (!wantRps) for (k = 2; k <= 3; k++) { var h2 = peakNear(r, best / k, 0.05, l0, l1); if (h2 > 0 && r[h2] >= CFG.subLow * r[best]) out.maybe.push({ P: refine(r, h2), r: r[h2], tone: toneOf(h2) }); }
    return out;
  }

  /* ---------- 4. 一发一发跟 ---------- */
  function track(nv, P) {
    var M = nv.M, F = nv.F, h = nv.hop, B = M.length, pre = Math.round(0.002 / h), post = Math.min(Math.round(0.012 / h), Math.floor(P * 0.6)), T = pre + post;
    var tm = [], z = new Float32Array(F), f, b, i, j, k, beats = null, prev = null, s = new Float32Array(F);
    for (b = 0; b < B; b++) for (f = 0; f < F; f++) if (M[b][f] > 0) z[f] += M[b][f];
    var lo = Math.max(2, Math.floor(P * 0.72)), hi = Math.ceil(P * 1.38), pen = new Float32Array(hi + 1);
    for (k = lo; k <= hi; k++) { var q = Math.log(k / P); pen[k] = 110 * q * q; }
    var cost = 0.3;                      // 每多认一发要付的代价，免得在回声里一直往后数
    for (var it = 0; it < 8; it++) {
      var mean = 0, sd = 0; for (f = 0; f < F; f++) mean += z[f]; mean /= F; for (f = 0; f < F; f++) sd += (z[f] - mean) * (z[f] - mean); sd = Math.sqrt(sd / F) || 1;
      for (f = 0; f < F; f++) s[f] = Math.min((z[f] - mean) / sd, 5);
      var D = new Float32Array(F), back = new Int32Array(F).fill(-1), end = 0;
      for (i = 0; i < F; i++) {
        D[i] = s[i];
        for (k = lo; k <= hi && k <= i; k++) { var v = D[i - k] + s[i] - pen[k] - cost; if (v > D[i]) { D[i] = v; back[i] = i - k; } }
        if (D[i] > D[end]) end = i;
      }
      beats = []; for (i = end; i >= 0; i = back[i]) beats.push(i); beats.reverse();
      if (prev && prev.length === beats.length && beats.every(function (x, n) { return Math.abs(x - prev[n]) <= 1; })) break;
      prev = beats; cost = 0.35 * Math.max(0, median(beats.map(function (x) { return s[x]; })));
      if (beats.length < 3) break;
      var n2 = 0; tm = []; z = new Float32Array(F);
      for (b = 0; b < B; b++) {
        var t = new Float32Array(T), c = 0, m = M[b], avg = 0;
        for (j = 0; j < beats.length; j++) { var p = beats[j] - pre; if (p < 0 || p + T >= F) continue; c++; for (k = 0; k < T; k++) t[k] += m[p + k]; }
        tm.push(t); if (!c) continue;
        for (k = 0; k < T; k++) { t[k] /= c; avg += t[k]; } avg /= T;
        for (k = 0; k < T; k++) { t[k] -= avg; n2 += t[k] * t[k]; }
        for (f = pre; f < F - post; f++) { var u = 0; for (k = 0; k < T; k++) u += m[f - pre + k] * t[k]; z[f] += u; }
      }
    }
    /* 两头分数太低的不是击发（马达起转、回声），去掉 */
    var sc = beats.map(function (x) { return s[x]; }), med = median(sc);
    var edge = Math.min(6, Math.floor(beats.length * 0.3));
    function cutAt(k, list) { var o = 0; list.forEach(function (v) { o += v; }); return k < 0.45 * med && (k < 0.15 * med || o / list.length < 0.85 * med); }
    for (k = edge; k > 0; k--) if (cutAt(sc[k], sc.slice(0, k))) { beats.splice(0, k + 1); sc.splice(0, k + 1); break; }        // 两头中间断了一发、外面几下又偏弱的，不是同一串
    for (k = edge; k > 0; k--) { j = sc.length - 1 - k; if (cutAt(sc[j], sc.slice(j + 1))) { beats.length = sc.length = j; break; } }
    while (beats.length > 3 && sc[0] < 0.5 * med) { beats.shift(); sc.shift(); }
    while (beats.length > 3 && sc[sc.length - 1] < 0.5 * med) { beats.pop(); sc.pop(); }
    /* 声音太小的也去掉：停火后的回声里能对上样板，但响度差一大截 */
    var loud = beats.map(function (x) { var v = 0; for (var k = Math.max(0, x - pre); k < Math.min(F, x + post); k++) v = Math.max(v, nv.env[k]); return v; }), ml = median(loud);
    while (beats.length > 3 && loud[0] < 0.22 * ml) { beats.shift(); sc.shift(); loud.shift(); }
    while (beats.length > 3 && loud[loud.length - 1] < 0.22 * ml) { beats.pop(); sc.pop(); loud.pop(); }
    var fine = beats.map(function (x) { return x > 0 && x < F - 1 ? Math.max(x - 1, Math.min(x + 1, refine(z, x))) : x; });
    /* 单数发和双数发比响度、比声音样子：差很多，可能是把一发里的两声数成了两发（或者是双扇齿） */
    var alt = 1, diff = 0;
    if (beats.length >= 6) {
      var od = [], ev = []; loud.forEach(function (v, n) { (n % 2 ? od : ev).push(v); });
      var mo = median(od), me = median(ev); alt = Math.min(mo, me) / Math.max(mo, me);
      var dd = 0, nn = 0, half = beats.length / 2;
      for (b = 0; b < B; b++) for (k = 0; k < T; k++) {
        var so = 0, se = 0, qo = 0, qe = 0, co = 0, ce = 0;
        for (j = 0; j < beats.length; j++) { var pp = beats[j] - pre + k; if (pp < 0 || pp >= F) continue; var vv = M[b][pp]; if (j % 2) { so += vv; qo += vv * vv; co++; } else { se += vv; qe += vv * vv; ce++; } }
        if (co < 3 || ce < 3) continue;
        so /= co; se /= ce; dd += (so - se) * (so - se); nn += (qo / co - so * so) / (co - 1) + (qe / ce - se * se) / (ce - 1);
      }
      diff = nn > 0 ? dd / nn : 0;       // 约等于 1 表示单双没差别
    }
    var zm = 0, zs = 0; for (f = 0; f < F; f++) zm += z[f]; zm /= F; for (f = 0; f < F; f++) zs += (z[f] - zm) * (z[f] - zm);
    return { pos: fine, score: sc, med: med, alt: alt, diff: diff, tm: tm, pre: pre, T: T, zm: zm, zs: Math.sqrt(zs / F) || 1 };
  }
  function median(a) { var b = Array.prototype.slice.call(a).sort(function (x, y) { return x - y; }), n = b.length; return n ? (n % 2 ? b[n >> 1] : (b[n / 2 - 1] + b[n / 2]) / 2) : 0; }

  /* 从两头接着往外数：声音变小了，只要样子还对得上就算 */
  function extend(nv, tr, P) {
    var M = nv.M, F = nv.F, T = tr.T, pre = tr.pre, pos = tr.pos.map(function (x) { return x + nv.c0; }), before = [], after = [];
    if (tr.tm.length !== M.length) return { pos: pos, before: 0, after: 0 };
    function z(f) { if (f < pre || f + T - pre >= F) return -9; var s = 0; for (var b = 0; b < M.length; b++) { var m = M[b], t = tr.tm[b]; for (var k = 0; k < T; k++) s += m[f - pre + k] * t[k]; } return (s - tr.zm) / tr.zs; }
    function loud(f) { var v = 0; for (var k = Math.max(0, Math.round(f) - pre); k < Math.min(F, f + T - pre); k++) v = Math.max(v, nv.env[k]); return v; }
    [-1, 1].forEach(function (dir) {
      var list = dir < 0 ? pos.slice(0, 5) : pos.slice(-5).reverse(), at = list[0], p = list.length > 2 ? Math.abs(list[0] - list[list.length - 1]) / (list.length - 1) : P, ref = median(list.map(loud));
      for (var g = 0; g < 400; g++) {
        var best = -9, bi = -1, c = at + dir * p, w = Math.max(3, Math.round(p * 0.1)), vals = [];
        for (var f = Math.round(c) - w; f <= Math.round(c) + w; f++) { var v = z(f); vals.push(v); if (v > best) { best = v; bi = f; } }
        var l = bi >= 0 ? loud(bi) : 0;
        if (best < 0.6 * tr.med || l < 0.45 * ref) break;
        (dir < 0 ? before : after).push(bi); p = 0.8 * p + 0.2 * Math.abs(bi - at); at = bi; ref = 0.7 * ref + 0.3 * l;
      }
    });
    return { pos: before.reverse().concat(pos, after), before: before.length, after: after.length };
  }

  /* ---------- 5. 一段的结果 ---------- */
  function analyzeRange(chs, sr, from, to, wantRps, fixed, depth) {
    to = Math.min(to, from + CFG.maxLen);
    var out = { from: from, to: to, ok: false, shots: [], env: null, envStep: 0 };
    if (to - from < 0.1) return out;
    var dur = chs[0].length / sr, mid = novelty(chs, sr, from, to, from, to);
    out.env = mid.env; out.envStep = mid.hop;
    var pd = findPeriod(mid, wantRps); if (!pd) return out;
    if (!wantRps && pd.r < 0.05) return out;      // 完全看不出规律（风声、说话、安静）就不往下算，省时间
    var tr = track(mid, pd.P);
    if (!wantRps) {
      /* 一半、三分之一的间隔也有点像：试着按它数，每一发都差不多才算数 */
      pd.maybe.some(function (q) { var t2 = track(mid, q.P); if (t2.pos.length >= 8 && t2.diff < 1.8 && t2.alt > 0.72 && t2.med > 0.75 * tr.med) { pd = q; tr = t2; return true; } });
      if (tr.alt < 0.45) {               // 一重一轻差一倍多：轻的那声不是一发
        var pd2 = findPeriod(mid, 0.5 / (pd.P * mid.hop)); if (pd2) { pd = pd2; tr = track(mid, pd.P); }
      }
    }
    var n = tr.pos.length;
    if (n < 4) return out;
    if (!fixed && n >= 5) {
      var A = Math.max(0, from - CFG.extA), nv = novelty(chs, sr, A, Math.min(dur, to + CFG.extB), from, to, mid.hop), ex = extend(nv, tr, pd.P), add = ex.before + ex.after;
      if (add) {                         // 范围变了，按新范围整段重来一遍
        var f2 = Math.max(0, A + ex.pos[0] * nv.hop - 0.03), t2 = Math.min(dur, A + ex.pos[ex.pos.length - 1] * nv.hop + 0.05);
        if ((depth || 0) < 4) { var again = analyzeRange(chs, sr, f2, t2, wantRps, false, (depth || 0) + 1); if (again.ok && again.n >= n) return again; }
      }
    }
    out.alt = tr.alt; out.diff = tr.diff; out.score = tr.score;
    /* 显示用：把点挪到平均响度最高的位置，不影响间隔 */
    var off = 0, bv = -1, k, j; for (k = -Math.round(0.002 / mid.hop); k < Math.min(0.012 / mid.hop, pd.P * 0.6); k++) { var v = 0; for (j = 0; j < n; j++) { var q = Math.round(tr.pos[j]) + k; if (q >= 0 && q < mid.F) v += mid.env[q]; } if (v > bv) { bv = v; off = k; } }
    out.shots = tr.pos.map(function (x) { return from + (x + off) * mid.hop; });
    var t = out.shots, iv = []; for (k = 1; k < n; k++) iv.push(t[k] - t[k - 1]);
    out.n = n; out.dur = t[n - 1] - t[0]; out.rps = (n - 1) / out.dur; out.acfRps = 1 / (pd.P * mid.hop); out.r = pd.r; out.tone = pd.tone;
    var w = Math.min(5, Math.max(2, Math.floor((n - 1) / 3))), skip = n >= 9 ? 1 : 0, rate = [];   // 第一个间隔常偏长（马达刚起转），算快慢变化时不看
    for (k = skip; k + w < n; k++) rate.push([(t[k] + t[k + w]) / 2, w / (t[k + w] - t[k])]);
    out.rate = rate; out.first = rate.length ? rate[0][1] : out.rps; out.last = rate.length ? rate[rate.length - 1][1] : out.rps;
    out.best = rate.reduce(function (a, b) { return Math.max(a, b[1]); }, 0) || out.rps;
    /* 可信度：重复得明不明显、两种算法差多少、间隔匀不匀、有没有某一发特别弱 */
    var jit = []; for (k = 1; k < iv.length; k++) jit.push(Math.abs(iv[k] - iv[k - 1]) / (out.dur / (n - 1)));
    out.jitter = median(jit); out.agree = Math.abs(out.rps / out.acfRps - 1);
    var weak = tr.score.filter(function (x) { return x < 0.35 * tr.med; }).length / n;
    out.weak = weak;
    out.maybeDouble = !wantRps && n >= 8 && (tr.diff > CFG.altDiff || tr.alt < 0.7);
    var fast = out.rps > 45;             // 45 发/秒以上的枪很少，人声却常落在这里，要求更高
    if (pd.tone > 0.85 || pd.r < (n < 8 ? 0.2 : 0.1) || tr.med < 1.2 || out.jitter > 0.2) out.conf = 0;
    else if (n >= 8 && !out.maybeDouble && pd.tone < 0.6 && pd.r >= (fast ? 0.3 : 0.2) && out.agree < 0.03 && out.jitter < 0.05 && weak < 0.08) out.conf = 3;
    else if (pd.r >= (n < 10 && fast ? 0.3 : n < 10 || fast ? 0.22 : 0.12) && pd.tone < 0.7 && out.agree < 0.07 && out.jitter < 0.1 && weak < 0.2) out.conf = 2;
    else out.conf = 1;
    out.ok = out.conf > 0;
    return out;
  }
  function analyze(chs, sr) {
    var f = findSegments(chs, sr), good = [], tried = 0, dur = chs[0].length / sr;
    var t0 = Date.now();
    function add(q) {
      if (tried && Date.now() - t0 > 5000) return;        // 听了 5 秒还没结果就到此为止，手机上不让人干等
      var r = analyzeRange(chs, sr, q[0], q[1]); tried++; if (!r.ok) return;
      for (var i = 0; i < good.length; i++) {         // 往两头数以后可能和别的段重了，留发数多的
        var g = good[i], ov = Math.min(g.shots[g.n - 1], r.shots[r.n - 1]) - Math.max(g.shots[0], r.shots[0]);
        if (ov > 0.3 * Math.min(g.dur, r.dur)) { if (r.n * r.conf > g.n * g.conf) good[i] = r; return; }
      }
      good.push(r);
    }
    f.segs.forEach(add);
    if (!f.silent && !good.some(function (r) { return r.conf >= 2; })) {
      /* 枪声可能盖在别的声音下面：放低门槛再找，还不行就一小段一小段听 */
      findSegments(chs, sr, 26, f.level).segs.forEach(add);
      if (!good.some(function (r) { return r.conf >= 2; })) {
        var L = f.level, ws = [];
        for (var t = 0; t + 0.4 < dur; t += 0.7) { var a = Math.floor(t / L.step), z = Math.min(L.db.length, Math.floor((t + 1.4) / L.step)), v = 0; for (var k = a; k < z; k++) v += L.db[k]; ws.push([v / (z - a), t]); }
        ws.sort(function (a, b) { return b[0] - a[0]; }).slice(0, 16).forEach(function (w) { add([w[1], Math.min(dur, w[1] + 1.4)]); });       // 只听最响的 16 小段，手机上也不会等太久
      }
      var top = good.reduce(function (m, r) { return Math.max(m, r.conf); }, 0); if (top >= 2) good = good.filter(function (r) { return r.conf >= 2; });
    }
    good.sort(function (a, b) { return a.from - b.from; });
    var n = f.level.db.length, W = Math.min(900, n), ov = new Float32Array(W);
    for (var i = 0; i < n; i++) { var b = Math.floor(i * W / n); ov[b] = Math.max(ov[b], Math.pow(10, f.level.db[i] / 20)); }
    return { segs: good, tried: tried, silent: f.silent, overview: ov, dur: chs[0].length / sr };
  }

  root.RofCore = { analyze: analyze, analyzeRange: analyzeRange, findSegments: findSegments, CFG: CFG };
})(typeof self !== 'undefined' ? self : globalThis);

/* ---------- 自带的 AAC 解码器 ----------
   iPhone 上所有浏览器都用苹果的内核，它在 iOS 27 换过一次声音解码的实现，有的视频会读不出声音。
   这里自己解：电脑上测过的代码，就是手机上跑的代码。只管最常见的 AAC-LC（手机录像基本都是），
   别的格式抛错，由外面改用浏览器自带的解码。按 ISO/IEC 14496-3 写，码表取自公有领域的 JAAD。 */
(function (root) {
  'use strict';
  var BOOKS = [
    [[1,0,0,0,8,0,24,0,24,8,16], '141v0d131d1511170v1m0m121a0y162410040s1s1c0g181y0w1g1e0a1w0c1u0e0u210j1p1f1b0z0x1j1t190p0f070t1n1l0l010r1h1x250n270509231r0b030h1z1o0k0o1k2808200600221q0q0i021i26'],
    [[0,0,1,1,7,24,15,19,14], '141v0d1511130v171d0y0m1a161c120c1m1s04101y1w0w0g1e0s0e0u0a241g181u1b1t0j0x1p231z0p0t270f010b1j211n0l070h05030r1x1r191h0n091f1l0z251o0k1k000o0q28061q0i08201i022226'],
    [[1,0,0,4,2,6,3,5,15,15,8,9,3,3,5,2], '000r01090310040c0a0u0d0s13140v111i02051r1c070g190e1u060l0f0i0b1l1d0m16171a0x0y0j1v151s0w080h231f0t1j0p201g121m18240o0n0z211x260q271y1e1h0k1o1b1p1w1t28251z1n1k221q'],
    [[0,0,0,10,6,0,9,21,8,14,11,2], '140d11130v0r1000040u0s0c010a03091v171d151u1s1c1m0g0e160m0w1a120y1r1l191j0b0l050f0j0t070x1i020i061g241y181e1w1f231x0p0h210n1p0z271b1n1t1h1z250o20081o0k1k280q26221q'],
    [[1,0,0,4,4,0,4,12,12,12,18,10,4], '140v1d15131c0w0u1e0m161m120l1n0t1f0n1l0x1b0d1v11170c1g1w0s0e1u1a0y0o1o0k1k0b1t0p1j1x1p0f0j100425240318230r1h0z05191s0a0g0q02261i1q1y060i221r01071z0h27210920082800'],
    [[0,0,0,9,0,16,13,8,23,8,4], '141d13150v1e0w1c0u1l1n0n0l0m0x1m1b1f120t161k0o0k1o0e1w1u0y0c1g1a0s1v0d11171x0b0p1p1t1j0j0f1y1s0a0g190r2505031h230z1006021q0i0426220q241i18090h1r211z27070128080020'],
    [[1,0,2,1,0,4,5,10,14,15,8,4], '000801090h0a0g020p0b0i0o030j0q0c0x0d150r0k040w0y0l16051d140e0z0t0s170m1e0f0u061c101l111m181f0n1n1g19120v1k071h1a1o131b1p1q1i1j1r'],
    [[0,0,1,5,7,10,14,15,8,4], '090h080a010i000g020p0b0q0j0r0x0c0y0k0o030z0s16150l0d170t101804110w0m1e1d0e0u1f19141g05121l1m0n1h1n0f1a0v1i1o1c13061p1q1j1b1k071r'],
    [[1,0,2,1,0,4,3,8,11,20,31,38,32,14,4], '000d010e0r0f0q02140s0g13030t150h1h0u0i1i16041g1u0v0j171v271j050w1t0k180l2x1k1w282k062y0y190x1l3a0m2l261x292z073b1b1m1a083n2a0z1y2w2j2m3o3c300n2n2b1z1o1n1c402139313p1009413d2c4d1p320o3e3q202o110p4e421d222d33430a2p4f3m3r1q2e123f3g1r3z2f1e23342r4h1f442q4g453s1s2s240b4i2g4c3t252t3h0c46353i3u2u4j2h37472v2i363v383j3k3l3x4l3w484k494m4n3y4a4b4o'],
    [[0,0,0,3,8,14,17,25,31,41,22,8], '0e0f0r0s0d010g15140t160q020u1i0h1h001j1713031k0v1v0i1u1w181x1l280w291g27040j191y2a1m2b2l1a0x1z2y2m1t2k052x0k2z2n1n0y2c2o0l1b301o2031212p2d3b262e3c1c3a0z06323d1p3o0m2q333e2r3p223q103n1d3f2f2w1q2j412s423s0n403g07343r1e2335440843112t2g3t1r0o4e3h4f45244g464h1f2h393u3m4d091s3i4i12363j0p474j2u252i3v374k0a2v3z3w48490b4a3k3x4c384l3y3l4b4n0c4m4o'],
    [[0,0,0,2,6,7,16,59,55,95,43,6], '000i800h010z0j100k1g1h0y11021i1x0l1y121z1j1f032e2f13200m2g1k2h212w142v2x1l0n2c1v7p7n7o2y7q1w22041e2i2t7r7m7s153d1m2z2j3a7u3e3c7t3r0x0o237v3f7w487l304p162k567x3v3u1n2d7y5n3g24313h053w7z640p3t722l6l1o3x3i173y4b4c7j25322u4d2m3z3j0q4t064s4a4e26184f1p334u404v4g5a0r3b4w3k1q2n4r2759673468197k2o5c5b4h3l410g29071s5d66695r1b6a42354y4x6o5s0s28581r0u5q3m1t2p2q6q2a5e6p5t6b5u3s5f1a4i6r375075434j6s4z2r5g6n1c360t6d086c3n5v3o765p381d78770v4k2b6t456e442s1u515h5w797a46743p49094m4l5x6u536v5y393q4n7b5i5l0w52546g6f5k5j476x6h617c6w4q5z4o0a605762556i0d6y7d7e5m6z650b6j7f7g636m706k5o710e0c7h730f7i']
  ];
  var SFBOOK = [[1,0,1,3,2,4,3,5,4,6,6,6,5,8,4,7,3,7,46], '1o1n1p1m1q1l1r1k1s1j1t1u1i1v1h1w1g1x1f1y1e1d1z201c211b221a24232526191718271615281429132a122b110z2d0x100y2c0w2f2h0u0v2e0t0q0r0s0o2g0p0m0n2i0l0j030102002q2r2s2t2u392p2j2k2l2m2n2o2w333435363738322x2y2z30313a0608090a052v3c3b04070f0g0i0k0h0b0c0e0d'];
  var L96 = [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 64, 72, 80, 88, 96, 108, 120, 132, 144, 156, 172, 188, 212, 240, 276, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024];
  var L64 = [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 64, 72, 80, 88, 100, 112, 124, 140, 156, 172, 192, 216, 240, 268, 304, 344, 384, 424, 464, 504, 544, 584, 624, 664, 704, 744, 784, 824, 864, 904, 944, 984, 1024];
  var L48 = [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 48, 56, 64, 72, 80, 88, 96, 108, 120, 132, 144, 160, 176, 196, 216, 240, 264, 292, 320, 352, 384, 416, 448, 480, 512, 544, 576, 608, 640, 672, 704, 736, 768, 800, 832, 864, 896, 928, 1024];
  var L32 = L48.slice(0, -1).concat([960, 992, 1024]);
  var L24 = [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 52, 60, 68, 76, 84, 92, 100, 108, 116, 124, 136, 148, 160, 172, 188, 204, 220, 240, 260, 284, 308, 336, 364, 396, 432, 468, 508, 552, 600, 652, 704, 768, 832, 896, 960, 1024];
  var L16 = [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 100, 112, 124, 136, 148, 160, 172, 184, 196, 212, 228, 244, 260, 280, 300, 320, 344, 368, 396, 424, 456, 492, 532, 572, 616, 664, 716, 772, 832, 896, 960, 1024];
  var L8 = [0, 12, 24, 36, 48, 60, 72, 84, 96, 108, 120, 132, 144, 156, 172, 188, 204, 220, 236, 252, 268, 288, 308, 328, 348, 372, 396, 420, 448, 476, 508, 544, 580, 620, 664, 712, 764, 820, 880, 944, 1024];
  var S96 = [0, 4, 8, 12, 16, 20, 24, 32, 40, 48, 64, 92, 128], S48 = [0, 4, 8, 12, 16, 20, 28, 36, 44, 56, 68, 80, 96, 112, 128], S24 = [0, 4, 8, 12, 16, 20, 24, 28, 36, 44, 52, 64, 76, 92, 108, 128];
  var S16 = [0, 4, 8, 12, 16, 20, 24, 28, 32, 40, 48, 60, 72, 88, 108, 128], S8 = [0, 4, 8, 12, 16, 20, 24, 28, 36, 44, 52, 60, 72, 88, 108, 128];
  var LONG = [L96, L96, L64, L48, L48, L32, L24, L24, L16, L16, L16, L8, L8], SHORT = [S96, S96, S96, S48, S48, S48, S24, S24, S16, S16, S16, S8, S8];
  var TNSL = [31, 31, 34, 40, 42, 51, 46, 46, 42, 42, 42, 39, 39], TNSS = [9, 9, 10, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14];
  var RATES = [96000, 88200, 64000, 48000, 44100, 32000, 24000, 22050, 16000, 12000, 11025, 8000, 7350];

  function unpack(b) { var v = new Uint16Array(b[1].length / 2); for (var i = 0; i < v.length; i++) v[i] = parseInt(b[1].substr(i * 2, 2), 36); return { c: b[0], v: v }; }
  var HB = BOOKS.map(unpack), HSF = unpack(SFBOOK);
  /* 每本码表怎么把编号还原成 4 个或 2 个数：[几个数, 进制, 减去多少, 是否另有符号位] */
  var KIND = [null, [4, 3, 1, 0], [4, 3, 1, 0], [4, 3, 0, 1], [4, 3, 0, 1], [2, 9, 4, 0], [2, 9, 4, 0], [2, 8, 0, 1], [2, 8, 0, 1], [2, 13, 0, 1], [2, 13, 0, 1], [2, 17, 0, 1]];
  var P43 = new Float64Array(8192); (function () { for (var i = 0; i < 8192; i++) P43[i] = Math.pow(i, 4 / 3); })();

  /* 反变换：先做 DCT-IV（用一半长度的复数 FFT），再按对称关系展开成两倍长 */
  function Imdct(M) {
    var n = M / 2, bits = Math.round(Math.log2(n)), rev = new Uint16Array(n), c = new Float64Array(n / 2), s = new Float64Array(n / 2), tc = new Float64Array(n), ts = new Float64Array(n), re = new Float64Array(n), im = new Float64Array(n), u = new Float64Array(M), i, j;
    for (i = 0; i < n; i++) { for (var r = 0, k = 0; k < bits; k++) r |= ((i >> k) & 1) << (bits - 1 - k); rev[i] = r; tc[i] = Math.cos(Math.PI * (8 * i + 1) / (8 * M)); ts[i] = Math.sin(Math.PI * (8 * i + 1) / (8 * M)); }
    for (i = 0; i < n / 2; i++) { c[i] = Math.cos(2 * Math.PI * i / n); s[i] = Math.sin(2 * Math.PI * i / n); }
    return function (X, off, out) {
      var k, a, b, p, q, t, h = M / 2, g = 1 / M;
      for (k = 0; k < n; k++) { a = X[off + 2 * k]; b = X[off + M - 1 - 2 * k]; j = rev[k]; re[j] = a * tc[k] + b * ts[k]; im[j] = b * tc[k] - a * ts[k]; }
      for (var size = 2; size <= n; size <<= 1) {
        var half = size >> 1, step = n / size;
        for (i = 0; i < n; i += size) for (j = 0, k = 0; j < half; j++, k += step) {
          p = i + j; q = p + half; a = re[q] * c[k] + im[q] * s[k]; b = im[q] * c[k] - re[q] * s[k];
          re[q] = re[p] - a; im[q] = im[p] - b; re[p] += a; im[p] += b;
        }
      }
      for (k = 0; k < n; k++) { u[2 * k] = (re[k] * tc[k] + im[k] * ts[k]) * g; u[M - 1 - 2 * k] = -(im[k] * tc[k] - re[k] * ts[k]) * g; }
      for (t = 0; t < h; t++) out[t] = u[t + h];
      for (; t < 3 * h; t++) out[t] = -u[3 * h - 1 - t];
      for (; t < 4 * h; t++) out[t] = -u[t - 3 * h];
    };
  }
  function sine(n) { var w = new Float64Array(n); for (var i = 0; i < n; i++) w[i] = Math.sin(Math.PI / (2 * n) * (i + 0.5)); return w; }
  function kbd(n, alpha) {
    function i0(x) { var s = 1, t = 1; for (var k = 1; k < 60; k++) { t *= (x / (2 * k)) * (x / (2 * k)); s += t; if (t < 1e-14 * s) break; } return s; }
    var w = new Float64Array(n), sum = 0, a = [], i; for (i = 0; i <= n; i++) { var r = 2 * i / n - 1; a.push(i0(Math.PI * alpha * Math.sqrt(Math.max(0, 1 - r * r)))); sum += a[i]; }
    var run = 0; for (i = 0; i < n; i++) { run += a[i]; w[i] = Math.sqrt(run / sum); } return w;
  }
  var SHARED = null;
  function shared() { return SHARED || (SHARED = { ml: Imdct(1024), ms: Imdct(128), win: [{ l: sine(1024), s: sine(128) }, { l: kbd(1024, 4), s: kbd(128, 6) }] }); }

  function Decoder(cfg) {
    if (cfg.aot !== 2 || !(cfg.fi >= 0 && cfg.fi < 13) || cfg.small) throw new Error('AAC 类型 ' + cfg.aot + (cfg.small ? '/960' : ''));
    var sh = shared(), swbL = LONG[cfg.fi], swbS = SHORT[cfg.fi], tnsL = TNSL[cfg.fi], tnsS = TNSS[cfg.fi];
    var buf = null, pos = 0, end = 0, state = [], seed = 1, tmp = new Float64Array(2048), acc = new Float64Array(2048), stmp = new Float64Array(256);

    function bits(n) { var v = 0; while (n > 0) { var b = 8 - (pos & 7), t = n < b ? n : b; v = (v << t) | ((buf[pos >> 3] >> (b - t)) & ((1 << t) - 1)); pos += t; n -= t; } return v; }
    function huff(bk) {
      var code = 0, first = 0, index = 0, c = bk.c;
      for (var l = 0; l < c.length; l++) {
        code |= (buf[pos >> 3] >> (7 - (pos & 7))) & 1; pos++;
        if (code - c[l] < first) return bk.v[index + code - first];
        index += c[l]; first = (first + c[l]) << 1; code <<= 1;
      }
      throw new Error('码字不对');
    }
    function icsInfo() {
      var o = { seq: 0, shape: 0, max: 0, groups: [1], swb: swbL, short: false };
      bits(1); o.seq = bits(2); o.shape = bits(1);
      if (o.seq === 2) { o.short = true; o.swb = swbS; o.max = bits(4); var g = bits(7); for (var i = 6; i >= 0; i--) { if ((g >> i) & 1) o.groups[o.groups.length - 1]++; else o.groups.push(1); } }
      else { o.max = bits(6); if (bits(1)) throw new Error('带预测'); }
      if (o.max > o.swb.length - 1) throw new Error('频带数不对');
      return o;
    }
    function tnsData(info) {
      var t = [], nw = info.short ? 8 : 1;
      for (var w = 0; w < nw; w++) {
        var n = bits(info.short ? 1 : 2), fs = [], res = n ? bits(1) : 0;
        for (var f = 0; f < n; f++) {
          var o = { len: bits(info.short ? 4 : 6), order: bits(info.short ? 3 : 5), dir: 0, k: [] };
          if (o.order) { o.dir = bits(1); var cmp = bits(1), cb = 3 + res - cmp; for (var i = 0; i < o.order; i++) { var c = bits(cb); if (c & (1 << (cb - 1))) c -= 1 << cb; o.k.push(Math.sin(c / (((1 << (2 + res)) + (c >= 0 ? -0.5 : 0.5)) / (Math.PI / 2)))); } }
          fs.push(o);
        }
        t.push(fs);
      }
      return t;
    }
    function ics(info) {                            // 一个声道：分段、增益、频谱
      var gain = bits(8), ng, g, k, i, w; info = info || icsInfo(); ng = info.groups.length;
      var cb = new Uint8Array(ng * 64), sf = new Float64Array(ng * 64), esc = info.short ? 7 : 31, eb = info.short ? 3 : 5;
      for (g = 0; g < ng; g++) for (k = 0; k < info.max;) { var c = bits(4), len = 0, inc; if (c === 12) throw new Error('码表号不对'); while ((inc = bits(eb)) === esc) { len += esc; if (pos > end) throw new Error('数据不够'); } len += inc; if (k + len > info.max || (!len && pos > end)) throw new Error('分段不对'); for (i = 0; i < len; i++) cb[g * 64 + k++] = c; }
      var s = gain, is = 0, no = gain - 90, firstNoise = true;
      for (g = 0; g < ng; g++) for (k = 0; k < info.max; k++) {
        var b = cb[g * 64 + k], x = g * 64 + k;
        if (!b) continue;
        if (b >= 14) { is += huff(HSF) - 60; sf[x] = is; }
        else if (b === 13) { if (firstNoise) { firstNoise = false; no += bits(9) - 256; } else no += huff(HSF) - 60; sf[x] = no; }
        else { s += huff(HSF) - 60; if (s < 0 || s > 255) throw new Error('增益不对'); sf[x] = s; }
      }
      var pulse = null;
      if (bits(1)) { if (info.short) throw new Error('脉冲不对'); var np = bits(2) + 1, st = bits(6), at = info.swb[st]; if (at === undefined) throw new Error('脉冲不对'); pulse = []; for (i = 0; i < np; i++) { at += bits(5); pulse.push([at, bits(4)]); } }
      var tns = bits(1) ? tnsData(info) : null;
      if (bits(1)) throw new Error('带增益控制');
      var q = new Int32Array(1024), w0 = 0, swb = info.swb;
      for (g = 0; g < ng; g++) {
        for (k = 0; k < info.max; k++) {
          var bk = cb[g * 64 + k]; if (!bk || bk > 11) continue;
          var kd = KIND[bk], hb = HB[bk - 1], n = kd[0], bs = kd[1], sub = kd[2], sg = kd[3];
          for (w = 0; w < info.groups[g]; w++) {
            var a = (w0 + w) * 128 + swb[k], e = (w0 + w) * 128 + swb[k + 1];
            for (; a < e; a += n) {
              var v = huff(hb);
              for (i = n - 1; i >= 0; i--) { q[a + i] = v % bs - sub; v = (v / bs) | 0; }
              if (sg) {
                for (i = 0; i < n; i++) if (q[a + i] && bits(1)) q[a + i] = -q[a + i];
                if (bk === 11) for (i = 0; i < 2; i++) if (q[a + i] === 16 || q[a + i] === -16) { var m = 4; while (bits(1)) if (++m > 12) throw new Error('数值过大'); var z = (1 << m) + bits(m); q[a + i] = q[a + i] < 0 ? -z : z; }
              }
            }
          }
        }
        w0 += info.groups[g];
        if (pos > end) throw new Error('数据不够');
      }
      if (pulse) pulse.forEach(function (p) { if (p[0] < 1024) q[p[0]] += q[p[0]] > 0 ? p[1] : -p[1]; });
      var X = new Float64Array(1024); w0 = 0;
      for (g = 0; g < ng; g++) {
        for (k = 0; k < info.max; k++) {
          var bb = cb[g * 64 + k]; if (!bb || bb >= 14) continue;
          for (w = 0; w < info.groups[g]; w++) {
            var a1 = (w0 + w) * 128 + swb[k], e1 = (w0 + w) * 128 + swb[k + 1], y;
            if (bb === 13) { var en = 0; for (y = a1; y < e1; y++) { seed = (Math.imul(seed, 1664525) + 1013904223) | 0; X[y] = seed; en += seed * seed; } var sc = Math.pow(2, 0.25 * sf[g * 64 + k]) / Math.sqrt(en || 1); for (y = a1; y < e1; y++) X[y] *= sc; }
            else { var gn = Math.pow(2, 0.25 * (sf[g * 64 + k] - 100)); for (y = a1; y < e1; y++) { var qv = q[y]; if (qv) X[y] = (qv > 0 ? P43[qv] : -P43[-qv]) * gn; } }
          }
        }
        w0 += info.groups[g];
      }
      return { info: info, cb: cb, sf: sf, X: X, tns: tns };
    }
    function stereo(A, B, ms, used) {               // 和差立体声、强度立体声
      var info = A.info, w0 = 0;
      for (var g = 0; g < info.groups.length; g++) {
        for (var k = 0; k < info.max; k++) {
          var x = g * 64 + k, ca = A.cb[x], cb = B.cb[x], on = ms === 2 || (ms === 1 && used[x]);
          for (var w = 0; w < info.groups[g]; w++) {
            var a = (w0 + w) * 128 + info.swb[k], e = (w0 + w) * 128 + info.swb[k + 1], y;
            if (cb >= 14) { var sc = (cb === 15 ? 1 : -1) * (on ? -1 : 1) * Math.pow(0.5, 0.25 * B.sf[x]); for (y = a; y < e; y++) B.X[y] = A.X[y] * sc; }
            else if (on && ca < 13 && cb < 13) for (y = a; y < e; y++) { var m = A.X[y], s = B.X[y]; A.X[y] = m + s; B.X[y] = m - s; }
          }
        }
        w0 += info.groups[g];
      }
    }
    function tnsApply(c) {
      if (!c.tns) return;
      var info = c.info, nb = info.swb.length - 1, lim = Math.min(info.short ? tnsS : tnsL, info.max), maxOrd = info.short ? 7 : 12;
      c.tns.forEach(function (fs, w) {
        var bottom = nb;
        fs.forEach(function (f) {
          var top = bottom, ord = Math.min(f.order, maxOrd); bottom = Math.max(top - f.len, 0); if (!ord) return;
          var lpc = [1], i, m, b; for (m = 1; m <= ord; m++) { b = lpc.slice(); for (i = 1; i < m; i++) b[i] = lpc[i] + f.k[m - 1] * lpc[m - i]; b[m] = f.k[m - 1]; lpc = b; }
          var s = w * 128 + info.swb[Math.min(bottom, lim)], e = w * 128 + info.swb[Math.min(top, lim)], X = c.X, y, v;
          if (f.dir) for (y = e - 1; y >= s; y--) { v = X[y]; for (i = 1; i <= ord && y + i < e; i++) v -= lpc[i] * X[y + i]; X[y] = v; }
          else for (y = s; y < e; y++) { v = X[y]; for (i = 1; i <= ord && y - i >= s; i++) v -= lpc[i] * X[y - i]; X[y] = v; }
        });
      });
    }
    function synth(c, idx) {
      var st = state[idx] || (state[idx] = { shape: c.info.shape, ov: new Float64Array(1024) }), seq = c.info.seq, W = sh.win[c.info.shape], V = sh.win[st.shape], out = new Float32Array(1024), ov = st.ov, n, w;
      if (seq !== 2) {
        sh.ml(c.X, 0, tmp);
        if (seq === 3) { for (n = 0; n < 448; n++) tmp[n] = 0; for (; n < 576; n++) tmp[n] *= V.s[n - 448]; } else for (n = 0; n < 1024; n++) tmp[n] *= V.l[n];
        if (seq === 1) { for (n = 448; n < 576; n++) tmp[1024 + n] *= W.s[575 - n]; for (; n < 1024; n++) tmp[1024 + n] = 0; } else for (n = 0; n < 1024; n++) tmp[1024 + n] *= W.l[1023 - n];
        for (n = 0; n < 1024; n++) { out[n] = (ov[n] + tmp[n]) / 32768; ov[n] = tmp[1024 + n]; }
      } else {
        acc.fill(0);
        for (w = 0; w < 8; w++) { sh.ms(c.X, w * 128, stmp); var U = w ? W.s : V.s; for (n = 0; n < 128; n++) { acc[448 + w * 128 + n] += stmp[n] * U[n]; acc[576 + w * 128 + n] += stmp[128 + n] * W.s[127 - n]; } }
        for (n = 0; n < 1024; n++) { out[n] = (ov[n] + acc[n]) / 32768; ov[n] = acc[1024 + n]; }
      }
      st.shape = c.info.shape;
      return out;
    }
    function skipPce() {
      bits(4); bits(2); bits(4); var f = bits(4), s = bits(4), b = bits(4), l = bits(2), a = bits(3), c = bits(4), i;
      if (bits(1)) bits(4); if (bits(1)) bits(4); if (bits(1)) bits(3);
      for (i = 0; i < f + s + b; i++) bits(5); for (i = 0; i < l + a; i++) bits(4); for (i = 0; i < c; i++) bits(5);
      pos = (pos + 7) & ~7; i = bits(8); pos += i * 8;
    }
    return {
      reset: function () { state = []; },
      frame: function (u8) {
        buf = u8; pos = 0; end = u8.length * 8;
        var out = [], chans = [], id, n, a, b, i;
        while (true) {
          if (pos + 3 > end) throw new Error('数据不够');
          id = bits(3);
          if (id === 7) break;
          if (id === 0 || id === 3) { bits(4); a = ics(null); chans.push(a); }
          else if (id === 1) {
            bits(4); var info = null, ms = 0, used = null;
            if (bits(1)) { info = icsInfo(); ms = bits(2); if (ms === 3) throw new Error('立体声标记不对'); if (ms === 1) { used = new Uint8Array(info.groups.length * 64); for (n = 0; n < info.groups.length; n++) for (i = 0; i < info.max; i++) used[n * 64 + i] = bits(1); } }
            a = ics(info); b = ics(info);
            if (info) stereo(a, b, ms, used);
            chans.push(a, b);
          }
          else if (id === 4) { bits(4); a = bits(1); n = bits(8); if (n === 255) n += bits(8); if (a) pos = (pos + 7) & ~7; pos += n * 8; }
          else if (id === 5) skipPce();
          else if (id === 6) { n = bits(4); if (n === 15) n += bits(8) - 1; pos += n * 8; }
          else throw new Error('不认识的部分');
          if (pos > end) throw new Error('数据不够');
          if (chans.length > 16) throw new Error('声道太多');
        }
        for (i = 0; i < chans.length; i++) { tnsApply(chans[i]); out.push(synth(chans[i], i)); }
        return out;
      }
    };
  }

  /* 一口气解完。data 是一帧接一帧连着的，sizes 是每帧多长。坏帧用静音顶上，坏得多就算失败 */
  root.RofAac = {
    rates: RATES, Decoder: Decoder, Imdct: Imdct,
    decode: function (cfg, data, sizes) {
      var d = Decoder(cfg), n = sizes.length, L = new Float32Array(n * 1024), R = null, at = 0, bad = 0, badAt = [], why = '', got = 0;
      for (var i = 0; i < n; i++) {
        var o = null;
        try {
          if (sizes[i] > 0) o = d.frame(data.subarray(at, at + sizes[i]));
          if (o) o.forEach(function (c) { for (var j = 0; j < 1024; j++) if (!(Math.abs(c[j]) < 16)) throw new Error('声音大得不对'); });     // 数据坏了还能解出来的，会是离谱的巨响或 NaN
        } catch (e) { o = null; d.reset(); bad++; badAt.push(i); why = why || e.message; }
        at += sizes[i];
        if (!o || !o.length) continue;
        got++;
        var p = o.length > 2 ? 1 : 0;             // 多声道时第一个是中置，取后面的左右
        L.set(o[p], i * 1024);
        if (o[p + 1]) { if (!R) R = new Float32Array(n * 1024); R.set(o[p + 1], i * 1024); }
      }
      if (!got || bad > n * 0.1 + 2) throw new Error('坏帧 ' + bad + '/' + n + ' ' + why);
      return { ch: R ? [L, R] : [L], sr: RATES[cfg.fi], bad: bad, badAt: badAt, frames: n };
    }
  };
})(typeof self !== 'undefined' ? self : globalThis);

/* ---------- 打开视频，只取声音 ----------
   只读文件里声音那几小块，几百兆的视频也不用整个读进内存。
   先用上面自带的解码器；不是 AAC-LC 或解不开，再换浏览器自带的几种办法。每一步都记下来，失败时写给用户看。 */
(function (root) {
  'use strict';
  var RATES = root.RofAac.rates, MAXSEC = 120;
  function err(code, msg) { var e = new Error(msg || code); e.code = code; return e; }
  function why(e) { return e ? (e.name && e.name !== 'Error' ? e.name + ' ' : '') + (e.message || e) : '未知'; }

  /* ----- 读文件：分段读 → 换一种读法 → 整个读进来 ----- */
  function viaReader(blob) { return new Promise(function (ok, no) { var r = new FileReader(); r.onload = function () { ok(r.result); }; r.onerror = function () { no(r.error || new Error('FileReader')); }; r.readAsArrayBuffer(blob); }); }
  async function readBlob(blob) {
    var a = null, first = null;
    if (blob.arrayBuffer) { try { a = await blob.arrayBuffer(); } catch (e) { first = e; } }
    if (!a || a.byteLength < blob.size) { try { a = await viaReader(blob); } catch (e) { throw first || e; } }
    if (a.byteLength < blob.size) throw new Error('只读到 ' + a.byteLength + '/' + blob.size);
    return a;
  }
  function source(file, log) {
    var mem = null, noted = false, loading = null;
    function whole() { return loading || (loading = readAll().catch(function (e) { loading = null; throw e; })); }      // 几处同时要，也只读一遍
    async function readAll() {
      if (file.size > 400e6) throw err('read', '文件太大，没法整个读进来');
      var a;
      try { a = await readBlob(file); }
      catch (e) {
        log.push('整读失败 ' + why(e));
        var u = null;
        try { u = URL.createObjectURL(file); a = await (await fetch(u)).arrayBuffer(); if (!a.byteLength) throw new Error('空'); log.push('改用地址读'); }
        catch (e2) { log.push('地址读失败 ' + why(e2)); throw err('read', why(e)); }
        finally { if (u) URL.revokeObjectURL(u); }
      }
      mem = new Uint8Array(a); return mem;
    }
    return {
      size: file.size, whole: whole,
      get: async function (from, to) {
        to = Math.min(to, file.size);
        if (!mem) {
          try { return new Uint8Array(await readBlob(file.slice(from, to))); }
          catch (e) { if (!noted) { noted = true; log.push('分段读失败 ' + why(e)); } }
          await whole();
        }
        return mem.subarray(from, to);
      }
    };
  }

  /* ----- 拆 mp4 / mov ----- */
  function view(u) { return new DataView(u.buffer, u.byteOffset, u.byteLength); }
  function name4(v, p) { return String.fromCharCode(v.getUint8(p), v.getUint8(p + 1), v.getUint8(p + 2), v.getUint8(p + 3)); }
  function boxes(v, from, to, f) {
    while (from + 8 <= to) {
      var n = v.getUint32(from), h = 8;
      if (n === 1 && from + 16 <= to) { n = v.getUint32(from + 8) * 4294967296 + v.getUint32(from + 12); h = 16; } else if (n === 0) n = to - from;
      if (n < h || from + n > to) break;
      f(name4(v, from + 4), from + h, from + n, from); from += n;
    }
  }
  async function topBoxes(src) {                    // 只看每一大块的开头，不读内容
    var at = 0, out = [];
    while (at + 8 <= src.size && out.length < 20000) {
      var v = view(await src.get(at, at + 16)), n = v.getUint32(0), t = name4(v, 4), h = 8;
      if (n === 1 && v.byteLength >= 16) { n = v.getUint32(8) * 4294967296 + v.getUint32(12); h = 16; } else if (n === 0) n = src.size - at;
      if (n < h || !/^[\w \xa9.-]{4}$/.test(t)) break;
      out.push({ t: t, at: at, h: h, end: Math.min(src.size, at + n), short: at + n > src.size }); at += n;
    }
    return out;
  }
  function descLen(v, p) { var n = 0, b, i = 0; do { b = v.getUint8(p++); n = n * 128 + (b & 127); } while (b & 128 && ++i < 4); return [n, p]; }
  function aacConfig(v, from, to) {              // 在声音格式说明里找 esds，取出 AAC 的参数
    for (var p = from; p + 12 < to; p++) {
      if (v.getUint32(p) !== 0x65736473) continue;
      var q = p + 8, x, tag;
      while (q < to - 2) {
        tag = v.getUint8(q++); x = descLen(v, q); q = x[1];
        if (tag === 3) { var fl = v.getUint8(q + 2); q += 3 + (fl & 128 ? 2 : 0) + (fl & 32 ? 2 : 0); if (fl & 64) q += 1 + v.getUint8(q); }
        else if (tag === 4) { var oti = v.getUint8(q); if (oti !== 0x40 && oti !== 0x67) return { bad: '类型 0x' + oti.toString(16) }; q += 13; }
        else if (tag === 5) {
          var bit = q * 8, B = function (n) { var r = 0; while (n--) { r = r * 2 + ((v.getUint8(bit >> 3) >> (7 - (bit & 7))) & 1); bit++; } return r; };
          var aot = B(5); if (aot === 31) aot = 32 + B(6);
          var fi = B(4); if (fi === 15) { var hz = B(24); fi = RATES.indexOf(hz); }
          var ch = B(4);
          if (aot === 5 || aot === 29) { if (B(4) === 15) B(24); aot = B(5); if (aot === 31) aot = 32 + B(6); }     // 高频另存的那种，只解基础部分，时间不受影响
          return { aot: aot, fi: fi, ch: ch, small: B(1) === 1, asc: [q, q + x[0]] };
        }
        else q += x[0];
      }
      return null;
    }
    return null;
  }
  function parseMoov(v) {
    var info = { when: null, whenKind: '', tracks: [], trex: {} }, end = v.byteLength;
    boxes(v, 0, end, function (t, a, z) {
      if (t === 'mvhd') { var s = v.getUint8(a) ? v.getUint32(a + 4) * 4294967296 + v.getUint32(a + 8) : v.getUint32(a + 4); if (s > 3e9 && s < 1e10) { info.when = new Date((s - 2082844800) * 1000); info.whenKind = 'file'; } }
      if (t === 'mvex') boxes(v, a, z, function (t, a) { if (t === 'trex') info.trex[v.getUint32(a + 4)] = v.getUint32(a + 16); });
      if (t !== 'trak') return;
      var tk = { n: 0, con: 0, scn: 0 };
      (function walk(a, z, up) {
        boxes(v, a, z, function (t, a, z) {
          if (t === 'mdia' || t === 'minf' || t === 'stbl') walk(a, z, t);
          else if (t === 'tkhd') tk.id = v.getUint32(a + (v.getUint8(a) ? 20 : 12));
          else if (t === 'hdlr') { if (up === 'mdia') tk.type = name4(v, a + 8); }      // 苹果的 mov 在 minf 里还有一个 hdlr，说的是数据存哪，不能拿来判断是不是声音
          else if (t === 'stsd') { tk.fmt = v.getUint32(a + 4) ? name4(v, a + 12) : ''; if (tk.fmt === 'mp4a') tk.aac = aacConfig(v, a, z); }
          else if (t === 'stsz') { tk.size = v.getUint32(a + 4); tk.n = v.getUint32(a + 8); tk.sz = a + 12; }
          else if (t === 'stsc') { tk.sc = a + 8; tk.scn = v.getUint32(a + 4); }
          else if (t === 'stco' || t === 'co64') { tk.co = a + 8; tk.con = v.getUint32(a + 4); tk.wide = t === 'co64'; }
        });
      })(a, z, 'trak');
      if (tk.type === 'soun') info.tracks.push(tk);
    });
    /* 苹果相册写的拍摄时间，自带时区；转存、剪辑后也还在 */
    var m = null;
    for (var i = 0; i + 24 <= end && !m; i++) if (v.getUint8(i) === 50 && v.getUint8(i + 1) === 48 && v.getUint8(i + 4) === 45 && v.getUint8(i + 10) === 84) {
      var str = ''; for (var k = 0; k < 24; k++) str += String.fromCharCode(v.getUint8(i + k));
      m = str.match(/^(20\d\d)-(\d\d)-(\d\d)T(\d\d):(\d\d):(\d\d)([+-]\d\d):?(\d\d)/);
    }
    if (m) { info.when = { txt: m[2] + '-' + m[3] + ' ' + m[4] + ':' + m[5] + ':' + m[6], ms: Date.parse(m[1] + '-' + m[2] + '-' + m[3] + 'T' + m[4] + ':' + m[5] + ':' + m[6] + m[7] + ':' + m[8]) }; info.whenKind = 'shot'; }
    else if (info.when) { var d = info.when, p2 = function (x) { return (x < 10 ? '0' : '') + x; }; info.when = { txt: p2(d.getMonth() + 1) + '-' + p2(d.getDate()) + ' ' + p2(d.getHours()) + ':' + p2(d.getMinutes()) + ':' + p2(d.getSeconds()), ms: d.getTime() }; }
    return info;
  }
  function plan(v, tk, limit) {                     // 普通 mp4：声音每一小块在文件的哪里
    var runs = [], s = 0, sci = 0; limit = Math.min(limit, tk.n);      // 表里写了几帧就只取几帧
    for (var c = 0; c < tk.con && s < limit; c++) {
      while (sci + 1 < tk.scn && v.getUint32(tk.sc + (sci + 1) * 12) <= c + 1) sci++;
      var per = v.getUint32(tk.sc + sci * 12 + 4), at = tk.wide ? v.getUint32(tk.co + c * 8) * 4294967296 + v.getUint32(tk.co + c * 8 + 4) : v.getUint32(tk.co + c * 4), sizes = [], sum = 0;
      for (var i = 0; i < per && s < limit; i++, s++) { var n = tk.size || v.getUint32(tk.sz + s * 4); sizes.push(n); sum += n; }
      add(runs, at, sum, sizes);
    }
    return runs;
  }
  function add(runs, at, sum, sizes) {
    var last = runs[runs.length - 1];
    if (last && last.at + last.len === at && last.sizes.length < 4000) { last.len += sum; for (var i = 0; i < sizes.length; i++) last.sizes.push(sizes[i]); } else runs.push({ at: at, len: sum, sizes: sizes });
  }
  async function planFragments(src, tops, info, tk, limit) {        // 分片 mp4：每一片开头各有一张表
    var runs = [], s = 0;
    for (var i = 0; i < tops.length && s < limit; i++) {
      if (tops[i].t !== 'moof') continue;
      var mf = tops[i]; if (mf.end - mf.at > 20e6) continue;
      var v = view(await src.get(mf.at + mf.h, mf.end)), prev = mf.at;
      boxes(v, 0, v.byteLength, function (t, a, z) {
        if (t !== 'traf') return;
        var hd = null, at = 0;
        boxes(v, a, z, function (t, a) {
          if (t === 'tfhd') {
            var fl = v.getUint32(a) & 0xffffff, p = a + 8; hd = { id: v.getUint32(a + 4), base: v.getUint32(a) & 0x20000 ? mf.at : prev, size: info.trex[v.getUint32(a + 4)] || 0 };
            if (fl & 1) { hd.base = v.getUint32(p) * 4294967296 + v.getUint32(p + 4); p += 8; } if (fl & 2) p += 4; if (fl & 8) p += 4; if (fl & 16) hd.size = v.getUint32(p); at = hd.base;
          } else if (t === 'trun' && hd && hd.id !== tk.id) {           // 别的轨道：只算它占了多长，后面的轨道可能接着它
            var f0 = v.getUint32(a) & 0xffffff, n0 = v.getUint32(a + 4), q0 = a + 8, st = 0;
            if (f0 & 1) { at = hd.base + v.getInt32(q0); q0 += 4; } if (f0 & 4) q0 += 4;
            [256, 512, 1024, 2048].forEach(function (x) { if (f0 & x) st += 4; });
            if (f0 & 512) for (var k0 = 0; k0 < n0; k0++) at += v.getUint32(q0 + k0 * st + (f0 & 256 ? 4 : 0)); else at += n0 * hd.size;
            prev = at;
          } else if (t === 'trun' && hd) {
            var f = v.getUint32(a) & 0xffffff, n = v.getUint32(a + 4), q = a + 8, sizes = [], sum = 0;
            if (f & 1) { at = hd.base + v.getInt32(q); q += 4; } if (f & 4) q += 4;
            for (var k = 0; k < n && s < limit; k++, s++) { if (f & 256) q += 4; var z2 = hd.size; if (f & 512) { z2 = v.getUint32(q); q += 4; } if (f & 1024) q += 4; if (f & 2048) q += 4; sizes.push(z2); sum += z2; }
            add(runs, at, sum, sizes); at += sum; prev = at;
          }
        });
      });
    }
    return runs;
  }
  async function gather(src, runs) {
    var total = 0, sizes = [], i, k, short = false;
    runs.forEach(function (r) {                    // 先看大小合不合理；文件没传完的，只取到文件末尾
      for (var j = 0, n = 0; j < r.sizes.length; j++) {
        var z = r.sizes[j];
        if (z > 8191 || r.at < 0) throw new Error('一帧 ' + z + ' 字节');
        if (r.at + n + z > src.size) { short = true; break; }
        n += z; sizes.push(z);
      }
      r.len = n; total += n;
    });
    runs = runs.filter(function (r) { return r.len; });
    var data = new Uint8Array(total), at = 0;
    for (i = 0; i < runs.length; i += 6) {                 // 一次并着读 6 块
      var part = await Promise.all(runs.slice(i, i + 6).map(function (r) { return src.get(r.at, r.at + r.len); }));
      for (k = 0; k < part.length; k++) { data.set(part[k].subarray(0, runs[i + k].len), at); at += runs[i + k].len; }
    }
    return { data: data, sizes: sizes, short: short };
  }

  /* 打开：能拆出 AAC 就给 aac，拆不出也把已知的信息带回去 */
  async function open(file, log) {
    if (!file.size) throw err('empty');
    var src = source(file, log), out = { src: src, file: file, when: null, whenKind: '', aac: null, cut: false, fmt: '', hasTrack: null };
    var tops = await topBoxes(src), mv = tops.filter(function (b) { return b.t === 'moov'; })[0];
    log.push((file.type || '?') + ' ' + (file.size / 1e6).toFixed(1) + 'MB ' + (tops.slice(0, 6).map(function (b) { return b.t.trim(); }).join(',') || '不是 mp4'));
    out.alien = !tops.some(function (b) { return /^(ftyp|moov|mdat|wide|moof)$/.test(b.t); }) || (!mv && tops.some(function (b) { return b.t === 'meta'; }));      // 后一种是 HEIC 照片
    out.broken = !out.alien && (!mv || tops.some(function (b) { return b.short; }));
    if (!mv) return out;
    if (mv.end - mv.at > 80e6) { log.push('目录太大'); return out; }
    try { return await inside(src, tops, mv, out, log); }
    catch (e) { if (e.code === 'read') throw e; log.push('目录读不懂 ' + why(e)); out.aac = null; return out; }
  }
  async function inside(src, tops, mv, out, log) {
    var v = view(await src.get(mv.at + mv.h, mv.end)), info = parseMoov(v);
    out.when = info.when; out.whenKind = info.whenKind; out.hasTrack = info.tracks.length > 0;
    out.fmt = info.tracks.map(function (t) { return t.fmt; }).join('+');
    var ok = info.tracks.filter(function (t) { return t.aac && !t.aac.bad; }), tk = ok.filter(function (t) { return t.n; })[0] || ok[0];
    log.push('声音轨 ' + (out.fmt || '无') + (tk ? ' AAC' + tk.aac.aot + ' ' + (RATES[tk.aac.fi] || '?') + 'Hz ' + tk.aac.ch + '声道' : ''));
    if (!tk) return out;
    var limit = Math.ceil(MAXSEC * (RATES[tk.aac.fi] || 48000) / 1024), runs = tk.n ? plan(v, tk, limit) : [];
    if (tk.n < limit) runs = runs.concat(await planFragments(src, tops, info, tk, limit - tk.n));
    var got = await gather(src, runs);
    if (!got.sizes.length) { log.push('声音轨是空的'); return out; }
    out.short = got.short;
    out.cut = tk.n > limit || (!tk.n && got.sizes.length >= limit);
    out.aac = { cfg: { aot: tk.aac.aot, fi: tk.aac.fi, ch: tk.aac.ch, small: tk.aac.small }, data: got.data, sizes: got.sizes };
    log.push(got.sizes.length + ' 帧 ' + Math.round(got.data.length / 1024) + 'KB');
    return out;
  }

  /* ----- 备用：浏览器自带的解码 ----- */
  function adts(aac) {
    var c = aac.cfg, n = aac.sizes.length, out = new Uint8Array(aac.data.length + 7 * n), at = 0, o = 0;
    for (var i = 0; i < n; i++) { var s = aac.sizes[i], L = s + 7; out[o] = 0xff; out[o + 1] = 0xf1; out[o + 2] = ((c.aot - 1) & 3) << 6 | c.fi << 2 | c.ch >> 2; out[o + 3] = (c.ch & 3) << 6 | L >> 11; out[o + 4] = L >> 3 & 255; out[o + 5] = (L & 7) << 5 | 31; out[o + 6] = 0xfc; out.set(aac.data.subarray(at, at + s), o + 7); at += s; o += L; }
    return out.buffer;
  }
  function sysDecode(buf) {
    var A = root.OfflineAudioContext || root.webkitOfflineAudioContext; if (!A) return Promise.reject(new Error('没有音频接口'));
    return new Promise(function (ok, no) { var t = setTimeout(function () { no(new Error('超时')); }, 60000), done = function (f) { return function (x) { clearTimeout(t); f(x || new Error('解码失败')); }; }; var p = new A(2, 44100, 44100).decodeAudioData(buf, done(ok), done(no)); if (p && p.then) p.then(done(ok), done(no)); });
  }
  async function system(m, log) {
    var a = null;
    if (m.hasTrack === false && !m.broken) throw err('silent');
    if (m.aac && m.aac.cfg.ch && m.aac.cfg.aot < 5) { try { a = await sysDecode(adts(m.aac)); if (a.duration < 0.05) { a = null; log.push('系统解码一 太短'); } else log.push('系统解码一 可以'); } catch (e) { log.push('系统解码一 ' + why(e)); } }
    if (!a) {
      if (m.src.size > 300e6) throw err('big');
      try { var w = await m.src.whole(); a = await sysDecode(w.slice().buffer); m.cut = false; log.push('系统解码二 可以'); }
      catch (e) { if (e.code) throw e; log.push('系统解码二 ' + why(e)); throw err(m.broken || m.short ? 'broken' : m.alien && !/^(video|audio)\//.test(m.file.type) ? 'alien' : 'codec', why(e)); }
    }
    var ch = []; for (var c = 0; c < Math.min(2, a.numberOfChannels); c++) ch.push(new Float32Array(a.getChannelData(c)));
    var lim = MAXSEC * a.sampleRate; if (ch[0].length > lim) { ch = ch.map(function (x) { return x.slice(0, lim); }); m.cut = true; }
    return { ch: ch, sr: a.sampleRate };
  }
  root.RofMedia = { open: open, system: system, adts: adts, maxSec: MAXSEC, why: why };
})(typeof self !== 'undefined' ? self : globalThis);

/* ---------- 后台线程：算的时候页面不卡 ---------- */
if (typeof document === 'undefined' && typeof self !== 'undefined' && typeof self.postMessage === 'function' && self.RofCore) {
  self.onmessage = function (ev) {
    var m = ev.data, out, move = [];
    try {
      if (m.cmd === 'aac') { var p = self.RofAac.decode(m.cfg, m.data, m.sizes); out = { pcm: p, res: self.RofCore.analyze(p.ch, p.sr) }; move = p.ch.map(function (c) { return c.buffer; }); }
      else if (m.cmd === 'load') out = self.RofCore.analyze(m.ch, m.sr);
      else out = self.RofCore.analyzeRange(m.ch, m.sr, m.from, m.to, m.rps, true);
      self.postMessage({ job: m.job, out: out }, move);
    } catch (e) { self.postMessage({ job: m.job, err: e && e.message || String(e) }); }
  };
  self.postMessage({ ready: 1 });
}

/* ---------- 页面 ---------- */
if (typeof document !== 'undefined') (function () {
  'use strict';
  var $ = function (id) { return document.getElementById(id); };
  var SRC = document.currentScript && document.currentScript.src;
  var COLORS = ['#0071e3', '#d96f00', '#1a8a4a', '#8a4fd8', '#c2335a', '#0a8a94'];
  var dragging = false, items = [], seq = 0, worker = null, jobs = {}, jobSeq = 0;

  /* 后台线程：一进这一页就开，免得在外面信号差的时候才去下载；4 秒没动静就改在页面里算 */
  var alive = false;
  function lost() { if (worker) { worker.onerror = null; worker.terminate(); } worker = false; var old = jobs; jobs = {}; Object.keys(old).forEach(function (k) { old[k][1](new Error('worker')); }); }
  function boot() {
    if (worker !== null) return;
    try {
      worker = new Worker(SRC);
      worker.onmessage = function (e) { alive = true; var j = jobs[e.data.job]; if (!j) return; delete jobs[e.data.job]; if (e.data.err) j[1](new Error(e.data.err)); else j[0](e.data.out); };
      worker.onerror = lost;
    } catch (e) { worker = false; }
  }
  function ask(msg, transfer) {
    msg.job = ++jobSeq;
    return new Promise(function (ok, no) {
      boot();
      if (!worker) { no(new Error('worker')); return; }
      jobs[msg.job] = [ok, no]; worker.postMessage(msg, transfer || []);
      if (!alive) setTimeout(function () { if (!alive && worker) lost(); }, 4000);
    });
  }
  function pause() { return new Promise(function (r) { setTimeout(r, 30); }); }
  /* 后台线程开不了就在页面里算；算法自己报的错照样往外抛 */
  function run(msg, transfer, here) { return ask(msg, transfer).catch(async function (e) { if (e.message !== 'worker') throw e; await pause(); return here(); }); }
  function runAac(a) {
    return run({ cmd: 'aac', cfg: a.cfg, data: a.data, sizes: a.sizes }, [], function () { var p = self.RofAac.decode(a.cfg, a.data, a.sizes); return { pcm: p, res: self.RofCore.analyze(p.ch, p.sr) }; });
  }
  function runLoad(p) {
    var ch = p.ch.map(function (c) { return c.slice(); });
    return run({ cmd: 'load', ch: ch, sr: p.sr }, ch.map(function (c) { return c.buffer; }), function () { return self.RofCore.analyze(p.ch, p.sr); });
  }
  function runRange(it, from, to, rps) {           // 只把要数的那一截交过去
    var sr = it.pcm.sr, a = Math.max(0, Math.floor((from - 0.1) * sr)), z = Math.min(it.pcm.ch[0].length, Math.ceil((to + 0.1) * sr)), off = a / sr;
    var ch = it.pcm.ch.map(function (c) { return c.slice(a, z); }), keep = null;
    return run({ cmd: 'range', ch: ch, sr: sr, from: from - off, to: to - off, rps: rps || 0 }, ch.map(function (c) { return c.buffer; }), function () { keep = it.pcm.ch.map(function (c) { return c.slice(a, z); }); return self.RofCore.analyzeRange(keep, sr, from - off, to - off, rps || 0, true); })
      .then(function (r) { r.from += off; r.to += off; r.shots = (r.shots || []).map(function (t) { return t + off; }); r.rate = (r.rate || []).map(function (p) { return [p[0] + off, p[1]]; }); return r; });
  }

  function f1(v) { return v.toFixed(1); }
  function esc(s) { return String(s).replace(/[&<>"]/g, function (c) { return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]; }); }
  function say(t) { $('v-live').textContent = t; }

  /* ----- 收文件 ----- */
  async function addFiles(list) {
    var fs = Array.prototype.slice.call(list || []).slice(0, 6);
    if (!fs.length) return;
    if (list.length > 6) window.gelRofToast('一次最多放 6 个，这次先看前 6 个。');
    stop();
    var fresh = fs.map(function (f) { var it = { id: ++seq, file: f, name: f.name.replace(/\.[^.]+$/, ''), state: 'work', color: COLORS[(seq - 1) % COLORS.length], cur: 0, segs: [] }; items.push(it); return it; });
    draw(); reveal(fresh[0]);
    for (var i = 0; i < fresh.length; i++) await handle(fresh[i]);
    var busy = dragging || $('v-list').contains(document.activeElement), was = items.slice();      // 正在改名字、拖选的时候不重排
    if (!busy && items.length > 1 && items.every(function (x) { return x.when; })) items.sort(function (a, b) { return a.when.ms - b.when.ms; });
    if (items.some(function (x, k) { return x !== was[k]; })) { stop(); draw(); }
    if (!busy) reveal(fresh[0]);
  }
  function reveal(it) {                            // 新卡片在屏幕外面就滚过去，不然像是没反应
    var el = $('v-' + it.id), t = el ? el.getBoundingClientRect().top : 0;
    if (el && location.hash === '#video' && (t < 0 || t > window.innerHeight - 160)) el.scrollIntoView({ block: 'start' });
  }
  function capHurt(it, q) {                        // 连发那一段里有坏掉的声音，数出来的只能参考
    var b = it.pcm.badAt || [], fr = 1024 / it.pcm.sr;
    if (b.some(function (i) { return i * fr > q.from - 0.3 && i * fr < q.to + 0.3; })) { q.conf = Math.min(q.conf, 1); q.hurt = true; }
    return q;
  }
  var BAD = {
    empty: '这个文件是空的。视频可能还在 iCloud 里：先在“照片”里点开，等它下载完再选。',
    read: '手机没让网页读到这个视频。先在“照片”里点开看一遍，等它下载完，再重新选。',
    silent: '这个视频里没有声音，数不了。',
    big: '这个视频的声音格式比较特别，文件又太大，读不了。剪短到一分钟以内再试。',
    codec: '这个视频的声音格式读不了。用手机自带的相机重新录一段再试。',
    broken: '这个视频文件不完整，可能没传完或没下载完。重新传一次或重新存一次，再选。',
    alien: '这个文件不像是视频。从相册里重新选一段。'
  };
  async function handle(it) {
    var log = it.log = [], M = self.RofMedia, res = null;
    try {
      var m = await M.open(it.file, log);
      it.when = m.when; it.whenKind = m.whenKind;
      if (m.aac) {
        try { var o = await runAac(m.aac); it.pcm = o.pcm; res = o.res; log.push('自带解码 可以' + (o.pcm.bad ? '，坏帧 ' + o.pcm.bad : '')); }
        catch (e) { log.push('自带解码 ' + M.why(e)); }
      }
      if (!it.pcm) it.pcm = await M.system(m, log);
      it.cut = m.cut; it.short = m.short; it.file = null;
      if (!res) res = await runLoad(it.pcm);
    } catch (e) {
      it.file = null; it.state = 'bad'; it.msg = BAD[e && e.code] || BAD.codec;
      if (!log.length || !e.code) log.push(M.why(e));
      if (items.indexOf(it) < 0) return;
      redraw(it); say(it.name + '：' + it.msg); return;
    }
    if (items.indexOf(it) < 0) return;
    it.overview = res.overview; it.dur = res.dur; it.segs = res.segs; it.segs.forEach(function (q) { capHurt(it, q); });
    if (!res.segs.length) { it.state = 'none'; it.msg = res.silent ? '这段视频几乎没有声音。' : '没听出连发的声音。至少连打 5 发以上，手机离枪近一点，别用慢动作。也可以在下面的声音条上拖动，自己选一段。'; if (it.cut) it.msg = '只听了前 2 分钟，里面' + (res.silent ? '几乎没有声音' : '没听出连发') + '。把连发的那一段剪出来再选。'; it.sel = null; }
    else { it.state = 'ok'; it.cur = res.segs.reduce(function (b, s, i) { return s.n > res.segs[b].n ? i : b; }, 0); }
    redraw(it); say(it.state === 'ok' ? it.name + '：约 ' + f1(it.segs[it.cur].rps) + ' 发每秒' : it.name + '：' + it.msg);
  }
  function phone() {                               // 出错信息里带上手机、浏览器和网页的版本
    var u = navigator.userAgent, o = u.match(/(?:iPhone|CPU) OS [\d_]+|Android [\d.]+|Windows NT [\d.]+|Mac OS X [\d_.]+/), b = ['MicroMessenger', 'QQBrowser', 'UCBrowser', 'CriOS', 'FxiOS', 'EdgiOS', 'EdgA?', 'Firefox', 'Chrome', 'Version'].map(function (k) { var m = u.match(new RegExp(k + '/[\\d.]+')); return m && m[0]; }).filter(Boolean);
    return (o ? o[0] : '') + ' ' + b.slice(0, 2).join(' ') + (navigator.standalone ? ' 主屏幕应用' : '') + ' ' + (String(SRC).match(/v=\d+/) || [''])[0];
  }

  /* ----- 画面 ----- */
  function draw() {
    $('v-list').innerHTML = '';
    items.forEach(function (it) { $('v-list').appendChild(card(it)); });
    compare();
    items.forEach(paint);
  }
  var CONF = { 1: ['不太确定', 'z1'], 2: ['大致可信', ''], 3: ['数得很清楚', 'good'] };
  function card(it) {
    var el = document.createElement('section'); el.className = 'card v-card'; el.id = 'v-' + it.id; el.setAttribute('aria-label', it.name);
    var h = '<div class="v-top"><i class="v-dot" style="background:' + it.color + '"></i><div class="v-id"><input class="v-name" data-name type="text" maxlength="24" value="' + esc(it.name) + '" aria-label="给这段视频起个名字" title="点一下可以改名">' + (it.when ? '<span class="sub">' + (it.whenKind === 'shot' ? '拍摄于 ' : '文件时间 ') + it.when.txt + '</span>' : '') + '</div><button type="button" class="v-x" data-act="del" aria-label="移除 ' + esc(it.name) + '">×</button></div>';
    if (it.state === 'work') h += '<p class="v-wait"><i class="v-spin"></i>正在听声音…</p>';
    else if (it.state === 'bad') h += '<p class="msg">' + it.msg + '</p><p class="note v-tech">出错信息（截图发给网站作者就能查）：' + esc(it.log.concat(phone()).join('；')) + '</p>';
    else {
      var r = it.segs[it.cur];
      if (it.state === 'none') h += '<p class="msg">' + it.msg + '</p>';
      if (it.segs.length > 1) h += '<div class="seg v-segs" role="group" aria-label="选哪一段连发">' + it.segs.map(function (s, i) { return '<button type="button" data-act="seg" data-i="' + i + '" aria-pressed="' + (i === it.cur) + '">' + (s.hand ? '自选' : '第 ' + (i + 1) + ' 段') + '<small>' + f1(s.rps) + '</small></button>'; }).join('') + '</div>';
      if (it.segs.length > 1) { var hs = it.segs.filter(function (s) { return !s.hand && s.conf >= 2; }); if (hs.length > 1) h += '<p class="note">' + (it.segs.length >= 8 ? '只列出最长的 8 段连发，平均 ' : '这个视频里有 ' + hs.length + ' 段连发，平均 ') + f1(hs.reduce(function (a, s) { return a + s.rps; }, 0) / hs.length) + ' 发/秒。</p>'; }
      if (r) {
        var drop = (1 - r.last / r.first) * 100, c = r.fixed ? ['按你改的数', ''] : CONF[r.conf];
        h += '<div class="big"><span class="approx">约</span><span class="num">' + f1(r.rps) + '</span><span class="u">发/秒</span></div>' +
          '<p class="pill ' + c[1] + '">' + c[0] + (r.conf >= 2 && !r.fixed ? '，误差约 ±' + f1(Math.max(0.1, r.rps * (r.conf === 3 ? 0.01 : 0.02))) : '') + '</p>' +
          '<dl class="stats"><div><dt>数到</dt><dd>' + r.n + '<small>发</small></dd></div><div><dt>开头到结尾</dt><dd>' + f1(r.first) + '–' + f1(r.last) + '</dd></div><div><dt>每分钟</dt><dd>' + Math.round(r.rps * 6) * 10 + '<small>发</small></dd></div></dl>' +
          '<canvas class="v-wave" role="img" aria-label="这段连发的声音，' + r.n + ' 个圆点各是一次击发"></canvas>' +
          '<div class="v-play"><button type="button" class="btn" data-act="play">播放</button><button type="button" class="btn" data-act="slow">慢放（四分之一速）</button></div>' +
          '<p class="note">每个圆点是一次击发。慢放听一遍，圆点跟着枪声一个个亮，就说明数对了。' + (r.n >= 9 && drop >= 1.5 ? '这一段越打越慢，掉了约 ' + Math.round(drop) + '%，多半是电池带载掉压。' : '') + (it.cut ? '视频太长，只听了前 2 分钟。' : '') + (it.short ? '这个视频文件不完整，只听到了前面一部分。' : '') + '</p>';
        if (r.maybeDouble) h += '<p class="ewarn">单数发和双数发的声音不一样。双扇齿这样是正常的；不是双扇齿的话，可能把一发数成了两发，点下面的“其实慢一半”看看。</p>';
        else if (r.conf === 1 && !r.fixed) h += '<p class="ewarn">' + (r.hurt ? '这段视频的声音有损坏，' : r.n < 6 ? '发数太少，' : '声音比较乱，') + '这个数只能参考。重录一段：手机离枪半米到一米，连打一两秒。</p>';
      }
      var over = '<p class="v-lab">整段声音<span class="sub">在上面拖动，可以自己选一段来数</span></p><canvas class="v-over" role="img" aria-label="整段视频的声音，有颜色的是正在分析的一段"></canvas>';
      if (!r) h += over;
      if (r) h += '<div class="rows"><details' + (it.fix ? ' open' : '') + ' data-fix><summary><h3>数得不对？</h3></summary><div>' + over + '<p class="v-lab">倍数不对</p><p>一发里有好几声，偶尔会数成两倍或一半。</p><div class="v-play"><button type="button" class="btn" data-act="half">其实慢一半</button><button type="button" class="btn" data-act="twice">其实快一倍</button><button type="button" class="btn" data-act="auto">重新自动数</button></div></div></details>' +
        '<button type="button" class="v-row" data-act="use">用这个数校准射速估算</button></div>';
    }
    el.innerHTML = h;
    el.addEventListener('click', function (e) { var b = e.target.closest('[data-act]'); if (b) act(it, b.getAttribute('data-act'), b); });
    var fx = el.querySelector('[data-fix]'); if (fx) fx.addEventListener('toggle', function () { it.fix = fx.open; if (fx.open) paint(it); });
    var nm = el.querySelector('[data-name]');
    nm.addEventListener('change', function () { it.name = nm.value.trim() || it.name; nm.value = it.name; compare(); });
    nm.addEventListener('input', function () { it.name = nm.value.trim() || it.name; });
    nm.addEventListener('keydown', function (e) { if (e.key === 'Enter') nm.blur(); });
    var ov = el.querySelector('.v-over'); if (ov) dragSelect(it, ov);
    return el;
  }
  function act(it, a, b) {
    var r = it.segs[it.cur];
    if (a === 'del') { stop(); items = items.filter(function (x) { return x !== it; }); draw(); }
    else if (a === 'seg') { stop(); it.cur = +b.getAttribute('data-i'); redraw(it); }
    else if (a === 'play' || a === 'slow') play(it, a === 'slow' ? 0.25 : 1);
    else if (a === 'half' || a === 'twice' || a === 'auto') { stop(); again(it, r.from, r.to, a === 'auto' ? 0 : r.rps * (a === 'half' ? 0.5 : 2)); }
    else if (a === 'use') { stop(); if (window.gelRofCalibrate) window.gelRofCalibrate(r.rps); }
  }
  function redraw(it) { var old = $('v-' + it.id), n = card(it); if (old) old.replaceWith(n); compare(); paint(it); }
  async function again(it, from, to, rps, hand) {
    var r; try { r = await runRange(it, from, to, rps); } catch (e) { r = { ok: false, n: 0 }; }
    if (items.indexOf(it) < 0) return;
    if (!r.ok && !(rps && r.n >= 4)) { window.gelRofToast(hand ? '选的这一段没听出连发，换一段试试。' : '按这个速度对不上声音，没有改。'); paint(it); return; }
    if (!r.conf) r.conf = 1;
    capHurt(it, r);
    r.fixed = !!rps; if (rps) r.maybeDouble = false;
    if (hand) { r.hand = true; it.segs = it.segs.filter(function (s) { return !s.hand; }); it.segs.push(r); it.cur = it.segs.length - 1; it.state = 'ok'; }
    else { r.hand = it.segs[it.cur].hand; it.segs[it.cur] = r; }
    redraw(it); say('约 ' + f1(r.rps) + ' 发每秒，' + r.n + ' 发');
  }

  /* ----- 画布 ----- */
  function ctxOf(cv, h) {
    var w = cv.clientWidth, d = Math.min(3, window.devicePixelRatio || 1); if (!w) return null;
    cv.width = Math.round(w * d); cv.height = Math.round(h * d); var c = cv.getContext('2d'); c.setTransform(d, 0, 0, d, 0, 0); c.clearRect(0, 0, w, h); return { c: c, w: w, h: h };
  }
  function paint(it) {
    var el = $('v-' + it.id); if (!el) return;
    var wave = el.querySelector('.v-wave'), over = el.querySelector('.v-over'), r = it.segs[it.cur];
    if (wave && r) paintWave(it, wave, r);
    if (over) paintOver(it, over, r);
  }
  function paintWave(it, cv, r) {
    var g = ctxOf(cv, 132); if (!g) return;
    var c = g.c, a = r.shots[0] - 0.04, z = r.shots[r.n - 1] + 0.05, X = function (t) { return (t - a) / (z - a) * g.w; }, base = g.h - 6, top = 24, n = r.env.length, i;
    var px = new Float32Array(Math.ceil(g.w) + 1), mx = 0;
    for (i = 0; i < n; i++) { var x = X(r.from + i * r.envStep); if (x < 0 || x > g.w) continue; x |= 0; if (r.env[i] > px[x]) px[x] = r.env[i]; }
    for (i = 1; i < px.length; i++) if (!px[i]) px[i] = px[i - 1];
    var sorted = Array.prototype.slice.call(px).sort(function (p, q) { return p - q; }); mx = sorted[Math.floor(sorted.length * 0.985)] || 1;
    var Y = function (v) { return base - Math.min(1, v / mx) * (base - top); };
    c.beginPath(); c.moveTo(0, base); for (i = 0; i < px.length; i++) c.lineTo(i, Y(px[i])); c.lineTo(g.w, base); c.closePath(); c.globalAlpha = 0.16; c.fillStyle = it.color; c.fill(); c.globalAlpha = 1;
    c.beginPath(); for (i = 0; i < px.length; i++) c[i ? 'lineTo' : 'moveTo'](i, Y(px[i])); c.lineWidth = 1.2; c.strokeStyle = it.color; c.globalAlpha = 0.75; c.stroke(); c.globalAlpha = 1;
    var gap = g.w / r.n, every = gap >= 17 ? 1 : 5;
    c.font = '11px ' + getComputedStyle(document.body).fontFamily; c.textAlign = 'center';
    var now = playing && playing.it === it ? playing.at() : -9;
    r.shots.forEach(function (t, k) {
      var x = X(t), p = 0, lit = now >= t - 0.002 && now < (k + 1 < r.n ? r.shots[k + 1] - 0.002 : t + 0.04); for (var j = Math.max(0, (x | 0) - 2); j <= Math.min(px.length - 1, (x | 0) + 2); j++) p = Math.max(p, px[j]);
      var y = Y(p); c.beginPath(); c.arc(x, y, lit ? 6.5 : (gap < 9 ? 2.2 : 3.4), 0, 7); c.fillStyle = lit ? it.color : '#fff'; c.fill(); c.lineWidth = 2; c.strokeStyle = it.color; c.stroke();
      if (every === 1 || (k + 1) % every === 0 || k === 0) { c.fillStyle = '#5f5f64'; c.fillText(k + 1, Math.min(g.w - 8, Math.max(6, x)), y - 8); }
    });
    if (playing && playing.it === it) { var t = playing.at(); if (t >= a && t <= z) { c.fillStyle = '#1d1d1f'; c.fillRect(X(t) - 0.75, 8, 1.5, g.h - 12); } }
  }
  function paintOver(it, cv, r) {
    var g = ctxOf(cv, 46); if (!g) return;
    var c = g.c, o = it.overview, n = o.length, X = function (t) { return t / it.dur * g.w; }, mx = Math.max.apply(null, o) || 1, sel = it.sel || (r ? [r.from, r.to] : null), bw = g.w / n, step = Math.max(1, Math.ceil(3 / bw));
    if (sel) { c.fillStyle = it.color; c.globalAlpha = 0.13; c.beginPath(); if (c.roundRect) c.roundRect(X(sel[0]) - 2, 0, X(sel[1]) - X(sel[0]) + 4, g.h, 7); else c.rect(X(sel[0]) - 2, 0, X(sel[1]) - X(sel[0]) + 4, g.h); c.fill(); c.globalAlpha = 1; }
    for (var i = 0; i < n; i += step) { var m = 0; for (var k = i; k < Math.min(n, i + step); k++) m = Math.max(m, o[k]); var t = (i + step / 2) / n * it.dur, h = Math.max(2, Math.sqrt(m / mx) * (g.h - 10)); c.fillStyle = sel && t >= sel[0] && t <= sel[1] ? it.color : '#b4b4ba'; c.fillRect(i * bw, (g.h - h) / 2, Math.max(1, step * bw - 1), h); }
  }
  function dragSelect(it, cv) {
    var from = null;
    function T(e) { var b = cv.getBoundingClientRect(); return Math.max(0, Math.min(1, (e.clientX - b.left) / b.width)) * it.dur; }
    cv.addEventListener('pointerdown', function (e) { stop(); dragging = true; from = T(e); it.sel = [from, from]; cv.setPointerCapture(e.pointerId); });
    cv.addEventListener('pointermove', function (e) { if (from === null) return; var t = T(e); it.sel = [Math.min(from, t), Math.max(from, t)]; paintOver(it, cv, it.segs[it.cur]); });
    cv.addEventListener('pointercancel', function () { dragging = false; from = null; it.sel = null; paint(it); });
    cv.addEventListener('pointerup', function () { dragging = false; if (from === null) return; from = null; var s = it.sel; it.sel = null; if (s[1] - s[0] >= 0.12) again(it, s[0], s[1], 0, true); else paint(it); });
  }

  /* ----- 播放 ----- */
  var ac = null, playing = null;
  var idle = 0;
  function shut() { var o = ac; ac = null; if (o) try { o.close().catch(function () {}); } catch (e) { /* 已经关了 */ } }      // 用完就关，别的 App 的音乐才能接着放
  function stop() { if (!playing) return; var p = playing; playing = null; try { p.src.onended = null; p.src.stop(); } catch (e) { /* 已经停了 */ } clearTimeout(idle); idle = setTimeout(function () { if (!playing) shut(); }, 1500); paint(p.it); }
  function play(it, rate) {
    var again_ = playing && playing.it === it && playing.rate === rate; stop(); if (again_) return;     // 再点一次就停
    var A = window.AudioContext || window.webkitAudioContext; if (!A) { window.gelRofToast('这个浏览器放不了声音。'); return; }
    try { if (navigator.audioSession) navigator.audioSession.type = 'playback'; } catch (e) { /* 老系统没有 */ }      // iPhone 拨到静音也能听见
    if (ac && ac.state !== 'running') shut();
    ac = ac || new A(); var ctx = ac; if (ctx.state !== 'running') ctx.resume().catch(function () {});
    var r = it.segs[it.cur], sr = it.pcm.sr, i0 = Math.max(0, Math.floor((r.shots[0] - 0.12) * sr)), i1 = Math.min(it.pcm.ch[0].length, Math.ceil((r.shots[r.n - 1] + 0.2) * sr)), a = i0 / sr, len = (i1 - i0) / sr, src = ctx.createBufferSource();
    var ab = ctx.createBuffer(it.pcm.ch.length, i1 - i0, sr); it.pcm.ch.forEach(function (c, k) { ab.getChannelData(k).set(c.subarray(i0, i1)); });
    src.buffer = ab; src.playbackRate.value = rate; src.connect(ctx.destination);
    var c0 = ctx.currentTime, t0 = c0 + 0.06; src.start(t0);
    var me = playing = { it: it, rate: rate, src: src, at: function () { return a + (ctx.currentTime - t0) * rate; } };
    src.onended = function () { if (playing === me) stop(); };
    setTimeout(function () { if (playing === me && ctx.currentTime <= c0) { stop(); shut(); window.gelRofToast('没放出声音。先挂断电话、关掉别的在放声音的 App，再点一次。'); } }, 2500);
    (function tick() { if (playing !== me) return; if (me.at() > a + len + 0.05) { stop(); return; } var cv = document.querySelector('#v-' + it.id + ' .v-wave'); if (cv) paintWave(it, cv, r); requestAnimationFrame(tick); })();
  }

  /* ----- 几段视频放一起比 ----- */
  function compare() {
    var ok = items.filter(function (i) { return i.state === 'ok'; }).sort(function (a, b) { return a.when && b.when ? a.when.ms - b.when.ms : 0; });
    $('v-cmp').hidden = ok.length < 2; if (ok.length < 2) return;
    var timed = ok.every(function (i) { return i.when; });
    $('v-cmp-note').textContent = (timed ? '按拍摄时间从早到晚排。' : '') + '横轴是第一发之后的秒数，纵轴是每秒发数。';
    $('v-cmp-table').innerHTML = '<thead><tr><th>视频</th><th>平均</th><th>开头</th><th>结尾</th></tr></thead><tbody>' + ok.map(function (i) { var r = i.segs[i.cur]; return '<tr><th scope="row"><i class="v-dot" style="background:' + i.color + '"></i>' + esc(i.name) + (i.when ? '<small>' + i.when.txt + '</small>' : '') + '</th><td><b>' + f1(r.rps) + '</b></td><td>' + f1(r.first) + '</td><td>' + f1(r.last) + '</td></tr>'; }).join('') + '</tbody>';
    var g = ctxOf($('v-chart'), 190); if (!g) return;
    var c = g.c, lo = 1e9, hi = 0, tm = 0; ok.forEach(function (i) { var r = i.segs[i.cur]; r.rate.forEach(function (p) { lo = Math.min(lo, p[1]); hi = Math.max(hi, p[1]); tm = Math.max(tm, p[0] - r.shots[0]); }); });
    var pad = Math.max(0.5, (hi - lo) * 0.15); lo -= pad; hi += pad; var st = [0.5, 1, 2, 5, 10, 20].filter(function (s) { return (hi - lo) / s <= 5; })[0] || 20, L = 34, B = g.h - 22, X = function (t) { return L + t / tm * (g.w - L - 8); }, Y = function (v) { return B - (v - lo) / (hi - lo) * (B - 8); };
    c.font = '12px ' + getComputedStyle(document.body).fontFamily; c.fillStyle = '#5f5f64'; c.strokeStyle = 'rgba(60,60,67,.12)'; c.lineWidth = 1;
    for (var v = Math.ceil(lo / st) * st; v <= hi; v += st) { c.beginPath(); c.moveTo(L, Y(v)); c.lineTo(g.w, Y(v)); c.stroke(); c.textAlign = 'right'; c.fillText(st < 1 ? v.toFixed(1) : v, L - 6, Y(v) + 4); }
    var ts = [0.1, 0.2, 0.5, 1, 2, 5].filter(function (s) { return tm / s <= 6; })[0] || 5; c.textAlign = 'center'; for (v = 0; v <= tm + 1e-6; v += ts) c.fillText(+v.toFixed(1), Math.min(g.w - 8, X(v)), g.h - 5);
    ok.forEach(function (i) { var r = i.segs[i.cur]; c.beginPath(); r.rate.forEach(function (p, k) { c[k ? 'lineTo' : 'moveTo'](X(p[0] - r.shots[0]), Y(p[1])); }); c.strokeStyle = i.color; c.lineWidth = 2.5; c.lineJoin = 'round'; c.stroke(); });
  }

  /* 顶栏的“复制”按钮在这一页复制结果文字 */
  window.gelRofVideoText = function () {
    var ok = items.filter(function (i) { return i.state === 'ok'; });
    if (!ok.length) return '';
    return '连发实测（听视频声音数的）\n' + ok.map(function (i) { var r = i.segs[i.cur]; return i.name + (i.when ? '（' + i.when.txt + '）' : '') + '：' + f1(r.rps) + ' 发/秒，数到 ' + r.n + ' 发，开头 ' + f1(r.first) + '、结尾 ' + f1(r.last); }).join('\n') + '\n' + location.origin + location.pathname + '#video';
  };

  /* ----- 接线 ----- */
  var drop = $('v-drop'), depth = 0;
  ['v-file', 'v-file2'].forEach(function (id) {
    var inp = $(id); if (!inp) return;
    inp.addEventListener('click', function () { inp.value = ''; });        // 同一个视频也能再选一次；读的时候不去清它
    inp.addEventListener('change', function () { addFiles(inp.files); });
    if (inp.files && inp.files.length) addFiles(inp.files);               // 网慢，脚本来之前人已经选好了
  });
  if (location.hash === '#video') boot();
  function hasFiles(e) { return e.dataTransfer && Array.prototype.indexOf.call(e.dataTransfer.types || [], 'Files') >= 0; }
  addEventListener('dragenter', function (e) { if (hasFiles(e)) { depth++; if (location.hash === '#video') drop.classList.add('over'); } });
  addEventListener('dragleave', function (e) { if (hasFiles(e) && --depth <= 0) { depth = 0; drop.classList.remove('over'); } });
  addEventListener('dragover', function (e) { if (hasFiles(e)) e.preventDefault(); });
  addEventListener('drop', function (e) {        // 拖到页面哪里都行；在别的页也会跳过来
    if (!hasFiles(e)) return; e.preventDefault(); depth = 0; drop.classList.remove('over');
    if (location.hash !== '#video') location.hash = '#video';
    addFiles(e.dataTransfer.files);
  });
  function repaint() { if (location.hash === '#video') requestAnimationFrame(function () { items.forEach(paint); compare(); }); }
  var rz = null;
  function later(ms) { clearTimeout(rz); rz = setTimeout(repaint, ms); }
  function turned() { stop(); if (location.hash === '#video') boot(); later(30); }
  addEventListener('hashchange', turned); addEventListener('popstate', turned);          // 后退时网址里的参数也变了的话，浏览器只发 popstate
  addEventListener('resize', function () { later(120); });
})();
