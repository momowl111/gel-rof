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
  function novelty(chs, sr, from, to, coreA, coreB) {
    var len = to - from, hop = Math.max(CFG.hop, len / 18000), F = Math.floor(len / hop), two = chs.length > 1;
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
    var dur = chs[0].length / sr, A = fixed ? from : Math.max(0, from - CFG.extA), Z = fixed ? to : Math.min(dur, to + CFG.extB);
    var nv = novelty(chs, sr, A, Z, from, to), mid = { M: nv.M.map(function (m) { return m.subarray(nv.c0, nv.c1); }), F: nv.c1 - nv.c0, hop: nv.hop, env: nv.env.subarray(nv.c0, nv.c1) };
    out.env = mid.env; out.envStep = nv.hop;
    var pd = findPeriod(mid, wantRps); if (!pd) return out;
    var tr = track(mid, pd.P);
    if (!wantRps) {
      /* 一半、三分之一的间隔也有点像：试着按它数，每一发都差不多才算数 */
      pd.maybe.some(function (q) { var t2 = track(mid, q.P); if (t2.pos.length >= 8 && t2.diff < 1.8 && t2.alt > 0.72 && t2.med > 0.75 * tr.med) { pd = q; tr = t2; return true; } });
      if (tr.alt < 0.45) {               // 一重一轻差一倍多：轻的那声不是一发
        var pd2 = findPeriod(mid, 0.5 / (pd.P * nv.hop)); if (pd2) { pd = pd2; tr = track(mid, pd.P); }
      }
    }
    var n = tr.pos.length;
    if (n < 4) return out;
    if (!fixed && n >= 5) {
      var ex = extend(nv, tr, pd.P), add = ex.before + ex.after;
      if (add) {                         // 范围变了，按新范围整段重来一遍
        var f2 = Math.max(0, A + ex.pos[0] * nv.hop - 0.03), t2 = Math.min(dur, A + ex.pos[ex.pos.length - 1] * nv.hop + 0.05);
        if ((depth || 0) < 4) { var again = analyzeRange(chs, sr, f2, t2, wantRps, false, (depth || 0) + 1); if (again.ok && again.n >= n) return again; }
      }
    }
    out.alt = tr.alt; out.diff = tr.diff; out.score = tr.score;
    /* 显示用：把点挪到平均响度最高的位置，不影响间隔 */
    var off = 0, bv = -1, k, j; for (k = -Math.round(0.002 / nv.hop); k < Math.min(0.012 / nv.hop, pd.P * 0.6); k++) { var v = 0; for (j = 0; j < n; j++) { var q = Math.round(tr.pos[j]) + k; if (q >= 0 && q < mid.F) v += mid.env[q]; } if (v > bv) { bv = v; off = k; } }
    out.shots = tr.pos.map(function (x) { return from + (x + off) * nv.hop; });
    var t = out.shots, iv = []; for (k = 1; k < n; k++) iv.push(t[k] - t[k - 1]);
    out.n = n; out.dur = t[n - 1] - t[0]; out.rps = (n - 1) / out.dur; out.acfRps = 1 / (pd.P * nv.hop); out.r = pd.r; out.tone = pd.tone;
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
    else if (pd.r >= (n < 10 || fast ? 0.22 : 0.12) && pd.tone < 0.7 && out.agree < 0.07 && out.jitter < 0.1 && weak < 0.2) out.conf = 2;
    else out.conf = 1;
    out.ok = out.conf > 0;
    return out;
  }
  function analyze(chs, sr) {
    var f = findSegments(chs, sr), good = [], tried = 0, dur = chs[0].length / sr;
    function add(q) {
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

/* ---------- 从 mp4 / mov 里只取声音 ----------
   只读文件里声音那几小块，几百兆的视频也不用整个读进内存；取出来的 AAC 加上 ADTS 头交给浏览器解码。 */
(function (root) {
  'use strict';
  var RATES = [96000, 88200, 64000, 48000, 44100, 32000, 24000, 22050, 16000, 12000, 11025, 8000, 7350];
  function readBuf(blob) {
    if (blob.arrayBuffer) return blob.arrayBuffer();
    return new Promise(function (ok, no) { var r = new FileReader(); r.onload = function () { ok(r.result); }; r.onerror = function () { no(r.error); }; r.readAsArrayBuffer(blob); });
  }
  function boxes(v, from, to, f) {
    while (from + 8 <= to) {
      var n = v.getUint32(from), h = 8, t = String.fromCharCode(v.getUint8(from + 4), v.getUint8(from + 5), v.getUint8(from + 6), v.getUint8(from + 7));
      if (n === 1 && from + 16 <= to) { n = v.getUint32(from + 8) * 4294967296 + v.getUint32(from + 12); h = 16; } else if (n === 0) n = to - from;
      if (n < h || from + n > to) break;
      f(t, from + h, from + n); from += n;
    }
  }
  async function findMoov(file) {
    var at = 0;
    while (at + 16 <= file.size) {
      var v = new DataView(await readBuf(file.slice(at, at + 16))), n = v.getUint32(0), t = v.getUint32(4), h = 8;
      if (n === 1) { n = v.getUint32(8) * 4294967296 + v.getUint32(12); h = 16; } else if (n === 0) n = file.size - at;
      if (n < h) return null;
      if (t === 0x6d6f6f76) return n > 64e6 ? null : new DataView(await readBuf(file.slice(at + h, at + n)));   // moov
      at += n;
    }
    return null;
  }
  function descLen(v, p) { var n = 0, b, i = 0; do { b = v.getUint8(p++); n = n * 128 + (b & 127); } while (b & 128 && ++i < 4); return [n, p]; }
  function aacConfig(v, from, to) {              // 在 stsd 里找 esds，取出 AudioSpecificConfig
    for (var p = from; p + 8 < to; p++) {
      if (v.getUint32(p) !== 0x65736473) continue;
      var q = p + 8, x, tag;
      while (q < to - 2) {
        tag = v.getUint8(q++); x = descLen(v, q); q = x[1];
        if (tag === 3) { var fl = v.getUint8(q + 2); q += 3 + (fl & 128 ? 2 : 0) + (fl & 32 ? 2 : 0); if (fl & 64) q += 1 + v.getUint8(q); }
        else if (tag === 4) { if (v.getUint8(q) !== 0x40) return null; q += 13; }
        else if (tag === 5) { var b = v.getUint16(q), aot = b >> 11, fi = (b >> 7) & 15, ch = (b >> 3) & 15; if (fi === 15 || !ch || aot > 30) return null; return { aot: aot === 5 || aot === 29 ? 2 : aot, fi: fi, ch: ch }; }
        else q += x[0];
      }
      return null;
    }
    return null;
  }
  function parseMoov(v) {
    var info = { when: '', whenKind: '', track: null }, end = v.byteLength;
    function full(v, p) { return v.getUint8(p); }
    boxes(v, 0, end, function (t, a, z) {
      if (t === 'mvhd') { var s = full(v, a) ? v.getUint32(a + 4) * 4294967296 + v.getUint32(a + 8) : v.getUint32(a + 4); if (s > 3e9) { info.when = new Date((s - 2082844800) * 1000); info.whenKind = 'file'; } }
      if (t !== 'trak' || info.track) return;
      var tk = {};
      (function walk(a, z) {
        boxes(v, a, z, function (t, a, z) {
          if (t === 'mdia' || t === 'minf' || t === 'stbl') walk(a, z);
          else if (t === 'hdlr') tk.type = v.getUint32(a + 8);
          else if (t === 'stsd') { tk.fmt = v.getUint32(a + 12); if (tk.fmt === 0x6d703461) tk.aac = aacConfig(v, a, z); }
          else if (t === 'stsz') { tk.size = v.getUint32(a + 4); tk.n = v.getUint32(a + 8); tk.sz = a + 12; }
          else if (t === 'stsc') { tk.sc = a + 8; tk.scn = v.getUint32(a + 4); }
          else if (t === 'stco' || t === 'co64') { tk.co = a + 8; tk.con = v.getUint32(a + 4); tk.wide = t === 'co64'; }
        });
      })(a, z);
      if (tk.type === 0x736f756e && tk.aac && tk.n && tk.con) info.track = tk;       // soun
    });
    /* 苹果相册写的拍摄时间，自带时区；转存、剪辑后也还在 */
    var u = new Uint8Array(v.buffer, v.byteOffset, end), m = null;
    for (var i = 0; i + 24 <= end && !m; i++) if (u[i] === 50 && u[i + 1] === 48 && u[i + 4] === 45 && u[i + 10] === 84) {
      var str = ''; for (var k = 0; k < 24; k++) str += String.fromCharCode(u[i + k]);
      m = str.match(/^(20\d\d)-(\d\d)-(\d\d)T(\d\d):(\d\d):(\d\d)([+-]\d\d):?(\d\d)/);
    }
    if (m) { info.when = { txt: m[2] + '-' + m[3] + ' ' + m[4] + ':' + m[5] + ':' + m[6], ms: Date.parse(m[1] + '-' + m[2] + '-' + m[3] + 'T' + m[4] + ':' + m[5] + ':' + m[6] + m[7] + ':' + m[8]) }; info.whenKind = 'shot'; }
    else if (info.when) { var d = info.when, p2 = function (x) { return (x < 10 ? '0' : '') + x; }; info.when = { txt: p2(d.getMonth() + 1) + '-' + p2(d.getDate()) + ' ' + p2(d.getHours()) + ':' + p2(d.getMinutes()) + ':' + p2(d.getSeconds()), ms: d.getTime() }; }
    return info;
  }
  async function pullAac(file, v, tk, maxSec) {
    var parts = [], i, c, s = 0, sci = 0, runs = [], limit = Math.min(tk.n, Math.ceil(maxSec * RATES[tk.aac.fi] / 1024));
    for (c = 0; c < tk.con && s < limit; c++) {
      while (sci + 1 < tk.scn && v.getUint32(tk.sc + (sci + 1) * 12) <= c + 1) sci++;
      var per = v.getUint32(tk.sc + sci * 12 + 4), at = tk.wide ? v.getUint32(tk.co + c * 8) * 4294967296 + v.getUint32(tk.co + c * 8 + 4) : v.getUint32(tk.co + c * 4), sizes = [], sum = 0;
      for (i = 0; i < per && s < limit; i++, s++) { var n = tk.size || v.getUint32(tk.sz + s * 4); sizes.push(n); sum += n; }
      var last = runs[runs.length - 1];
      if (last && last.at + last.len === at) { last.len += sum; last.sizes = last.sizes.concat(sizes); } else runs.push({ at: at, len: sum, sizes: sizes });
    }
    for (i = 0; i < runs.length; i++) {
      var r = runs[i], u = new Uint8Array(await readBuf(file.slice(r.at, r.at + r.len))), o = 0;
      r.sizes.forEach(function (n) {
        if (n && o + n <= u.length) { var L = n + 7, a = tk.aac; parts.push(new Uint8Array([0xff, 0xf1, ((a.aot - 1) & 3) << 6 | a.fi << 2 | a.ch >> 2, (a.ch & 3) << 6 | L >> 11, L >> 3 & 255, (L & 7) << 5 | 31, 0xfc]), u.subarray(o, o + n)); }
        o += n;
      });
    }
    return { buf: await readBuf(new Blob(parts)), cut: limit < tk.n };
  }
  function decode(buf) {
    var A = root.OfflineAudioContext || root.webkitOfflineAudioContext; if (!A) return Promise.reject(new Error('no audio'));
    return new Promise(function (ok, no) { var p = new A(2, 44100, 44100).decodeAudioData(buf, ok, no); if (p && p.then) p.then(ok, no); });
  }
  var MAXSEC = 180;
  root.RofAudio = async function (file) {
    var info = { when: '', whenKind: '' }, v = null, cut = false, audio = null;
    try { v = await findMoov(file); if (v) info = parseMoov(v); } catch (e) { v = null; }
    if (v && info.track) { try { var got = await pullAac(file, v, info.track, MAXSEC); cut = got.cut; audio = await decode(got.buf); if (audio.duration < 0.05) audio = null; } catch (e) { audio = null; } }
    if (!audio) { if (file.size > 300e6) throw new Error('big'); cut = false; audio = await decode(await readBuf(file)); }      // 其他格式：整个交给浏览器试
    return { audio: audio, when: info.when, whenKind: info.whenKind, cut: cut };
  };
})(typeof self !== 'undefined' ? self : globalThis);

/* ---------- 后台线程：算的时候页面不卡 ---------- */
if (typeof document === 'undefined' && typeof self !== 'undefined' && typeof self.postMessage === 'function' && self.RofCore) {
  var held = {};
  self.onmessage = function (ev) {
    var m = ev.data, out;
    try {
      if (m.cmd === 'drop') { delete held[m.id]; return; }
      if (m.cmd === 'load') { held[m.id] = { ch: m.ch, sr: m.sr }; out = self.RofCore.analyze(m.ch, m.sr); }
      else out = self.RofCore.analyzeRange(held[m.id].ch, held[m.id].sr, m.from, m.to, m.rps, true);
      self.postMessage({ job: m.job, out: out });
    } catch (e) { self.postMessage({ job: m.job, err: String(e) }); }
  };
}

/* ---------- 页面 ---------- */
if (typeof document !== 'undefined') (function () {
  'use strict';
  var $ = function (id) { return document.getElementById(id); };
  var SRC = document.currentScript && document.currentScript.src;
  var COLORS = ['#0071e3', '#d96f00', '#1a8a4a', '#8a4fd8', '#c2335a', '#0a8a94'];
  var items = [], seq = 0, worker = null, jobs = {}, jobSeq = 0;

  function ask(msg, transfer) {
    msg.job = ++jobSeq;
    return new Promise(function (ok, no) {
      jobs[msg.job] = [ok, no];
      if (worker === null) {
        try {
          worker = new Worker(SRC);
          worker.onmessage = function (e) { var j = jobs[e.data.job]; if (!j) return; delete jobs[e.data.job]; if (e.data.err) j[1](new Error(e.data.err)); else j[0](e.data.out); };
          worker.onerror = function () { worker = false; Object.keys(jobs).forEach(function (k) { jobs[k][1](new Error('worker')); }); jobs = {}; };
        } catch (e) { worker = false; }
      }
      if (worker) worker.postMessage(msg, transfer || []);
      else { delete jobs[msg.job]; no(new Error('worker')); }
    });
  }
  function chans(a) { var o = []; for (var c = 0; c < Math.min(2, a.numberOfChannels); c++) o.push(new Float32Array(a.getChannelData(c))); return o; }
  function pause() { return new Promise(function (r) { setTimeout(r, 30); }); }
  function runLoad(it) {
    var ch = chans(it.audio);
    return ask({ cmd: 'load', id: it.id, ch: ch, sr: it.audio.sampleRate }, ch.map(function (c) { return c.buffer; })).catch(async function () { await pause(); return self.RofCore.analyze(chans(it.audio), it.audio.sampleRate); });
  }
  function runRange(it, from, to, rps) {
    return ask({ cmd: 'range', id: it.id, from: from, to: to, rps: rps || 0 }).catch(async function () { await pause(); return self.RofCore.analyzeRange(chans(it.audio), it.audio.sampleRate, from, to, rps || 0, true); });
  }

  function f1(v) { return v.toFixed(1); }
  function esc(s) { return String(s).replace(/[&<>"]/g, function (c) { return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]; }); }
  function say(t) { $('v-live').textContent = t; }

  /* ----- 收文件 ----- */
  async function addFiles(list) {
    var fs = Array.prototype.slice.call(list || []).slice(0, 6);
    if (!fs.length) return;
    stop();
    var fresh = fs.map(function (f) { var it = { id: ++seq, file: f, name: f.name.replace(/\.[^.]+$/, ''), state: 'work', color: COLORS[(seq - 1) % COLORS.length], cur: 0, segs: [] }; items.push(it); return it; });
    draw();
    for (var i = 0; i < fresh.length; i++) await handle(fresh[i]);
    if (items.length > 1 && items.every(function (x) { return x.when; })) { stop(); items.sort(function (a, b) { return a.when.ms - b.when.ms; }); draw(); }
  }
  async function handle(it) {
    try {
      var got = await self.RofAudio(it.file);
      it.audio = got.audio; it.when = got.when; it.whenKind = got.whenKind; it.cut = got.cut; it.file = null;
    } catch (e) {
      it.file = null; it.state = 'bad'; it.msg = e && e.message === 'big' ? '这个文件太大，浏览器打不开它的声音。先剪短到一分钟以内再试。' : '读不出这个文件里的声音。确认视频有声音；还不行就换个浏览器，或在手机上重新存成普通视频再试。';
      draw(); say(it.name + '：读不出声音'); return;
    }
    if (items.indexOf(it) < 0) return;
    var r = await runLoad(it);
    it.overview = r.overview; it.dur = r.dur; it.segs = r.segs;
    if (!r.segs.length) { it.state = 'none'; it.msg = r.silent ? '这段视频几乎没有声音。' : '没听出连发的声音。至少连打 5 发以上，手机离枪近一点，别用慢动作。也可以在下面的声音条上拖动，自己选一段。'; it.sel = null; }
    else { it.state = 'ok'; it.cur = r.segs.reduce(function (b, s, i) { return s.n > r.segs[b].n ? i : b; }, 0); }
    draw(); say(it.state === 'ok' ? it.name + '：约 ' + f1(it.segs[it.cur].rps) + ' 发每秒' : it.name + '：' + it.msg);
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
    else if (it.state === 'bad') h += '<p class="msg">' + it.msg + '</p>';
    else {
      var r = it.segs[it.cur];
      if (it.state === 'none') h += '<p class="msg">' + it.msg + '</p>';
      if (it.segs.length > 1) h += '<div class="seg v-segs" role="group" aria-label="选哪一段连发">' + it.segs.map(function (s, i) { return '<button type="button" data-act="seg" data-i="' + i + '" aria-pressed="' + (i === it.cur) + '">' + (s.hand ? '自选' : '第 ' + (i + 1) + ' 段') + '<small>' + f1(s.rps) + '</small></button>'; }).join('') + '</div>';
      if (it.segs.length > 1) { var hs = it.segs.filter(function (s) { return !s.hand && s.conf >= 2; }); if (hs.length > 1) h += '<p class="note">这个视频里有 ' + hs.length + ' 段连发，平均 ' + f1(hs.reduce(function (a, s) { return a + s.rps; }, 0) / hs.length) + ' 发/秒。</p>'; }
      if (r) {
        var drop = (1 - r.last / r.first) * 100, c = r.fixed ? ['按你改的数', ''] : CONF[r.conf];
        h += '<div class="big"><span class="approx">约</span><span class="num">' + f1(r.rps) + '</span><span class="u">发/秒</span></div>' +
          '<p class="pill ' + c[1] + '">' + c[0] + (r.conf >= 2 && !r.fixed ? '，误差约 ±' + f1(Math.max(0.1, r.rps * (r.conf === 3 ? 0.01 : 0.02))) : '') + '</p>' +
          '<dl class="stats"><div><dt>数到</dt><dd>' + r.n + '<small>发</small></dd></div><div><dt>开头到结尾</dt><dd>' + f1(r.first) + '–' + f1(r.last) + '</dd></div><div><dt>每分钟</dt><dd>' + Math.round(r.rps * 6) * 10 + '<small>发</small></dd></div></dl>' +
          '<canvas class="v-wave" role="img" aria-label="这段连发的声音，' + r.n + ' 个圆点各是一次击发"></canvas>' +
          '<div class="v-play"><button type="button" class="btn" data-act="play">播放</button><button type="button" class="btn" data-act="slow">慢放（四分之一速）</button></div>' +
          '<p class="note">每个圆点是一次击发。慢放听一遍，圆点跟着枪声一个个亮，就说明数对了。' + (r.n >= 9 && drop >= 1.5 ? '这一段越打越慢，掉了约 ' + Math.round(drop) + '%，多半是电池带载掉压。' : '') + (it.cut ? '视频太长，只听了前 3 分钟。' : '') + '</p>';
        if (r.maybeDouble) h += '<p class="ewarn">单数发和双数发的声音不一样。双扇齿这样是正常的；不是双扇齿的话，可能把一发数成了两发，点下面的“其实慢一半”看看。</p>';
        else if (r.conf === 1 && !r.fixed) h += '<p class="ewarn">' + (r.n < 6 ? '发数太少，' : '声音比较乱，') + '这个数只能参考。重录一段：手机离枪半米到一米，连打一两秒。</p>';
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
    nm.addEventListener('keydown', function (e) { if (e.key === 'Enter') nm.blur(); });
    var ov = el.querySelector('.v-over'); if (ov) dragSelect(it, ov);
    return el;
  }
  function act(it, a, b) {
    var r = it.segs[it.cur];
    if (a === 'del') { stop(); items = items.filter(function (x) { return x !== it; }); if (worker) worker.postMessage({ cmd: 'drop', id: it.id }); draw(); }
    else if (a === 'seg') { stop(); it.cur = +b.getAttribute('data-i'); redraw(it); }
    else if (a === 'play' || a === 'slow') play(it, a === 'slow' ? 0.25 : 1);
    else if (a === 'half' || a === 'twice' || a === 'auto') { stop(); again(it, r.from, r.to, a === 'auto' ? 0 : r.rps * (a === 'half' ? 0.5 : 2)); }
    else if (a === 'use') { stop(); if (window.gelRofCalibrate) window.gelRofCalibrate(r.rps); }
  }
  function redraw(it) { var old = $('v-' + it.id), n = card(it); if (old) old.replaceWith(n); compare(); paint(it); }
  async function again(it, from, to, rps, hand) {
    var r = await runRange(it, from, to, rps);
    if (!r.ok && !(rps && r.n >= 4)) { window.gelRofToast(hand ? '选的这一段没听出连发，换一段试试。' : '按这个速度对不上声音，没有改。'); paint(it); return; }
    if (!r.conf) r.conf = 1;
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
    cv.addEventListener('pointerdown', function (e) { stop(); from = T(e); it.sel = [from, from]; cv.setPointerCapture(e.pointerId); });
    cv.addEventListener('pointermove', function (e) { if (from === null) return; var t = T(e); it.sel = [Math.min(from, t), Math.max(from, t)]; paintOver(it, cv, it.segs[it.cur]); });
    cv.addEventListener('pointercancel', function () { from = null; it.sel = null; paint(it); });
    cv.addEventListener('pointerup', function () { if (from === null) return; from = null; var s = it.sel; it.sel = null; if (s[1] - s[0] >= 0.12) again(it, s[0], s[1], 0, true); else paint(it); });
  }

  /* ----- 播放 ----- */
  var ac = null, playing = null;
  function stop() { if (!playing) return; var p = playing; playing = null; try { p.src.onended = null; p.src.stop(); } catch (e) { /* 已经停了 */ } paint(p.it); }
  function play(it, rate) {
    var again_ = playing && playing.it === it && playing.rate === rate; stop(); if (again_) return;     // 再点一次就停
    var A = window.AudioContext || window.webkitAudioContext; if (!A) return;
    ac = ac || new A(); if (ac.state !== 'running') ac.resume();
    var r = it.segs[it.cur], a = Math.max(0, r.shots[0] - 0.12), len = r.shots[r.n - 1] + 0.2 - a, src = ac.createBufferSource();
    src.buffer = it.audio; src.playbackRate.value = rate; src.connect(ac.destination);
    var t0 = ac.currentTime + 0.06; src.start(t0, a, len);
    var me = playing = { it: it, rate: rate, src: src, at: function () { return a + (ac.currentTime - t0) * rate; } };
    src.onended = function () { if (playing === me) stop(); };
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
  var drop = $('v-drop'), inp = $('v-file'), depth = 0;
  inp.addEventListener('change', function () { addFiles(inp.files); inp.value = ''; });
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
  addEventListener('hashchange', function () { stop(); setTimeout(repaint, 30); });
  var rz = null; addEventListener('resize', function () { clearTimeout(rz); rz = setTimeout(repaint, 120); });
})();
