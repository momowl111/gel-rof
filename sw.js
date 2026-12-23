/* 只有装到手机主屏幕上的那一份会用到这个文件，在浏览器里打开网页不用它。
   打开时直接用上次存下的，不等网络，没网也一样；同时去拿最新的，网页和它要用的 video.js
   两个都下载齐了才一起换掉旧的。换好了，等网页来问的时候告诉它。
   上线以后这个文件不要删、不要改名、不要挪地方：手机里装好的会一直停在旧版。 */
var STORE = 'gel-rof-1', HOME = self.registration.scope;
var given = null, busy = null, wait = 3000;          // 这次给出去的网页；正在下载的新版；等存储回话等多久

function script(html) {                  // 这个网页要用哪个 video.js
  var m = html.match(/src="(video\.js\?v=\d+)"/);
  return m && new URL(m[1], HOME).href;
}
function get(url, stop) {                // no-cache：问一下服务器有没有新的，不直接用浏览器存的旧文件
  return fetch(url, { cache: 'no-cache', signal: stop }).then(function (r) { if (!r.ok) throw new Error(url + ' ' + r.status); return r.text(); });
}
function download(stop) {
  return get(HOME, stop).then(function (html) {
    var js = script(html);
    if (!js) throw new Error('不是这个网页');
    return Promise.all([caches.open(STORE), get(js, stop)]).then(function (a) {
      var put = function (url, text, type) { return a[0].put(url, new Response(text, { headers: { 'Content-Type': type + '; charset=utf-8' } })); };
      return put(js, a[1], 'text/javascript').then(function () { return put(HOME, html, 'text/html'); });
    }).then(function () { return html; });
  });
}
function refresh() {                     // 同时来问几次只下载一遍；一分钟还没下完就停掉，下次来问重新下
  if (!busy) {
    var stop = new AbortController(), timer = setTimeout(function () { stop.abort(); }, 60000);
    var end = function () { clearTimeout(timer); busy = null; };
    busy = download(stop.signal); busy.then(end, end);
  }
  return busy;
}
function clean(pages) {                  // 这几个网页要用的 video.js 留着，别的删掉
  var keep = pages.map(script);
  return caches.open(STORE).then(function (c) {
    return c.keys().then(function (ks) {
      return Promise.all(ks.map(function (k) { return /video\.js/.test(k.url) && keep.indexOf(k.url) < 0 ? c.delete(k) : 0; }));
    });
  });
}
function stored(req) { return caches.open(STORE).then(function (c) { return c.match(req); }).catch(function () { /* 存的坏了，就当没存过，走网络 */ }); }
function pick(old, req) {                // 有存的就用存的；没有，或者三秒还没读出来，就从网上拿；网上也拿不到，再等存的
  return new Promise(function (ok, no) {
    function net() { fetch(req).then(ok, function (err) { old.then(function (r) { if (r) ok(r); else no(err); }); }); }
    var timer = setTimeout(function () { wait = 0; net(); }, wait);          // 等过一次就不再等了
    old.then(function (r) { clearTimeout(timer); if (r) ok(r); else net(); });
  });
}
function read(r) { return r ? r.clone().text().catch(function () { return ''; }) : ''; }
function quiet() { /* 没网，或者没下载全：留着上次的，下次再说 */ }

self.addEventListener('install', function (e) { self.skipWaiting(); e.waitUntil(refresh()); });

self.addEventListener('activate', function (e) {
  e.waitUntil(caches.keys().then(function (ks) {
    return Promise.all(ks.map(function (k) { return /^gel-rof-/.test(k) && k !== STORE ? caches.delete(k) : 0; }));
  }).then(function () { return self.clients.claim(); }));
});

self.addEventListener('fetch', function (e) {
  var u = new URL(e.request.url), path = u.origin + u.pathname;
  var page = e.request.mode === 'navigate' && (path === HOME || path === HOME + 'index.html');
  if (e.request.method !== 'GET' || !(page || path === HOME + 'video.js')) return;
  var old = stored(page ? HOME : e.request);
  if (page) {
    given = old.then(read);
    e.waitUntil(given.then(function (was) { return refresh().then(function (now) { return clean([was, now]); }); }).catch(quiet));
  }
  e.respondWith(pick(old, e.request));
});

self.addEventListener('message', function (e) {        // 网页打开后、从后台切回来时来问：有没有新版
  e.waitUntil(Promise.all([given || stored(HOME).then(read), refresh()]).then(function (a) {
    if (a[0] && a[0] !== a[1]) { given = null; e.source.postMessage('new'); }
  }).catch(quiet));
});
