// Makes the game work offline. Online, it always tries for the newest files first.
const CACHE = 'tongits-v1.10';
const FILES = ['./', 'manifest.webmanifest', 'baloo2.woff2', 'nunito.woff2', 'icon-192.png', 'icon-512.png', 'icon-maskable-512.png', 'apple-touch-icon.png'];
self.addEventListener('install', e => {
  self.skipWaiting();
  e.waitUntil(caches.open(CACHE).then(c => c.addAll(FILES)));
});
self.addEventListener('activate', e => {
  // other apps on the same github.io address have their own caches: only remove ours
  e.waitUntil(caches.keys().then(ks => Promise.all(ks.filter(k => k.startsWith('tongits-') && k !== CACHE).map(k => caches.delete(k)))).then(() => self.clients.claim()));
});
self.addEventListener('fetch', e => {
  const url = new URL(e.request.url);
  if (e.request.method !== 'GET' || url.origin !== location.origin) return;
  const page = e.request.mode === 'navigate';
  e.respondWith(caches.open(CACHE).then(async c => {
    const key = page ? './' : e.request;
    try {
      const res = await fetch(e.request, page ? { cache: 'no-cache' } : undefined);
      if (res.ok) c.put(key, res.clone());
      return res;
    } catch (err) {
      return (await c.match(key)) || Response.error();
    }
  }));
});
