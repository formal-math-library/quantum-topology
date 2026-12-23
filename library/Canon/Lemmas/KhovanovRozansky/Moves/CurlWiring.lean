import Canon.Lemmas.KhovanovRozansky.Moves.Calculus
import Canon.Lemmas.KhovanovRozansky.Moves.Curl
import Canon.Lemmas.KhovanovRozansky.Moves.CurlAssembly
import Canon.Lemmas.KhovanovRozansky.Moves.CrossingSwap

/-!
# Move I on wirings

Move I on wirings, `KhovanovRozansky.WiringCurl n`: the complex of one crossing with a left or a
right curl, over its two free ends, is equivalent to the complex of an arc with the parity
shifted once.  It follows from the calculus of wirings (the contraction of the arc along the
curl), the symmetry of the complex of a crossing under turning it over, and the core
`KhovanovRozansky.complexEquiv_wiringComplex_curl_core`.
-/

open MatrixFactorization

namespace KhovanovRozansky

/-- **Move I on wirings**, from the calculus of wirings. -/
theorem WiringCalculus.curl {n : ℕ} (C : WiringCalculus n) : WiringCurl n :=
  C.wiringCurl fun s => complexEquiv_wiringComplex_curl_core n s

end KhovanovRozansky
