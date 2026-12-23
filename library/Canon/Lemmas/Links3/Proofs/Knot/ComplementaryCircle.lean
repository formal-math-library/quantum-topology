import Canon.Lemmas.Manifold3.SolidTorusExchange
import Canon.Published3.Knot.ComplementaryCircle

/-!
# The complementary great circle and its tube in the exchange of solid tori

## Main results

* `Published3.Links.complTube_apply`: the tubes are the same map.
* `Published3.Links.complCircle_eq`: their cores are the same circle.
-/

namespace Published3.Links

open Manifold3

/-- The tube about the complementary great circle in the exchange of solid tori is the official
one. -/
theorem complTube_apply (i : Fin 1) (p : ℝ × ℂ) :
    UnknotSurgery.complTube i p = complementaryTube i p :=
  Subtype.ext (Manifold.swapPairs_apply (Knot.SphereTube.tubeFun 0 p)).symm

/-- The complementary great circle in the exchange of solid tori is the official one. -/
theorem complCircle_eq : UnknotSurgery.complCircle = complementaryCircle :=
  Knot.Link.ext fun i t => (complTube_apply i (t, 0)).trans (complementaryTube.core i t)

end Published3.Links
