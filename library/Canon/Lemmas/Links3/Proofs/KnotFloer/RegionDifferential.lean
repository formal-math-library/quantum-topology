import Canon.Lemmas.KnotFloer.HatCone.Column

/-!
# The differential of a subquotient of a knot complex

## Main statement

* `Published3.Links.regionDifferential_eq`: the differential that the proofs put on a set of levels
  is that of the official complex.
-/

open KnotFloer

namespace Published3.Links

/-- **The differential on a convex set of levels** is that of the official subquotient. -/
theorem regionDifferential_eq {G : Type*} (C : KnotComplex G) {S : Set (ℤ × ℤ)}
    (hS : S.OrdConnected) : HatCone.regionDifferential C S = (region C S hS).differential :=
  rfl

end Published3.Links
