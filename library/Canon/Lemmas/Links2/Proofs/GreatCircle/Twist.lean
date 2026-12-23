import Canon.Lemmas.Kirby.UnknotTrace
import Canon.Published2.GreatCircle

/-!
# Twists about the great circle of the 3-sphere

The 3-sphere is the unit sphere of `ℂ²`, with coordinates `z` and `w`. The proofs use the twist
`Manifold3.UnknotSurgery.exteriorTwist k n : (z, w) ↦ (z (w / |w|) ^ (-n), w)` of the exterior of a
tubular neighbourhood of the great circle `w = 0`. The official notion is the Rolfsen twist of the
complement of the circle.

## Main result

* `Published2.Links.GreatCircle.exteriorTwist_eq_rolfsenTwist`: the twists agree.
-/

namespace Published2.Links.GreatCircle

open Metric Knot.SphereTube Manifold3.UnknotSurgery

/-- The exterior of a standard tube of the great circle lies in the complement of the circle. -/
theorem coords_ne_zero {k : ℤ} (x : (tube k).exterior) : (⟨x.1.1 2, x.1.1 3⟩ : ℂ) ≠ 0 :=
  wCoord_ne_zero ⟨x.1, mem_complement_of_mem_exterior_tube k x.2⟩

/-- **Twists of the exterior of the great circle.** For every standard tube of the circle and every
integer `n`, the twist of the exterior of the tube is the official `-n`-fold Rolfsen twist. -/
theorem exteriorTwist_eq_rolfsenTwist (k n : ℤ) (x : (tube k).exterior) :
    (exteriorTwist k n x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      (GreatCircle.rolfsenTwist (-n) ⟨x.1, coords_ne_zero x⟩).1 :=
  Subtype.ext ((Kirby.fullTwist_eq_twistFun (-n) (coords_ne_zero x)).trans
    (congrArg (fun m => twistFun m x.1.1) (neg_neg n))).symm

end Published2.Links.GreatCircle
