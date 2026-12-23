import Canon.Lemmas.GordonLitherland.AngleSum
import Canon.Lemmas.Links3.Knot.SolidAngle

/-!
# Weighted sums of solid angles

The proofs about the Gordon–Litherland form add the solid angles of finitely many closed curves with
integer weights, as numbers modulo `4π`.  The official solid angle is a fraction of the full solid
angle `4π`, so it is a number modulo `1`.

## Main results

* `Published3.Links.AngleSum.angleSum_eq`: the weighted sum in terms of the official solid angle.
-/

open Knot.GordonLitherland

namespace Published3.Links.AngleSum

/-- Divided by `4π`, the weighted sum of the solid angles of finitely many closed curves of class
`C¹` is the weighted sum of their official solid angles, at every point of space. -/
theorem angleSum_eq {J : Type*} [Fintype J] (w : J → ℤ) {a : J → ℝ → E3}
    (ha : ∀ j, ContDiff ℝ 1 (a j)) (hp : ∀ j, Function.Periodic (a j) (2 * Real.pi)) (z : E3) :
    AddCircle.equivAddCircle (4 * Real.pi) 1 (by positivity) one_ne_zero (angleSum w a z) =
      ∑ j, w j • Published3.solidAngle (a j) z := by
  rw [angleSum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, SolidAngle.solidAngle_eq (ha j) (hp j)]

end Published3.Links.AngleSum
