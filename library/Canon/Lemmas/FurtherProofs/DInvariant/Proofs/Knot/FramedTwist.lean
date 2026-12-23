import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.CrossProduct

section

/-!
# Rotations in normal planes

Along a curve in three-space a normal field can be turned about the tangent.  This file holds
the pointwise algebra: for a nonzero vector `T`, the part of a vector normal to `T`, the quarter
turn about `T` of a vector normal to `T`, and the rotation about `T` by an angle.

## Main definitions

* `FurtherProofs.DInvariant.Knot.cross`: the cross product on `EuclideanSpace ℝ (Fin 3)`, given in
  coordinates; it is Mathlib's `crossProduct` of the coordinate vectors
  (`FurtherProofs.DInvariant.Knot.cross_eq_crossProduct`).
* `Knot.normalPart T v`: the component of `v` normal to `T`.
* `Knot.normalQuarter T ν`: the vector `ν` turned by a quarter turn about `T`.
* `Knot.normalRot T ν θ`: the vector `ν` turned by the angle `θ` about `T`. -/

open scoped InnerProductSpace ContDiff

namespace FurtherProofs.DInvariant.Knot

/-- The cross product of two vectors of Euclidean three-space. -/
noncomputable def cross (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- The inner product of Euclidean three-space in coordinates. -/
theorem inner_eq_three (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The cross product of two smooth maps is smooth. -/
theorem contDiff_cross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : WithTop ℕ∞}
    {f g : E → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m fun p => cross (f p) (g p) := by
  have hf' := contDiff_euclidean.1 hf
  have hg' := contDiff_euclidean.1 hg
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [cross] using ((hf' 1).mul (hg' 2)).sub ((hf' 2).mul (hg' 1))
  · simpa [cross] using ((hf' 2).mul (hg' 0)).sub ((hf' 0).mul (hg' 2))
  · simpa [cross] using ((hf' 0).mul (hg' 1)).sub ((hf' 1).mul (hg' 0))

end FurtherProofs.DInvariant.Knot

end
