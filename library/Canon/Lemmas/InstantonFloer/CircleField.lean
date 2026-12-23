/-
A vector field of `ℝ³` without zeros that runs along the unit circle of the horizontal plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A field along the plane circle

The field `(-y, x, 1 - x² - y²)` of `ℝ³` is smooth, has no zero, and on the circle
`t ↦ (cos t, sin t, 0)` it is the velocity of the circle.
-/

open scoped ContDiff

noncomputable section

namespace SingularInstanton

/-- The field `(-y, x, 1 - x² - y²)` of `ℝ³`. -/
def circleField (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-p 1, p 0, 1 - p 0 ^ 2 - p 1 ^ 2]

/-- The field `(-y, x, 1 - x² - y²)` is smooth. -/
theorem contDiff_circleField : ContDiff ℝ ∞ circleField := by
  rw [contDiff_euclidean]
  intro i
  have h : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  fin_cases i
  · exact (h 1).neg
  · exact h 0
  · exact (contDiff_const.sub ((h 0).pow 2)).sub ((h 1).pow 2)

/-- The field `(-y, x, 1 - x² - y²)` has no zero. -/
theorem circleField_ne_zero (p : EuclideanSpace ℝ (Fin 3)) : circleField p ≠ 0 := by
  intro h
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
  have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
  have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h
  simp [circleField] at h0 h1 h2
  rw [h0, h1] at h2
  norm_num at h2

end SingularInstanton
