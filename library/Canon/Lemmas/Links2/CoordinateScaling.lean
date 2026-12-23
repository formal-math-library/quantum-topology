/-
The linear maps of three-space that multiply each coordinate by a number.
-/
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Scaling the coordinates of three-space

Half-turns about the axes and reflections in the coordinate planes are maps that multiply each
coordinate by a number.  Such a map preserves the orientation exactly when the product of the three
numbers is positive.
-/

namespace Published2.StrongReversalTest

open scoped Manifold

/-- The map of three-space that multiplies the coordinates by the numbers `a i`. -/
noncomputable def scale (a : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Matrix.diagonal a)

theorem scale_apply (a : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    scale a x i = a i * x i := by
  simp [scale, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

/-- The map preserves the orientation exactly when the product of the three numbers is positive. -/
theorem preserves_scale (a : Fin 3 → ℝ) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) (scale a) ↔
      0 < a 0 * a 1 * a 2 := by
  have h1 : (scale a).det = a 0 * a 1 * a 2 := by
    simp [scale, ContinuousLinearMap.det, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Fin.prod_univ_three]
  rw [← h1]
  constructor
  · intro h
    have h2 := Manifold.Orientation.det_pos_of_preservesAt_euclidean (h 0)
    rwa [ContinuousLinearMap.fderiv] at h2
  · intro h x
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rwa [ContinuousLinearMap.fderiv]

end Published2.StrongReversalTest
