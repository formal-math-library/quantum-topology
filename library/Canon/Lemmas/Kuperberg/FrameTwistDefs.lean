/-
Twisting a frame field about its first vector: definitions.
-/
import Canon.Lemmas.Manifold.QuaternionFrame

/-!
# Twisting a frame field about its first vector: definitions

For a real function `r` on a 3-manifold `M` and a frame field `F = (b₁, b₂, b₃)`, the twisted
frame field keeps `b₁` and turns `b₂` and `b₃` in their plane by `r` full turns:
`(b₁, cos (2πr) b₂ + sin (2πr) b₃, -sin (2πr) b₂ + cos (2πr) b₃)`. For a positive frame this is
a right-handed twist of `b₂` about `b₁`.

* `Kuperberg.planeTurn a`: the rotation of `ℝ³` by `a` full turns in the plane of the last two
  coordinates.
* `Kuperberg.twistFrame F r`: the twisted frame field.
* `Kuperberg.cliffordTwist`: the function `(x₀ - x₂) / √2` on the 3-sphere, which takes the
  values `1`, `-1` and `0` at the base points of the two circles of the standard Heegaard
  diagram of genus one and at their crossing.
-/

open scoped Manifold Real
open Metric

namespace Kuperberg

/-- The matrix of the rotation of `ℝ³` by `a` full turns in the plane of the last two
coordinates. -/
noncomputable def planeTurnMatrix (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
    0, Real.cos (2 * π * a), -Real.sin (2 * π * a);
    0, Real.sin (2 * π * a), Real.cos (2 * π * a)]

/-- The matrix `Kuperberg.planeTurnMatrix` is orthogonal. -/
theorem planeTurnMatrix_mul_transpose (a : ℝ) :
    planeTurnMatrix a * (planeTurnMatrix a).transpose = 1 := by
  have h := Real.cos_sq_add_sin_sq (2 * π * a)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeTurnMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith

/-- The matrix `Kuperberg.planeTurnMatrix` is orthogonal. -/
theorem planeTurnMatrix_transpose_mul (a : ℝ) :
    (planeTurnMatrix a).transpose * planeTurnMatrix a = 1 := by
  have h := Real.cos_sq_add_sin_sq (2 * π * a)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeTurnMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith

/-- The matrix `Kuperberg.planeTurnMatrix` has determinant `1`. -/
theorem det_planeTurnMatrix (a : ℝ) : (planeTurnMatrix a).det = 1 := by
  have h := Real.cos_sq_add_sin_sq (2 * π * a)
  simp [planeTurnMatrix, Matrix.det_fin_three]
  linear_combination h

/-- The rotation of `ℝ³` by `a` full turns in the plane of the last two coordinates: it fixes
the first coordinate vector and sends the second one to `(0, cos 2πa, sin 2πa)`. -/
noncomputable def planeTurn (a : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.ofLinearMap (Matrix.toLpLin 2 2 (planeTurnMatrix a))
    (Matrix.toLpLin 2 2 (planeTurnMatrix a).transpose)
    (by
      rw [Matrix.toLpLin_eq_toLin, ← Matrix.toLin_mul, planeTurnMatrix_mul_transpose,
        Matrix.toLin_one])
    (by
      rw [Matrix.toLpLin_eq_toLin, ← Matrix.toLin_mul, planeTurnMatrix_transpose_mul,
        Matrix.toLin_one])

/-- The coordinates of the image of a vector under the rotation. -/
theorem planeTurn_apply (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    planeTurn a v =
      !₂[v 0, Real.cos (2 * π * a) * v 1 - Real.sin (2 * π * a) * v 2,
        Real.sin (2 * π * a) * v 1 + Real.cos (2 * π * a) * v 2] := by
  ext i
  fin_cases i <;>
    simp [planeTurn, planeTurnMatrix, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- The coordinates of the image of a vector under the inverse of the rotation. -/
theorem planeTurn_symm_apply (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (planeTurn a).symm v =
      !₂[v 0, Real.cos (2 * π * a) * v 1 + Real.sin (2 * π * a) * v 2,
        -(Real.sin (2 * π * a) * v 1) + Real.cos (2 * π * a) * v 2] := by
  ext i
  fin_cases i <;>
    simp [planeTurn, planeTurnMatrix, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.transpose_apply]

/-- The rotation has determinant `1`. -/
theorem det_planeTurn (a : ℝ) :
    LinearMap.det
      (planeTurn a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  have h : (planeTurn a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toLpLin 2 2 (planeTurnMatrix a) := rfl
  rw [h, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, det_planeTurnMatrix]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The frame field `F = (b₁, b₂, b₃)` twisted by the function `r`: at the point `p` the frame
`(b₁, cos (2πr) b₂ + sin (2πr) b₃, -sin (2πr) b₂ + cos (2πr) b₃)` with `r = r p`. The first
vector is kept and the other two are turned in their plane by `r p` full turns, from `b₂`
towards `b₃`. -/
noncomputable def twistFrame (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (r : M → ℝ) (p : M) : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p :=
  (planeTurn (r p)).trans (F p)

/-- The function `(x₀ - x₂) / √2` on the 3-sphere. -/
noncomputable def cliffordTwist (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ :=
  ((p : EuclideanSpace ℝ (Fin 4)) 0 - (p : EuclideanSpace ℝ (Fin 4)) 2) / √2

end Kuperberg
