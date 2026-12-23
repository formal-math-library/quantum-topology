/-
Matrices of numbers as matrices of constant Laurent series.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LaurentSeries

/-!
# Matrices of constants

Matrices of numbers are also matrices of constant Laurent series. A matrix of numbers is determined
by its product with an invertible matrix of series.

## Main results

* `FurtherTheorems.NeumannZagierIntegral.isUnit_of_map`
* `FurtherTheorems.NeumannZagierIntegral.exists_eq_mul`
-/

noncomputable section

namespace FurtherTheorems.NeumannZagierIntegral

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {r : ℕ}

/-- A matrix of numbers is invertible if it is so as a matrix of constant series. -/
theorem isUnit_of_map {C : Matrix κ κ ℂ}
    (h : IsUnit (C.map HahnSeries.C : Matrix κ κ (LaurentSeries ℂ))) : IsUnit C := by
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
  rw [isUnit_iff_ne_zero] at h ⊢
  exact fun h0 => h (by rw [h0, map_zero])

/-- An invertible product `V B` with as many solutions as rows has all products `V B₁` as multiples
by constant matrices. -/
theorem exists_eq_mul (hr : Fintype.card κ = r) {M : Matrix κ (Fin r) (LaurentSeries ℂ)}
    {B : Matrix (Fin r) κ ℂ} (hB : IsUnit (M * B.map HahnSeries.C)) (B₁ : Matrix (Fin r) κ ℂ) :
    ∃ C : Matrix κ κ ℂ, M * B₁.map HahnSeries.C = M * B.map HahnSeries.C * C.map HahnSeries.C := by
  let e : κ ≃ Fin r := Fintype.equivFinOfCardEq hr
  have h (B : Matrix (Fin r) κ ℂ) : M * B.map HahnSeries.C =
      M.submatrix id e * (B.submatrix e id).map HahnSeries.C :=
    (Matrix.submatrix_mul_equiv M (B.map HahnSeries.C) id e id).symm
  have hu : IsUnit (B.submatrix e id) := by
    rw [h, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff] at hB
    exact isUnit_of_map ((Matrix.isUnit_iff_isUnit_det _).2 hB.2)
  refine ⟨(B.submatrix e id)⁻¹ * B₁.submatrix e id, ?_⟩
  rw [h B₁, h B, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.map _ _),
    ← Matrix.map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)]
  simp

end FurtherTheorems.NeumannZagierIntegral

end
