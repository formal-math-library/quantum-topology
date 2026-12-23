/-
Matrices of power series given by their coefficient matrices.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Matrices of series

The matrix of series with given coefficient matrices; relations between the coefficients become
intertwining relations with a linear pencil `A + z ^ s B`, `s = 0, 1`.

## Main declarations

* `GarsideBaxter.Transfer.seriesMatrix`, `isUnit_seriesMatrix`.
* `GarsideBaxter.Transfer.seriesMatrix_intertwine_zero`, `seriesMatrix_intertwine_one`.
-/

open Matrix PowerSeries

namespace GarsideBaxter.Transfer

variable {n : Type*}

/-- The matrix of power series with coefficient matrices `c m`. -/
def seriesMatrix (c : ℕ → Matrix n n ℂ) : Matrix n n ℂ⟦X⟧ :=
  of fun i j => mk fun m => c m i j

/-- The coefficient matrices of a matrix of series given by them. -/
@[simp]
theorem map_coeff_seriesMatrix (c : ℕ → Matrix n n ℂ) (m : ℕ) :
    (seriesMatrix c).map (coeff m) = c m := by
  ext i j
  simp [seriesMatrix]

/-- The constant term of a matrix of series given by its coefficient matrices. -/
@[simp]
theorem map_constantCoeff_seriesMatrix (c : ℕ → Matrix n n ℂ) :
    (seriesMatrix c).map constantCoeff = c 0 := by
  rw [← coeff_zero_eq_constantCoeff, map_coeff_seriesMatrix]

variable [Fintype n]

/-- Coefficients of a product with a constant matrix on the right. -/
theorem map_coeff_mul_map_C (S : Matrix n n ℂ⟦X⟧) (A : Matrix n n ℂ) (m : ℕ) :
    (S * A.map C).map (coeff m) = S.map (coeff m) * A := by
  ext i j
  simp [mul_apply, coeff_mul_C]

/-- Coefficients of a product with a constant matrix on the left. -/
theorem map_coeff_map_C_mul (S : Matrix n n ℂ⟦X⟧) (A : Matrix n n ℂ) (m : ℕ) :
    (A.map C * S).map (coeff m) = A * S.map (coeff m) := by
  ext i j
  simp [mul_apply, coeff_C_mul]

omit [Fintype n] in
/-- Two matrices of series are equal when their coefficient matrices are. -/
theorem ext_map_coeff {S T : Matrix n n ℂ⟦X⟧} (h : ∀ m, S.map (coeff m) = T.map (coeff m)) :
    S = T :=
  Matrix.ext fun i j => PowerSeries.ext fun m => congrFun (congrFun (h m) i) j

/-- Relations between equal coefficients. -/
theorem seriesMatrix_intertwine_zero {c : ℕ → Matrix n n ℂ} {A₀ A₁ B₀ B₁ : Matrix n n ℂ}
    (h : ∀ m, c m * A₀ + c m * A₁ = B₀ * c m + B₁ * c m) :
    seriesMatrix c * (A₀.map C + (X : ℂ⟦X⟧) ^ 0 • A₁.map C) =
      (B₀.map C + (X : ℂ⟦X⟧) ^ 0 • B₁.map C) * seriesMatrix c := by
  refine ext_map_coeff fun m => ?_
  rw [pow_zero, one_smul, one_smul, mul_add, add_mul, Matrix.map_add _ (map_add _),
    Matrix.map_add _ (map_add _), map_coeff_mul_map_C, map_coeff_mul_map_C, map_coeff_map_C_mul,
    map_coeff_map_C_mul, map_coeff_seriesMatrix, h]

/-- Relations between neighbouring coefficients. -/
theorem seriesMatrix_intertwine_one {c : ℕ → Matrix n n ℂ} {A₀ A₁ B₀ B₁ : Matrix n n ℂ}
    (h₀ : c 0 * A₀ = B₀ * c 0)
    (h : ∀ m, c (m + 1) * A₀ + c m * A₁ = B₀ * c (m + 1) + B₁ * c m) :
    seriesMatrix c * (A₀.map C + (X : ℂ⟦X⟧) ^ 1 • A₁.map C) =
      (B₀.map C + (X : ℂ⟦X⟧) ^ 1 • B₁.map C) * seriesMatrix c := by
  have hX : ∀ (T : Matrix n n ℂ⟦X⟧) m, ((X : ℂ⟦X⟧) • T).map (coeff (m + 1)) = T.map (coeff m) :=
    fun T m => Matrix.ext fun i j => coeff_succ_X_mul m (T i j)
  refine ext_map_coeff fun m => ?_
  rw [pow_one, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.map_add _ (map_add _),
    Matrix.map_add _ (map_add _), map_coeff_mul_map_C, map_coeff_map_C_mul]
  cases m with
  | zero =>
    have h0 : ∀ T : Matrix n n ℂ⟦X⟧, ((X : ℂ⟦X⟧) • T).map (coeff 0) = 0 := fun T =>
      Matrix.ext fun i j => coeff_zero_X_mul (T i j)
    rw [h0, h0, map_coeff_seriesMatrix, add_zero, add_zero, h₀]
  | succ m =>
    rw [hX, hX, map_coeff_mul_map_C, map_coeff_map_C_mul, map_coeff_seriesMatrix,
      map_coeff_seriesMatrix, h]

variable [DecidableEq n]

/-- A matrix of series with invertible constant term is invertible. -/
theorem isUnit_seriesMatrix {c : ℕ → Matrix n n ℂ} (h : IsUnit (c 0)) :
    IsUnit (seriesMatrix c) := by
  rw [isUnit_iff_isUnit_det] at h ⊢
  rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply,
    map_constantCoeff_seriesMatrix]
  exact h

/-- The constant term of the inverse of a matrix of series. -/
theorem map_constantCoeff_inv {S : Matrix n n ℂ⟦X⟧} (h : IsUnit S) :
    S⁻¹.map constantCoeff = (S.map constantCoeff)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det S).1 h),
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- The inverse intertwines the other way. -/
theorem inv_intertwine {R : Type*} [CommRing R] {S A B : Matrix n n R} (h : IsUnit S)
    (hS : S * A = B * S) : S⁻¹ * B = A * S⁻¹ := by
  have hd := (isUnit_iff_isUnit_det S).1 h
  calc S⁻¹ * B = S⁻¹ * (B * S) * S⁻¹ := by
        rw [mul_assoc S⁻¹ (B * S), mul_assoc B, mul_nonsing_inv _ hd, mul_one]
    _ = A * S⁻¹ := by rw [← hS, ← mul_assoc S⁻¹ S, nonsing_inv_mul _ hd, one_mul]

/-- The inverse on an eigenvector with invertible eigenvalue. -/
theorem inv_mulVec_of_eigen {R : Type*} [CommRing R] {S : Matrix n n R} (h : IsUnit S)
    {v : n → R} {a : Rˣ} (hv : S *ᵥ v = (a : R) • v) : S⁻¹ *ᵥ v = ((a⁻¹ : Rˣ) : R) • v := by
  have h1 := congrArg (fun u => ((a⁻¹ : Rˣ) : R) • (S⁻¹ *ᵥ u)) hv
  simp only [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det S).1 h), one_mulVec,
    mulVec_smul, smul_smul, Units.inv_mul, one_smul] at h1
  exact h1.symm

end GarsideBaxter.Transfer
