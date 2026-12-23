/-
The trace of a bilinear map by a bilinear form does not depend on the basis.
-/
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The trace of a bilinear map by a metric

For a bilinear form `g` and a bilinear map `B` on a free module of finite rank, the trace of `B` by
`g` is the sum of `g^{ij} B (bᵢ, bⱼ)` over a basis `b`, with `g^{ij}` the inverse of the matrix of
`g`.

## Main results

* `Published3.sum_inv_gram_smul_eq`: the trace is the same in all bases.
* `Published3.sum_inv_gram_smul_orthonormal`: in an orthonormal basis it is `∑ B (bᵢ, bᵢ)`.
-/

open Module Matrix

namespace Published3

variable {R M N ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A basis change gives a left inverse of the matrix of a bilinear form. -/
private theorem left_inverse (b : Basis ι R M) (c : Basis κ R M) (g : LinearMap.BilinForm R M)
    (h : IsUnit (LinearMap.BilinForm.toMatrix c g).det) :
    b.toMatrix c * (LinearMap.BilinForm.toMatrix c g)⁻¹ * (b.toMatrix c)ᵀ *
      LinearMap.BilinForm.toMatrix b g = 1 := by
  have h1 : (b.toMatrix c)ᵀ * LinearMap.BilinForm.toMatrix b g =
      LinearMap.BilinForm.toMatrix c g * c.toMatrix b := by
    rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c g, Matrix.mul_assoc, Matrix.mul_assoc,
      Basis.toMatrix_mul_toMatrix_flip, Matrix.mul_one]
  rw [Matrix.mul_assoc, h1, Matrix.mul_assoc, ← Matrix.mul_assoc _⁻¹, nonsing_inv_mul _ h,
    Matrix.one_mul, Basis.toMatrix_mul_toMatrix_flip]

/-- The trace of a bilinear map `B` by the bilinear form `g` is the same in all bases. -/
theorem sum_inv_gram_smul_eq (b : Basis ι R M) (c : Basis κ R M) (g : LinearMap.BilinForm R M)
    (B : M →ₗ[R] M →ₗ[R] N) :
    ∑ i, ∑ j, (of fun i j => g (b i) (b j))⁻¹ i j • B (b i) (b j) =
      ∑ i, ∑ j, (of fun i j => g (c i) (c j))⁻¹ i j • B (c i) (c j) := by
  have hb : (of fun i j => g (b i) (b j)) = LinearMap.BilinForm.toMatrix b g := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, of_apply]
  have hc : (of fun i j => g (c i) (c j)) = LinearMap.BilinForm.toMatrix c g := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, of_apply]
  rw [hb, hc]
  have key : (LinearMap.BilinForm.toMatrix b g)⁻¹ =
      b.toMatrix c * (LinearMap.BilinForm.toMatrix c g)⁻¹ * (b.toMatrix c)ᵀ := by
    by_cases h : IsUnit (LinearMap.BilinForm.toMatrix c g).det
    · exact inv_eq_left_inv (left_inverse b c g h)
    · have h' : ¬ IsUnit (LinearMap.BilinForm.toMatrix b g).det := fun h' =>
        h (isUnit_det_of_left_inverse (left_inverse c b g h'))
      rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', Matrix.mul_zero,
        Matrix.zero_mul]
  have hB : ∀ k l, B (c k) (c l) =
      ∑ i, ∑ j, (b.toMatrix c i k * b.toMatrix c j l) • B (b i) (b j) := fun k l => by
    conv_lhs => rw [← b.sum_toMatrix_smul_self c k, ← b.sum_toMatrix_smul_self c l]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  let f : κ × κ → ι × ι → N := fun q p =>
    (b.toMatrix c p.1 q.1 * (LinearMap.BilinForm.toMatrix c g)⁻¹ q.1 q.2 * b.toMatrix c p.2 q.2) •
      B (b p.1) (b p.2)
  calc _ = ∑ p, ∑ q, f q p := by
        simp only [f, key, Matrix.mul_apply, transpose_apply, Finset.sum_mul, Finset.sum_smul,
          Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ q, ∑ p, f q p := Finset.sum_comm
    _ = _ := by
        simp only [f, hB, Finset.smul_sum, smul_smul, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm (b.toMatrix c i k), mul_assoc]

/-- In an orthonormal basis the trace of `B` is the sum of the values `B (bᵢ, bᵢ)`. -/
theorem sum_inv_gram_smul_orthonormal (b : Basis ι R M) (c : Basis κ R M)
    (g : LinearMap.BilinForm R M) (B : M →ₗ[R] M →ₗ[R] N)
    (hc : ∀ i j, g (c i) (c j) = if i = j then 1 else 0) :
    ∑ i, ∑ j, (of fun i j => g (b i) (b j))⁻¹ i j • B (b i) (b j) = ∑ i, B (c i) (c i) := by
  have h : (of fun i j => g (c i) (c j)) = 1 := by
    ext i j
    simp [hc, Matrix.one_apply]
  rw [sum_inv_gram_smul_eq b c, h, inv_one]
  simp [Matrix.one_apply]

end Published3
