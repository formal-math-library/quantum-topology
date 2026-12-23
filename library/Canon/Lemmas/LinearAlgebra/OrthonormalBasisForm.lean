import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Orthonormal bases of bilinear forms over algebraically closed fields

## Main statements

* `LinearMap.BilinForm.exists_orthonormal_basis`: a symmetric non-degenerate bilinear form has an
  orthonormal basis.
-/

/-- A symmetric non-degenerate bilinear form over an algebraically closed field of characteristic
not two has an orthonormal basis. -/
theorem LinearMap.BilinForm.exists_orthonormal_basis {K M : Type*} [Field K] [IsAlgClosed K]
    [Invertible (2 : K)] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {B : LinearMap.BilinForm K M} (hB : B.Nondegenerate) (hs : LinearMap.IsSymm B) :
    ∃ b : Module.Basis (Fin (Module.finrank K M)) K M,
      ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  have hv' : ∀ i, B (v i) (v i) ≠ 0 := fun i =>
    LinearMap.IsOrthoᵢ.not_isOrtho_basis_self_of_separatingLeft hv hB.1 i
  choose r hr using fun i => IsAlgClosed.exists_eq_mul_self (B (v i) (v i))
  have hr0 : ∀ i, r i ≠ 0 := fun i h => hv' i (by rw [hr i, h, zero_mul])
  refine ⟨v.isUnitSMul fun i => isUnit_iff_ne_zero.2 (inv_ne_zero (hr0 i)), fun i j => ?_⟩
  rw [Module.Basis.isUnitSMul_apply, Module.Basis.isUnitSMul_apply, map_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  split_ifs with hij
  · subst hij
    rw [hr i]
    field_simp [hr0 i]
  · rw [show B (v i) (v j) = 0 from hv hij, mul_zero, mul_zero]
