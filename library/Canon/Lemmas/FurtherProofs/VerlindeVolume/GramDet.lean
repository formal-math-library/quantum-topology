/-
Gram determinants of two bilinear forms proportional on the summands of a direct sum.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.LinearCombination

/-!
# Gram determinants of proportional forms

If a bilinear form is `t j` times another one on the summand `j` of a direct sum, its Gram
determinant in any basis is the product of the `t j ^ dim` times that of the other.

## Main results

* `FurtherProofs.VerlindeVolume.det_toMatrix_eq_prod_mul`
* `FurtherProofs.VerlindeVolume.det_toMatrix_comp_eq`: a map preserving a nondegenerate form
  does not change Gram determinants.
-/

open Module
open scoped DirectSum

namespace FurtherProofs.VerlindeVolume

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {ν : Type*} [Fintype ν]
  [DecidableEq ν] (b : Basis ν K V)

/-- **The Gram determinants of proportional forms.** -/
theorem det_toMatrix_eq_prod_mul {J : Type*} [Fintype J] [DecidableEq J] {S : J → Type*}
    [∀ j, AddCommGroup (S j)] [∀ j, Module K (S j)] [∀ j, FiniteDimensional K (S j)]
    (ψ : (⨁ j, S j) ≃ₗ[K] V) {τ κ : LinearMap.BilinForm K V} (t : J → K)
    (h : ∀ j x y, τ (ψ (DirectSum.of S j x)) y = t j * κ (ψ (DirectSum.of S j x)) y) :
    (LinearMap.BilinForm.toMatrix b τ).det =
      (∏ j, t j ^ finrank K (S j)) * (LinearMap.BilinForm.toMatrix b κ).det := by
  let D : (⨁ j, S j) →ₗ[K] ⨁ j, S j := DFinsupp.mapRange.linearMap fun j => t j • LinearMap.id
  have hD : ∀ j x, D (DirectSum.of S j x) = t j • DirectSum.of S j x := fun j x =>
    (DFinsupp.mapRange_single
      (hf := fun i => map_zero (t i • (LinearMap.id : S i →ₗ[K] S i)))).trans
        (DFinsupp.single_smul (t j) x)
  have hτ : τ = κ.compLeft (ψ.toLinearMap ∘ₗ D ∘ₗ ψ.symm.toLinearMap) := by
    refine LinearMap.ext fun v => LinearMap.ext fun y => ?_
    obtain ⟨z, rfl⟩ := ψ.surjective v
    rw [LinearMap.BilinForm.compLeft_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    induction z using DirectSum.induction_on with
    | zero => simp
    | of j x => rw [h, hD, map_smul, LinearMap.map_smul₂, smul_eq_mul]
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  let c : Basis (Σ j, Fin (finrank K (S j))) K (⨁ j, S j) :=
    DFinsupp.basis fun j => finBasis K (S j)
  have hc : ∀ (v : ⨁ j, S j) p, c.repr v p = (finBasis K (S p.1)).repr (v p.1) p.2 :=
    fun _ _ => rfl
  have hDv : ∀ (v : ⨁ j, S j) j, (D v) j = t j • v j := fun _ _ => rfl
  have hdet : LinearMap.det D = ∏ j, t j ^ finrank K (S j) := by
    have hm : LinearMap.toMatrix c c D = Matrix.diagonal fun p => t p.1 := by
      ext p q
      rw [LinearMap.toMatrix_apply, hc, hDv, map_smul, Finsupp.smul_apply, ← hc, c.repr_self,
        Matrix.diagonal_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases hpq : p = q
      · simp [hpq]
      · simp [hpq, Ne.symm hpq]
    rw [← LinearMap.det_toMatrix c, hm, Matrix.det_diagonal, Fintype.prod_sigma]
    simp
  rw [hτ, LinearMap.BilinForm.toMatrix_compLeft, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix, LinearMap.det_conj, hdet]

/-- A linear map that preserves a nondegenerate form does not change Gram determinants. -/
theorem det_toMatrix_comp_eq {κ₀ κ : LinearMap.BilinForm K V} (h0 : κ₀.Nondegenerate)
    (σ : V →ₗ[K] V) (hσ : ∀ x y, κ₀ (σ x) (σ y) = κ₀ x y) :
    (LinearMap.BilinForm.toMatrix b (κ.comp σ σ)).det = (LinearMap.BilinForm.toMatrix b κ).det := by
  have h : ∀ κ' : LinearMap.BilinForm K V, (LinearMap.BilinForm.toMatrix b (κ'.comp σ σ)).det =
      LinearMap.det σ * (LinearMap.BilinForm.toMatrix b κ').det * LinearMap.det σ := fun κ' => by
    rw [LinearMap.BilinForm.toMatrix_comp b b, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      LinearMap.det_toMatrix]
  have h1 := h κ₀
  rw [show κ₀.comp σ σ = κ₀ from LinearMap.ext₂ hσ] at h1
  have h2 : (LinearMap.BilinForm.toMatrix b κ₀).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 h0
  have h3 : LinearMap.det σ * LinearMap.det σ = 1 :=
    mul_left_cancel₀ h2 (by linear_combination -h1)
  rw [h]
  linear_combination (LinearMap.BilinForm.toMatrix b κ).det * h3

end FurtherProofs.VerlindeVolume
