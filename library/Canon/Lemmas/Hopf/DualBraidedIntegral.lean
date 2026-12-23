/-
Invariant two-sided integrals of the braided Hopf algebra dual to a quasitriangular Hopf algebra.
-/
import Canon.Hopf.LMinus
import Canon.Lemmas.Hopf.AdjointCoinvariants
import Canon.Lemmas.Hopf.LMinus.Comul
import Canon.Lemmas.Hopf.RMatrix

/-!
# Invariant forms and the braided comultiplication

Let `A` be a Hopf algebra over a field with a universal R-matrix `R`, and let
`∇ = Hopf.dualBraidedComul R`, the map dual to the product of the coend of the category of modules.

* `Hopf.isAdInvariant_iff_apply_mul_comm`: `σ` is invariant under the adjoint action exactly
  when `σ (x y) = σ (y S² x)`.
* `Hopf.IsUniversalRMatrix.lid_rTensor_dualBraidedComul`,
  `Hopf.IsUniversalRMatrix.rid_lTensor_dualBraidedComul`: for an invariant `σ` both contractions
  of `∇x` against `σ` are `(id ⊗ σ) (Δ x)`.
* `Hopf.IsUniversalRMatrix.forall_dualBraidedComul_eq_iff`: so an invariant `σ` is a two-sided
  integral for the product dual to `∇` exactly when it is a left integral on `A`.
-/

open TensorProduct HopfAlgebra

namespace Hopf

variable {k : Type*} {A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- A linear form `σ` is invariant under the adjoint action exactly when
`σ (x y) = σ (y S² x)`. -/
theorem isAdInvariant_iff_apply_mul_comm (σ : A →ₗ[k] k) :
    IsAdInvariant k σ ↔ ∀ x y : A, σ (x * y) = σ (y * antipode k (antipode k x)) := by
  simpa [IsAdInvariant] using map_adjoint_eq_counit_smul_iff σ

/-- The flip of `∇x` in terms of `R` and `Δ x`. -/
theorem comm_dualBraidedComul (R : A ⊗[k] A) (x : A) :
    TensorProduct.comm k A A (dualBraidedComul R x) =
      TensorProduct.map (LinearMap.mul' k A) (TensorProduct.lift (adjoint k))
        (TensorProduct.tensorTensorTensorComm k A A A A (R ⊗ₜ[k] Coalgebra.comul x)) := by
  simp [dualBraidedComul]

/-- For an invariant `σ`, `(σ ⊗ id) ∇x = (id ⊗ σ) (Δ x)`. -/
theorem IsUniversalRMatrix.lid_rTensor_dualBraidedComul {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {σ : A →ₗ[k] k} (hσ : IsAdInvariant k σ) (x : A) :
    TensorProduct.lid k A (σ.rTensor A (dualBraidedComul R x)) =
      TensorProduct.rid k A (σ.lTensor A (Coalgebra.comul (R := k) x)) := by
  have hflip : ∀ Z : A ⊗[k] A, TensorProduct.lid k A (σ.rTensor A Z) =
      TensorProduct.rid k A (σ.lTensor A (TensorProduct.comm k A A Z)) := by
    intro Z
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have key : ∀ P X : A ⊗[k] A,
      TensorProduct.rid k A (σ.lTensor A (TensorProduct.map (LinearMap.mul' k A)
        (TensorProduct.lift (adjoint k))
        (TensorProduct.tensorTensorTensorComm k A A A A (P ⊗ₜ[k] X)))) =
      TensorProduct.rid k A ((Coalgebra.counit (R := k)).lTensor A P) *
        TensorProduct.rid k A (σ.lTensor A X) := by
    intro P X
    induction P using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul l r =>
        simp only [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply, TensorProduct.lift.tmul, LinearMap.lTensor_tmul,
          TensorProduct.rid_tmul, hσ b r, smul_mul_smul_comm]
      | add x y hx hy => simp only [tmul_add, map_add, mul_add, hx, hy]
    | add P₁ P₂ h₁ h₂ => simp only [add_tmul, map_add, add_mul, h₁, h₂]
  rw [hflip, comm_dualBraidedComul, key, hR.rid_counit_lTensor, one_mul]

/-- `σ` of a twisted cyclic product: `(σ ⊗ id) ((a ⊗ 1) Z (1 ⊗ e))` is
`(σ ⊗ id) (Z (S² a ⊗ e))`. -/
theorem lid_rTensor_tmul_mul_mul_tmul {σ : A →ₗ[k] k}
    (hσ : ∀ x y : A, σ (x * y) = σ (y * antipode k (antipode k x))) (a e : A) (Z : A ⊗[k] A) :
    TensorProduct.lid k A (σ.rTensor A ((a ⊗ₜ[k] (1 : A)) * Z * ((1 : A) ⊗ₜ[k] e))) =
      TensorProduct.lid k A (σ.rTensor A (Z * (antipode k (antipode k a) ⊗ₜ[k] e))) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [hσ a p]
  | add x y hx hy => simp only [mul_add, add_mul, map_add, hx, hy]

/-- For an invariant `σ`, `(id ⊗ σ) ∇x = (id ⊗ σ) (Δ x)`. -/
theorem IsUniversalRMatrix.rid_lTensor_dualBraidedComul {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {σ : A →ₗ[k] k} (hσ : IsAdInvariant k σ) (x : A) :
    TensorProduct.rid k A (σ.lTensor A (dualBraidedComul R x)) =
      TensorProduct.rid k A (σ.lTensor A (Coalgebra.comul (R := k) x)) := by
  have hflip : ∀ Z : A ⊗[k] A, TensorProduct.rid k A (σ.lTensor A Z) =
      TensorProduct.lid k A (σ.rTensor A (TensorProduct.comm k A A Z)) := by
    intro Z
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  have hsum : ∑ i ∈ s, antipode k (antipode k i.1) ⊗ₜ[k] antipode k i.2 =
      (antipode k).rTensor A R := by
    conv_rhs => rw [← hR.map_antipode, hs]
    simp [map_sum]
  have htr := (isAdInvariant_iff_apply_mul_comm σ).mp hσ
  rw [hflip, comm_dualBraidedComul,
    hR.map_mul'_lift_adjoint_tensorTensorTensorComm_tmul_eq_sum s Prod.fst Prod.snd hs,
    map_sum, map_sum]
  simp only [lid_rTensor_tmul_mul_mul_tmul htr]
  rw [← map_sum, ← map_sum, ← Finset.mul_sum, hsum, hR.mul_comul, mul_assoc,
    hR.mul_antipode_rTensor, mul_one, ← hflip]

/-- For an invariant `σ`, being a two-sided integral for the product dual to `∇` is the same as
being a left integral on `A`. -/
theorem IsUniversalRMatrix.forall_dualBraidedComul_eq_iff {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {σ : A →ₗ[k] k} (hσ : IsAdInvariant k σ) :
    (∀ x : A, TensorProduct.lid k A (σ.rTensor A (dualBraidedComul R x)) = σ x • (1 : A) ∧
      TensorProduct.rid k A (σ.lTensor A (dualBraidedComul R x)) = σ x • (1 : A)) ↔
    ∀ x : A, TensorProduct.rid k A (σ.lTensor A (Coalgebra.comul (R := k) x)) = σ x • (1 : A) := by
  simp only [hR.lid_rTensor_dualBraidedComul hσ, hR.rid_lTensor_dualBraidedComul hσ, and_self]

end Hopf
