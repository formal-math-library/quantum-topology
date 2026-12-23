import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.Coalgebra.Basic

/-!
# Coalgebra structures from a linear form and dual bases

Let `A` be an algebra over a commutative semiring `R`, let `ε : A →ₗ[R] R` be a linear form and
let `(x i, y i)`, `i ∈ s`, be a finite family of pairs of elements of `A` such that
`∑ ε (a * x i) • y i = a` and `∑ ε (y i * a) • x i = a` for every `a` (dual bases for the bilinear
form `(a, b) ↦ ε (a * b)`).  Then `a ↦ ∑ (a * x i) ⊗ y i` is a coassociative coproduct with
counit `ε`, and it satisfies both Frobenius laws.

This file works over semirings and depends on Mathlib alone, so that it can be used next to any
variant of the definition of a Frobenius algebra.  Over rings, the element `∑ x i ⊗ y i` is a
central tensor in the sense of `Canon.Lemmas.Frobenius.CentralTensor`, where the same coproduct
is written `z ↦ e * (1 ⊗ z)`.
-/

open scoped TensorProduct

namespace Frobenius

variable {R : Type*} {A : Type*} {ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The coproduct attached to a finite family of pairs `(x i, y i)`:
`a ↦ ∑ i ∈ s, (a * x i) ⊗ y i`. -/
noncomputable def copairingComul (R : Type*) {A : Type*} {ι : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (s : Finset ι) (x y : ι → A) : A →ₗ[R] A ⊗[R] A :=
  ∑ i ∈ s, (TensorProduct.mk R A A).flip (y i) ∘ₗ LinearMap.mulRight R (x i)

/-- The value of `copairingComul` at `a` is `∑ (a * x i) ⊗ y i`. -/
theorem copairingComul_apply (s : Finset ι) (x y : ι → A) (a : A) :
    copairingComul R s x y a = ∑ i ∈ s, (a * x i) ⊗ₜ[R] y i := by
  simp [copairingComul]

/-- A copairing for the form `(a, b) ↦ ε (a * b)` is central:
`∑ (a * x i) ⊗ y i = ∑ x i ⊗ (y i * a)`. -/
theorem sum_mul_tmul_eq_sum_tmul_mul (ε : A →ₗ[R] R) (s : Finset ι) (x y : ι → A)
    (h₁ : ∀ a, ∑ i ∈ s, ε (a * x i) • y i = a) (h₂ : ∀ a, ∑ i ∈ s, ε (y i * a) • x i = a)
    (a : A) : ∑ i ∈ s, (a * x i) ⊗ₜ[R] y i = ∑ i ∈ s, x i ⊗ₜ[R] (y i * a) := by
  calc ∑ i ∈ s, (a * x i) ⊗ₜ[R] y i
      = ∑ i ∈ s, ∑ j ∈ s, ε (y j * (a * x i)) • (x j ⊗ₜ[R] y i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← h₂ (a * x i)]
        simp [TensorProduct.sum_tmul, TensorProduct.smul_tmul']
    _ = ∑ j ∈ s, ∑ i ∈ s, ε (y j * a * x i) • (x j ⊗ₜ[R] y i) := by
        rw [Finset.sum_comm]
        simp [mul_assoc]
    _ = ∑ j ∈ s, x j ⊗ₜ[R] (y j * a) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [← h₁ (y j * a)]
        simp [TensorProduct.tmul_sum, TensorProduct.tmul_smul]

/-- For a copairing, the value of `copairingComul` at `a` is also `∑ x i ⊗ (y i * a)`. -/
theorem copairingComul_apply' (ε : A →ₗ[R] R) (s : Finset ι) (x y : ι → A)
    (h₁ : ∀ a, ∑ i ∈ s, ε (a * x i) • y i = a) (h₂ : ∀ a, ∑ i ∈ s, ε (y i * a) • x i = a)
    (a : A) : copairingComul R s x y a = ∑ i ∈ s, x i ⊗ₜ[R] (y i * a) := by
  rw [copairingComul_apply, sum_mul_tmul_eq_sum_tmul_mul ε s x y h₁ h₂]

/-- `copairingComul` is coassociative when the family is a copairing for `ε`. -/
theorem copairingComul_coassoc (ε : A →ₗ[R] R) (s : Finset ι) (x y : ι → A)
    (h₁ : ∀ a, ∑ i ∈ s, ε (a * x i) • y i = a) (h₂ : ∀ a, ∑ i ∈ s, ε (y i * a) • x i = a) :
    (TensorProduct.assoc R A A A).toLinearMap ∘ₗ (copairingComul R s x y).rTensor A ∘ₗ
      copairingComul R s x y = (copairingComul R s x y).lTensor A ∘ₗ copairingComul R s x y := by
  ext a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  calc TensorProduct.assoc R A A A ((copairingComul R s x y).rTensor A (copairingComul R s x y a))
      = ∑ j ∈ s, ∑ i ∈ s, x i ⊗ₜ[R] ((y i * a * x j) ⊗ₜ[R] y j) := by
        rw [copairingComul_apply, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearMap.rTensor_tmul, copairingComul_apply' ε s x y h₁ h₂, TensorProduct.sum_tmul,
          map_sum]
        simp [mul_assoc]
    _ = ∑ i ∈ s, x i ⊗ₜ[R] copairingComul R s x y (y i * a) := by
        rw [Finset.sum_comm]
        simp [copairingComul_apply, TensorProduct.tmul_sum]
    _ = (copairingComul R s x y).lTensor A (copairingComul R s x y a) := by
        rw [copairingComul_apply' ε s x y h₁ h₂ a, map_sum]
        simp

/-- `ε` is a left counit for `copairingComul`. -/
theorem rTensor_comp_copairingComul (ε : A →ₗ[R] R) (s : Finset ι) (x y : ι → A)
    (h₁ : ∀ a, ∑ i ∈ s, ε (a * x i) • y i = a) :
    ε.rTensor A ∘ₗ copairingComul R s x y = TensorProduct.mk R R A 1 := by
  ext a
  simp only [LinearMap.comp_apply, copairingComul_apply, map_sum, LinearMap.rTensor_tmul,
    TensorProduct.mk_apply]
  conv_rhs => rw [← h₁ a]
  simp [TensorProduct.tmul_sum, TensorProduct.smul_tmul']

/-- `ε` is a right counit for `copairingComul`. -/
theorem lTensor_comp_copairingComul (ε : A →ₗ[R] R) (s : Finset ι) (x y : ι → A)
    (h₁ : ∀ a, ∑ i ∈ s, ε (a * x i) • y i = a) (h₂ : ∀ a, ∑ i ∈ s, ε (y i * a) • x i = a) :
    ε.lTensor A ∘ₗ copairingComul R s x y = (TensorProduct.mk R A R).flip 1 := by
  ext a
  simp only [LinearMap.comp_apply, copairingComul_apply' ε s x y h₁ h₂, map_sum,
    LinearMap.lTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply]
  conv_rhs => rw [← h₂ a]
  simp [TensorProduct.sum_tmul, TensorProduct.smul_tmul]

/-- The coalgebra structure on an algebra `A` given by a linear form `ε` and a finite family of
pairs `(x i, y i)` with `∑ ε (a * x i) • y i = a = ∑ ε (y i * a) • x i`: the counit is `ε` and
the coproduct is `a ↦ ∑ (a * x i) ⊗ y i`. -/
@[reducible]
noncomputable def coalgebraOfCopairing (ε : A →ₗ[R] R) (s : Finset ι) (x y : ι → A)
    (h₁ : ∀ a, ∑ i ∈ s, ε (a * x i) • y i = a) (h₂ : ∀ a, ∑ i ∈ s, ε (y i * a) • x i = a) :
    Coalgebra R A where
  comul := copairingComul R s x y
  counit := ε
  coassoc := copairingComul_coassoc ε s x y h₁ h₂
  rTensor_counit_comp_comul := rTensor_comp_copairingComul ε s x y h₁
  lTensor_counit_comp_comul := lTensor_comp_copairingComul ε s x y h₁ h₂

/-- First Frobenius law for `copairingComul`: `Δ (a * b) = (a ⊗ 1) · Δ b`. -/
theorem copairingComul_comp_mul_eq_rTensor (s : Finset ι) (x y : ι → A) :
    copairingComul R s x y ∘ₗ LinearMap.mul' R A =
      (LinearMap.mul' R A).rTensor A ∘ₗ (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
        (copairingComul R s x y).lTensor A := by
  apply TensorProduct.ext'
  intro a b
  simp [copairingComul_apply, TensorProduct.tmul_sum, mul_assoc]

/-- Second Frobenius law for `copairingComul`: `Δ (a * b) = Δ a · (1 ⊗ b)`. -/
theorem copairingComul_comp_mul_eq_lTensor (ε : A →ₗ[R] R) (s : Finset ι) (x y : ι → A)
    (h₁ : ∀ a, ∑ i ∈ s, ε (a * x i) • y i = a) (h₂ : ∀ a, ∑ i ∈ s, ε (y i * a) • x i = a) :
    copairingComul R s x y ∘ₗ LinearMap.mul' R A =
      (LinearMap.mul' R A).lTensor A ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (copairingComul R s x y).rTensor A := by
  apply TensorProduct.ext'
  intro a b
  simp [copairingComul_apply' ε s x y h₁ h₂, TensorProduct.sum_tmul, mul_assoc]

/-- Twisting a copairing by a unit `u`: the form `a ↦ ε (a * u)` has the copairing
`(x i * u⁻¹, y i)`; first identity. -/
theorem twist_left (ε : A →ₗ[R] R) (s : Finset ι) (x y : ι → A)
    (h₁ : ∀ a, ∑ i ∈ s, ε (a * x i) • y i = a) (u : Aˣ) (a : A) :
    ∑ i ∈ s, (ε ∘ₗ LinearMap.mulRight R (u : A)) (a * (x i * (↑u⁻¹ : A))) • y i = a := by
  simpa [mul_assoc] using h₁ a

/-- Twisting a copairing by a unit `u`: the form `a ↦ ε (a * u)` has the copairing
`(x i * u⁻¹, y i)`; second identity. -/
theorem twist_right (ε : A →ₗ[R] R) (s : Finset ι) (x y : ι → A)
    (h₂ : ∀ a, ∑ i ∈ s, ε (y i * a) • x i = a) (u : Aˣ) (a : A) :
    ∑ i ∈ s, (ε ∘ₗ LinearMap.mulRight R (u : A)) (y i * a) • (x i * (↑u⁻¹ : A)) = a := by
  have h := congrArg (· * (↑u⁻¹ : A)) (h₂ (a * u))
  simpa [Finset.sum_mul, mul_assoc] using h

end Frobenius

namespace Frobenius

variable {R : Type*} {A : Type*} {ι κ : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- A copairing for the form `(a, b) ↦ ε (a * b)` is unique: if `(x, y)` satisfies the second
identity and `(x', y')` the first one, then `∑ x i ⊗ y i = ∑ x' j ⊗ y' j`. -/
theorem copairing_unique (ε : A →ₗ[R] R) (s : Finset ι) (x y : ι → A) (t : Finset κ)
    (x' y' : κ → A) (h₂ : ∀ a, ∑ i ∈ s, ε (y i * a) • x i = a)
    (h₁' : ∀ a, ∑ j ∈ t, ε (a * x' j) • y' j = a) :
    ∑ i ∈ s, x i ⊗ₜ[R] y i = ∑ j ∈ t, x' j ⊗ₜ[R] y' j := by
  calc ∑ i ∈ s, x i ⊗ₜ[R] y i
      = ∑ i ∈ s, ∑ j ∈ t, ε (y i * x' j) • (x i ⊗ₜ[R] y' j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← h₁' (y i)]
        simp [TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    _ = ∑ j ∈ t, ∑ i ∈ s, ε (y i * x' j) • (x i ⊗ₜ[R] y' j) := Finset.sum_comm
    _ = ∑ j ∈ t, x' j ⊗ₜ[R] y' j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [← h₂ (x' j)]
        simp [TensorProduct.sum_tmul, TensorProduct.smul_tmul']

end Frobenius

/-- Two coalgebra structures with the same coproduct and the same counit are equal. -/
theorem Frobenius.coalgebra_ext {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (c₁ c₂ : Coalgebra R A)
    (hm : @Coalgebra.comul R A _ _ _ c₁.toCoalgebraStruct =
      @Coalgebra.comul R A _ _ _ c₂.toCoalgebraStruct)
    (hc : @Coalgebra.counit R A _ _ _ c₁.toCoalgebraStruct =
      @Coalgebra.counit R A _ _ _ c₂.toCoalgebraStruct) : c₁ = c₂ := by
  cases c₁ with | @mk s₁ _ _ _ =>
  cases c₂ with | @mk s₂ _ _ _ =>
  cases s₁ with | mk m₁ e₁ =>
  cases s₂ with | mk m₂ e₂ =>
  have hm' : m₁ = m₂ := hm
  have hc' : e₁ = e₂ := hc
  subst hm' hc'
  rfl
