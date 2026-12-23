/-
The ladders of a Hopf algebra are mutually inverse.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Ladders of a Hopf algebra

Let `A` be a Hopf algebra over `R` with coproduct `Δ a = ∑ a₁ ⊗ a₂` and antipode `S`.  The four
linear maps of `A ⊗ A` to itself

* `a ⊗ b ↦ ∑ a₁ ⊗ a₂ b` and `a ⊗ b ↦ ∑ a₁ ⊗ S(a₂) b`,
* `a ⊗ b ↦ ∑ a b₁ ⊗ b₂` and `a ⊗ b ↦ ∑ a S(b₁) ⊗ b₂`

are called ladders, after their pictures in the graphical calculus.  The two ladders of each line
are inverse to each other.

## Main results

* `Hopf.ladderLeftInv_comp_ladderLeft`, `Hopf.ladderLeft_comp_ladderLeftInv`: the first pair.
* `Hopf.ladderRightInv_comp_ladderRight`, `Hopf.ladderRight_comp_ladderRightInv`: the second pair.
-/

open TensorProduct Coalgebra HopfAlgebra

namespace Hopf

variable (R : Type*) (A : Type*) [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- The ladder `a ⊗ b ↦ ∑ a₁ ⊗ a₂ b` of a Hopf algebra. -/
noncomputable def ladderLeft : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
  (LinearMap.mul' R A).lTensor A ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
    (comul (R := R) (A := A)).rTensor A

/-- The ladder `a ⊗ b ↦ ∑ a₁ ⊗ S(a₂) b` of a Hopf algebra. -/
noncomputable def ladderLeftInv : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
  (LinearMap.mul' R A ∘ₗ (antipode R).rTensor A).lTensor A ∘ₗ
    (TensorProduct.assoc R A A A).toLinearMap ∘ₗ (comul (R := R) (A := A)).rTensor A

/-- The ladder `a ⊗ b ↦ ∑ a b₁ ⊗ b₂` of a Hopf algebra. -/
noncomputable def ladderRight : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
  (LinearMap.mul' R A).rTensor A ∘ₗ (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
    (comul (R := R) (A := A)).lTensor A

/-- The ladder `a ⊗ b ↦ ∑ a S(b₁) ⊗ b₂` of a Hopf algebra. -/
noncomputable def ladderRightInv : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
  (LinearMap.mul' R A ∘ₗ (antipode R).lTensor A).rTensor A ∘ₗ
    (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ (comul (R := R) (A := A)).lTensor A

variable {R A}

/-- For a linear map `f` on `A ⊗ A`, the map `id ⊗ f` at a reassociated tensor `s ⊗ c` is
`id ⊗ f(· ⊗ c)` at `s`. -/
theorem lTensor_assoc_tmul (f : A ⊗[R] A →ₗ[R] A) (s : A ⊗[R] A) (c : A) :
    f.lTensor A (TensorProduct.assoc R A A A (s ⊗ₜ[R] c)) =
      (f ∘ₗ (TensorProduct.mk R A A).flip c).lTensor A s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add s₁ s₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]

/-- For a linear map `f` on `A ⊗ A`, the map `f ⊗ id` at a reassociated tensor `c ⊗ s` is
`f(c ⊗ ·) ⊗ id` at `s`. -/
theorem rTensor_assoc_symm_tmul (f : A ⊗[R] A →ₗ[R] A) (c : A) (s : A ⊗[R] A) :
    f.rTensor A ((TensorProduct.assoc R A A A).symm (c ⊗ₜ[R] s)) =
      (f ∘ₗ TensorProduct.mk R A A c).rTensor A s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add s₁ s₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]

/-- The ladder `a ⊗ b ↦ ∑ a₁ ⊗ a₂ b` at a pure tensor. -/
theorem ladderLeft_tmul (a b : A) :
    ladderLeft R A (a ⊗ₜ[R] b) = (LinearMap.mulRight R b).lTensor A (comul a) := by
  simp only [ladderLeft, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    lTensor_assoc_tmul]
  congr 2

/-- The ladder `a ⊗ b ↦ ∑ a₁ ⊗ S(a₂) b` at a pure tensor. -/
theorem ladderLeftInv_tmul (a b : A) :
    ladderLeftInv R A (a ⊗ₜ[R] b) =
      (LinearMap.mulRight R b ∘ₗ antipode R).lTensor A (comul a) := by
  simp only [ladderLeftInv, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    lTensor_assoc_tmul]
  congr 2

/-- The ladder `a ⊗ b ↦ ∑ a b₁ ⊗ b₂` at a pure tensor. -/
theorem ladderRight_tmul (a b : A) :
    ladderRight R A (a ⊗ₜ[R] b) = (LinearMap.mulLeft R a).rTensor A (comul b) := by
  simp only [ladderRight, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    rTensor_assoc_symm_tmul]
  congr 2

/-- The ladder `a ⊗ b ↦ ∑ a S(b₁) ⊗ b₂` at a pure tensor. -/
theorem ladderRightInv_tmul (a b : A) :
    ladderRightInv R A (a ⊗ₜ[R] b) =
      (LinearMap.mulLeft R a ∘ₗ antipode R).rTensor A (comul b) := by
  simp only [ladderRightInv, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    rTensor_assoc_symm_tmul]
  congr 2

/-- The ladder `a ⊗ b ↦ ∑ a₁ ⊗ a₂ b` commutes with right multiplication on the second factor. -/
theorem ladderLeft_lTensor_mulRight (b : A) (s : A ⊗[R] A) :
    ladderLeft R A ((LinearMap.mulRight R b).lTensor A s) =
      (LinearMap.mulRight R b).lTensor A (ladderLeft R A s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [LinearMap.lTensor_tmul, ladderLeft_tmul, ladderLeft_tmul, ← LinearMap.lTensor_comp_apply,
      LinearMap.mulRight_apply, LinearMap.mulRight_mul]
  | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- The ladder `a ⊗ b ↦ ∑ a₁ ⊗ S(a₂) b` commutes with right multiplication on the second
factor. -/
theorem ladderLeftInv_lTensor_mulRight (b : A) (s : A ⊗[R] A) :
    ladderLeftInv R A ((LinearMap.mulRight R b).lTensor A s) =
      (LinearMap.mulRight R b).lTensor A (ladderLeftInv R A s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [LinearMap.lTensor_tmul, ladderLeftInv_tmul, ladderLeftInv_tmul,
      ← LinearMap.lTensor_comp_apply, LinearMap.mulRight_apply, LinearMap.mulRight_mul,
      LinearMap.comp_assoc]
  | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- The ladder `a ⊗ b ↦ ∑ a b₁ ⊗ b₂` commutes with left multiplication on the first factor. -/
theorem ladderRight_rTensor_mulLeft (a : A) (s : A ⊗[R] A) :
    ladderRight R A ((LinearMap.mulLeft R a).rTensor A s) =
      (LinearMap.mulLeft R a).rTensor A (ladderRight R A s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [LinearMap.rTensor_tmul, ladderRight_tmul, ladderRight_tmul, ← LinearMap.rTensor_comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_mul]
  | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- The ladder `a ⊗ b ↦ ∑ a S(b₁) ⊗ b₂` commutes with left multiplication on the first
factor. -/
theorem ladderRightInv_rTensor_mulLeft (a : A) (s : A ⊗[R] A) :
    ladderRightInv R A ((LinearMap.mulLeft R a).rTensor A s) =
      (LinearMap.mulLeft R a).rTensor A (ladderRightInv R A s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [LinearMap.rTensor_tmul, ladderRightInv_tmul, ladderRightInv_tmul,
      ← LinearMap.rTensor_comp_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_mul,
      LinearMap.comp_assoc]
  | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- `∑ a₁ ⊗ S(a₂) a₃ = a ⊗ 1`: the ladder `a ⊗ b ↦ ∑ a₁ ⊗ S(a₂) b` at the coproduct of `a`. -/
theorem ladderLeftInv_comul (a : A) : ladderLeftInv R A (comul a) = a ⊗ₜ[R] 1 := by
  rw [ladderLeftInv, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    coassoc_apply, ← LinearMap.lTensor_comp_apply, LinearMap.comp_assoc,
    mul_antipode_rTensor_comul, LinearMap.lTensor_comp_apply, lTensor_counit_comul,
    LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]

/-- Reassociation commutes with a linear map on the last factor. -/
theorem assoc_tmul_apply (f : A →ₗ[R] A) (s : A ⊗[R] A) (c : A) :
    TensorProduct.assoc R A A A (s ⊗ₜ[R] f c) =
      (f.lTensor A).lTensor A (TensorProduct.assoc R A A A (s ⊗ₜ[R] c)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add s₁ s₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]

/-- Reassociation commutes with a linear map on the first factor. -/
theorem assoc_symm_tmul_apply (f : A →ₗ[R] A) (c : A) (s : A ⊗[R] A) :
    (TensorProduct.assoc R A A A).symm (f c ⊗ₜ[R] s) =
      (f.rTensor A).rTensor A ((TensorProduct.assoc R A A A).symm (c ⊗ₜ[R] s)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add s₁ s₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]

/-- `∑ a₁ ⊗ a₂ S(a₃) = a ⊗ 1`: the ladder `a ⊗ b ↦ ∑ a₁ ⊗ a₂ b` at `∑ a₁ ⊗ S(a₂)`. -/
theorem ladderLeft_lTensor_antipode_comul (a : A) :
    ladderLeft R A ((antipode R).lTensor A (comul a)) = a ⊗ₜ[R] 1 := by
  have h : ∀ t : A ⊗[R] A,
      TensorProduct.assoc R A A A (comul.rTensor A ((antipode R).lTensor A t)) =
        ((antipode R).lTensor A).lTensor A (TensorProduct.assoc R A A A (comul.rTensor A t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, assoc_tmul_apply]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [ladderLeft, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h,
    coassoc_apply, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply,
    LinearMap.comp_assoc, mul_antipode_lTensor_comul,
    LinearMap.lTensor_comp_apply, lTensor_counit_comul, LinearMap.lTensor_tmul,
    Algebra.linearMap_apply, map_one]

/-- `∑ a₁ S(a₂) ⊗ a₃ = 1 ⊗ a`: the ladder `a ⊗ b ↦ ∑ a S(b₁) ⊗ b₂` at the coproduct. -/
theorem ladderRightInv_comul (a : A) : ladderRightInv R A (comul a) = 1 ⊗ₜ[R] a := by
  rw [ladderRightInv, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    coassoc_symm_apply, ← LinearMap.rTensor_comp_apply, LinearMap.comp_assoc,
    mul_antipode_lTensor_comul, LinearMap.rTensor_comp_apply, rTensor_counit_comul,
    LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]

/-- `∑ S(a₁) a₂ ⊗ a₃ = 1 ⊗ a`: the ladder `a ⊗ b ↦ ∑ a b₁ ⊗ b₂` at `∑ S(a₁) ⊗ a₂`. -/
theorem ladderRight_rTensor_antipode_comul (a : A) :
    ladderRight R A ((antipode R).rTensor A (comul a)) = 1 ⊗ₜ[R] a := by
  have h : ∀ t : A ⊗[R] A,
      (TensorProduct.assoc R A A A).symm (comul.lTensor A ((antipode R).rTensor A t)) =
        ((antipode R).rTensor A).rTensor A
          ((TensorProduct.assoc R A A A).symm (comul.lTensor A t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, assoc_symm_tmul_apply]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [ladderRight, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h,
    coassoc_symm_apply, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply,
    LinearMap.comp_assoc, mul_antipode_rTensor_comul,
    LinearMap.rTensor_comp_apply, rTensor_counit_comul, LinearMap.rTensor_tmul,
    Algebra.linearMap_apply, map_one]

/-- The ladder `a ⊗ b ↦ ∑ a₁ ⊗ S(a₂) b` is a left inverse of the ladder
`a ⊗ b ↦ ∑ a₁ ⊗ a₂ b`. -/
theorem ladderLeftInv_comp_ladderLeft : ladderLeftInv R A ∘ₗ ladderLeft R A = LinearMap.id := by
  refine TensorProduct.ext' fun a b => ?_
  rw [LinearMap.comp_apply, ladderLeft_tmul, ladderLeftInv_lTensor_mulRight, ladderLeftInv_comul,
    LinearMap.lTensor_tmul, LinearMap.mulRight_apply, one_mul, LinearMap.id_apply]

/-- The ladder `a ⊗ b ↦ ∑ a₁ ⊗ S(a₂) b` is a right inverse of the ladder
`a ⊗ b ↦ ∑ a₁ ⊗ a₂ b`. -/
theorem ladderLeft_comp_ladderLeftInv : ladderLeft R A ∘ₗ ladderLeftInv R A = LinearMap.id := by
  refine TensorProduct.ext' fun a b => ?_
  rw [LinearMap.comp_apply, ladderLeftInv_tmul, LinearMap.lTensor_comp_apply,
    ladderLeft_lTensor_mulRight, ladderLeft_lTensor_antipode_comul, LinearMap.lTensor_tmul,
    LinearMap.mulRight_apply, one_mul, LinearMap.id_apply]

/-- The ladder `a ⊗ b ↦ ∑ a S(b₁) ⊗ b₂` is a left inverse of the ladder
`a ⊗ b ↦ ∑ a b₁ ⊗ b₂`. -/
theorem ladderRightInv_comp_ladderRight :
    ladderRightInv R A ∘ₗ ladderRight R A = LinearMap.id := by
  refine TensorProduct.ext' fun a b => ?_
  rw [LinearMap.comp_apply, ladderRight_tmul, ladderRightInv_rTensor_mulLeft,
    ladderRightInv_comul, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, mul_one,
    LinearMap.id_apply]

/-- The ladder `a ⊗ b ↦ ∑ a S(b₁) ⊗ b₂` is a right inverse of the ladder
`a ⊗ b ↦ ∑ a b₁ ⊗ b₂`. -/
theorem ladderRight_comp_ladderRightInv :
    ladderRight R A ∘ₗ ladderRightInv R A = LinearMap.id := by
  refine TensorProduct.ext' fun a b => ?_
  rw [LinearMap.comp_apply, ladderRightInv_tmul, LinearMap.rTensor_comp_apply,
    ladderRight_rTensor_mulLeft, ladderRight_rTensor_antipode_comul, LinearMap.rTensor_tmul,
    LinearMap.mulLeft_apply, mul_one, LinearMap.id_apply]

end Hopf
