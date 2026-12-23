import Canon.Lemmas.Algebra.TwistedBialgebra
import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal

/-!
# The twisted tensor square and the graded tensor product

The twisted product on the tensor square of a graded algebra depends on a unit `q` and a pairing
of degrees. For `q = -1` and the product of the degrees it is the product with the sign rule of
graded algebras, which Mathlib has as `GradedTensorProduct`:
`FurtherNotions.of_twistedBialgebra_mul`.
-/

open scoped TensorProduct DirectSum

namespace FurtherNotions

/-- Agreement with Mathlib. For a `ℤ`-graded algebra, `q = -1` and the pairing `m · n = m n` the
twisted product on `B ⊗ B` is the product of Mathlib's graded tensor product, in which
`(x₁ ⊗ x₂) (y₁ ⊗ y₂) = (-1) ^ (|x₂| |y₁|) (x₁ y₁) ⊗ (x₂ y₂)`. -/
theorem of_twistedBialgebra_mul {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (ℬ : ℤ → Submodule R B) [GradedAlgebra ℬ] (s t : B ⊗[R] B) :
    GradedTensorProduct.of R ℬ ℬ (TwistedBialgebra.mul (-1) AddMonoidHom.mul ℬ s t) =
      GradedTensorProduct.of R ℬ ℬ s * GradedTensorProduct.of R ℬ ℬ t := by
  induction s using TwistedBialgebra.induction_of_mem ℬ with
  | h0 => simp only [map_zero, LinearMap.zero_apply, zero_mul]
  | hadd s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs', add_mul]
  | hmem μ₁ μ₂ x₁ x₂ hx₁ hx₂ =>
    induction t using TwistedBialgebra.induction_of_mem ℬ with
    | h0 => simp only [map_zero, mul_zero]
    | hadd t t' ht ht' => simp only [map_add, ht, ht', mul_add]
    | hmem ν₁ ν₂ y₁ y₂ hy₁ hy₂ =>
      have h := GradedTensorProduct.tmul_coe_mul_coe_tmul (R := R) ℬ ℬ x₁ ⟨x₂, hx₂⟩ ⟨y₁, hy₁⟩ y₂
      rw [TwistedBialgebra.mul_tmul_of_mem _ _ ℬ x₁ y₂ hx₂ hy₁, map_smul]
      refine Eq.trans ?_ h.symm
      rcases Int.even_or_odd (μ₂ * ν₁) with he | ho
      · have h1 : (-1 : Rˣ) ^ (-(AddMonoidHom.mul μ₂ ν₁ : ℤ)) = 1 := he.neg.neg_one_zpow
        rw [h1, Units.val_one, one_smul]
        exact ((congrArg (· • _) he.neg_one_zpow).trans (one_smul ℤˣ _)).symm
      · have h1 : (-1 : Rˣ) ^ (-(AddMonoidHom.mul μ₂ ν₁ : ℤ)) = -1 := ho.neg.neg_one_zpow
        rw [h1, Units.val_neg, Units.val_one, neg_smul, one_smul]
        exact ((congrArg (· • _) ho.neg_one_zpow).trans
          ((Units.neg_smul 1 _).trans (congrArg _ (one_smul ℤˣ _)))).symm

end FurtherNotions
