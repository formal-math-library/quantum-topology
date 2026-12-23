/-
The pairings of the summands of an arc algebra are symmetric and non-degenerate.
-/
import Canon.Lemmas.Links2.ArcAlgebra.Laws

/-!
# The pairings of the summands of an arc algebra

The pairings of `F_A(W(b)a)` and `F_A(W(a)b)` are symmetric in `a` and `b` and non-degenerate.
-/

open scoped TensorProduct
open PiTensorProduct (tprod)

namespace Published2.ArcAlgebra

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Coalgebra R A]
  [FrobeniusAlgebra R A] {P Q : Type*} [Finite P]

/-- The pairing is symmetric. -/
theorem pairing_comm (b a : P ≃ Q) (x : Summand R A b a) (y : Summand R A a b) :
    pairing R A b a x y = pairing R A a b y x := by
  induction x using PiTensorProduct.induction_on with
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | smul_tprod r x =>
    induction y using PiTensorProduct.induction_on with
    | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | smul_tprod s y =>
      simp only [map_smul, LinearMap.smul_apply, pairing_tprod]
      rw [smul_comm, ← (Circle.mirror a b).prod_comp]
      congr 2
      refine Finset.prod_congr rfl fun C _ => ?_
      have h : Circle.mirror b a (Circle.mirror a b C) = C := by
        induction C using Quotient.inductionOn with | _ p => rfl
      rw [h, mul_comm]

/-- The pairing is non-degenerate. -/
theorem eq_zero_of_pairing_eq_zero (b a : P ≃ Q) (x : Summand R A b a)
    (h : ∀ y, pairing R A b a x y = 0) : x = 0 := by
  have h1 : ∀ (z : Summand R A b a) (c : Circle b a → A), pairing R A b a z
      (tprod R fun C => c ((Circle.mirror b a).symm C)) =
        FrobeniusAlgebra.counitPow (Coalgebra.counit : A →ₗ[R] R) _ (tprod R c * z) := by
    intro z c
    induction z using PiTensorProduct.induction_on with
    | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, mul_add, h₁, h₂]
    | smul_tprod r z =>
      simp only [map_smul, LinearMap.smul_apply, pairing_tprod, mul_smul_comm,
        PiTensorProduct.tprod_mul_tprod, FrobeniusAlgebra.counitPow_tprod, Pi.mul_apply,
        Equiv.symm_apply_apply, mul_comm (z _)]
  refine FrobeniusAlgebra.eq_of_counitPow_mul_eq (Coalgebra.counit : A →ₗ[R] R) _ _
    (FrobeniusAlgebra.sum_counit_mul_smul Finset.univ _ _
      (FrobeniusAlgebra.sum_choose_tmul_eq_comul_one R A)) fun c => ?_
  rw [← h1, h, mul_zero, map_zero]

end Published2.ArcAlgebra
