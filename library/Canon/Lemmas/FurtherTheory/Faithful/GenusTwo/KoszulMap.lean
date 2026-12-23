/-
Linear substitutions in quadratic tensors.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Koszul
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear substitutions in quadratic tensors

The symmetric tensor without divergence with given values on the covectors of Plücker transforms
like these values under linear substitutions of the variables.

## Main definitions and results

* `FurtherTheory.Faithful.linearSubst`: the substitution.
* `FurtherTheory.Faithful.eval_koszulTensor_mulVec`: the tensor.
-/

open Matrix MvPolynomial

noncomputable section

namespace FurtherTheory.Faithful

variable {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}

variable (A) in
/-- The substitution `z ↦ A z` in polynomials. -/
def linearSubst : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  aeval fun i => ∑ j, A i j • X j

theorem eval_linearSubst (z : Fin m → ℂ) (p : MvPolynomial (Fin m) ℂ) :
    eval z (linearSubst A p) = eval (A *ᵥ z) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [linearSubst]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, eval_X, linearSubst, aeval_X, map_sum]
    simp [mulVec, dotProduct]

/-- The chain rule. -/
theorem pderiv_linearSubst (a : Fin m) (p : MvPolynomial (Fin m) ℂ) :
    pderiv a (linearSubst A p) = ∑ k, A k a • linearSubst A (pderiv k p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [linearSubst, algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq, smul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h1 : pderiv a (linearSubst A (X i)) = C (A i a) := by
      simp [linearSubst, pderiv_X, Pi.single_apply, smul_eq_C_mul]
    have h2 : ∑ k, A k a • linearSubst A (pderiv k (X i)) = C (A i a) := by
      simp [pderiv_X, Pi.single_apply, smul_eq_C_mul]
    simp only [map_mul, pderiv_mul, map_add, h1, hp, smul_add, Finset.sum_add_distrib, ← h2,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

/-- The divergence of a vector field does not depend on the variables. -/
theorem linearSubst_sum_pderiv (hA : IsUnit A) {Q R : Fin m → MvPolynomial (Fin m) ℂ}
    (h : ∀ i, linearSubst A (Q i) = ∑ a, A i a • R a) :
    linearSubst A (∑ i, pderiv i (Q i)) = ∑ a, pderiv a (R a) := by
  have hA' : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hA
  have h1 : ∀ a, R a = ∑ i, A⁻¹ a i • linearSubst A (Q i) := fun a => by
    have h2 : ∀ b, ∑ i, A⁻¹ a i * A i b = if a = b then 1 else 0 := fun b => by
      rw [← mul_apply, nonsing_inv_mul A hA', one_apply]
    simp only [h, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h2, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  have h3 : ∀ i k, ∑ a, A k a * A⁻¹ a i = if k = i then 1 else 0 := fun i k => by
    rw [← mul_apply, mul_nonsing_inv A hA', one_apply]
  simp only [h1, map_sum, Derivation.map_smul, pderiv_linearSubst, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_comm (A⁻¹ _ i), ← Finset.sum_smul, h3, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The tensor under a linear substitution.** -/
theorem eval_koszulTensor_mulVec {P : Fin m → Fin m → Fin m → Fin m → MvPolynomial (Fin m) ℂ}
    (hA : IsUnit A) (h : ∀ a b c e z, eval (A *ᵥ z) (P a b c e) =
      ∑ a', ∑ b', ∑ c', ∑ e', A a a' * A b b' * A c c' * A e e' * eval z (P a' b' c' e'))
    (a b : Fin m) (z : Fin m → ℂ) : eval (A *ᵥ z) (koszulTensor P a b) =
      ∑ a', ∑ b', A a a' * A b b' * eval z (koszulTensor P a' b') := by
  have h0 : ∀ a b c e, linearSubst A (P a b c e) = ∑ a', A a a' • ∑ c', A c c' • ∑ b', ∑ e',
      (A b b' * A e e') • P a' b' c' e' := fun a b c e => MvPolynomial.funext fun z => by
    rw [eval_linearSubst, h, map_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [smul_eval, map_sum, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    simp only [smul_eval, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun e' _ => by ring
  have h1 : ∀ b c e, linearSubst A (∑ a, pderiv a (P a b c e)) = ∑ c', A c c' • ∑ b', ∑ e',
      (A b b' * A e e') • ∑ a, pderiv a (P a b' c' e') := fun b c e => by
    rw [linearSubst_sum_pderiv hA fun a => h0 a b c e]
    simp only [map_sum, Derivation.map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← Finset.smul_sum, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun b' _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e' _ => Finset.smul_sum.symm
  have h2 : ∀ b e, linearSubst A (∑ c, pderiv c (∑ a, pderiv a (P a b c e))) = ∑ b', ∑ e',
      (A b b' * A e e') • ∑ c, pderiv c (∑ a, pderiv a (P a b' c e')) := fun b e => by
    rw [linearSubst_sum_pderiv hA fun c => h1 b c e]
    simp only [map_sum (pderiv _) (fun b' => ∑ e', _) _, map_sum (pderiv _) (fun e' => _ • _) _,
      Derivation.map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e' _ => Finset.smul_sum.symm
  have h3 : ∀ a b, koszulTensor P a b = ((m + 2 : ℂ) * (m + 1))⁻¹ •
      ∑ c, pderiv c (∑ i, pderiv i (P i a c b)) := fun a b => by simp only [koszulTensor, map_sum]
  rw [← eval_linearSubst, h3, map_smul, h2, smul_eval, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [h3, smul_eval, smul_eval, mul_left_comm]

end FurtherTheory.Faithful

end
