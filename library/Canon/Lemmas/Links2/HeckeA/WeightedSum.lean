import Canon.Lemmas.Links2.HeckeA.StandardBasis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Eigenvectors in the Hecke algebra of type A

The quadratic relation `T ^ 2 = a T + b` of the generators has two roots. For a scalar `c` with
`b c ^ 2 = a c + 1` the sum of the basis vectors `T_π` with the weights `c ^ ℓ(π)` is an eigenvector
of all generators, on both sides, with the eigenvalue `b c`.

## Main results

* `Published2.HeckeA.T_mul_weightedSum`, `Published2.HeckeA.weightedSum_mul_T`: the products with
  the generators.
* `Published2.HeckeA.weightedSum_mul_self`: the square of the sum is a multiple of it.
-/

namespace Published2.HeckeA

open Garside.Perm Finset

variable {R : Type*} [CommRing R] {a b c : R} {m : ℕ}

/-- A sum over all permutations, by the pairs that differ by a transposition of two neighbouring
values. -/
theorem sum_perm_eq_sum_filter {M : Type*} [AddCommMonoid M] (F : Equiv.Perm (Fin (m + 1)) → M) (i : Fin m) :
    ∑ π, F π = ∑ π with π⁻¹ i.castSucc < π⁻¹ i.succ, (F π + F (adjSwap i * π)) := by
  rw [← sum_filter_add_sum_filter_not univ fun π : Equiv.Perm (Fin (m + 1)) => π⁻¹ i.castSucc < π⁻¹ i.succ,
    sum_add_distrib]
  congr 1
  refine (sum_equiv (Equiv.mulLeft (adjSwap i)) (fun π => ?_) fun π _ => rfl).symm
  have h : π⁻¹ i.castSucc ≠ π⁻¹ i.succ := fun e => i.castSucc_lt_succ.ne (π⁻¹.injective e)
  rw [mem_filter_univ, mem_filter_univ, Equiv.coe_mulLeft, mul_inv_rev, adjSwap_inv, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, adjSwap_castSucc, adjSwap_succ, not_lt]
  exact h.le_iff_lt.symm

/-- The weighted sum is an eigenvector of every generator. -/
theorem T_mul_weightedSum (h : b * c ^ 2 = a * c + 1) (i : Fin m) :
    (HeckeAlgebraB.T a b i : HeckeAlgebraB R a b (m + 1)) *
        ∑ π, c ^ invCount π • standardBasis a b (m + 1) π =
      (b * c) • ∑ π, c ^ invCount π • standardBasis a b (m + 1) π := by
  rw [mul_sum, smul_sum, sum_perm_eq_sum_filter _ i, sum_perm_eq_sum_filter _ i]
  refine sum_congr rfl fun π hπ => ?_
  rw [mem_filter_univ] at hπ
  have hπ' : (adjSwap i * π)⁻¹ i.succ < (adjSwap i * π)⁻¹ i.castSucc := by
    simpa [mul_inv_rev] using hπ
  rw [mul_smul_comm, mul_smul_comm, T_mul_standardBasis_of_lt a b hπ, T_mul_standardBasis_of_gt a b hπ',
    adjSwap_mul_cancel_left, invCount_adjSwap_mul_of_lt hπ, pow_succ]
  have e : c ^ invCount π * (b * c ^ 2) = c ^ invCount π * (a * c + 1) := by rw [h]
  match_scalars
  · linear_combination -e
  · ring

/-- The weighted sum is an eigenvector of every generator on the right. -/
theorem weightedSum_mul_T (h : b * c ^ 2 = a * c + 1) (i : Fin m) :
    (∑ π, c ^ invCount π • standardBasis a b (m + 1) π) *
        (HeckeAlgebraB.T a b i : HeckeAlgebraB R a b (m + 1)) =
      (b * c) • ∑ π, c ^ invCount π • standardBasis a b (m + 1) π := by
  rw [← Equiv.sum_comp (Equiv.inv _), sum_mul, smul_sum, sum_perm_eq_sum_filter _ i, sum_perm_eq_sum_filter _ i]
  refine sum_congr rfl fun π hπ => ?_
  rw [mem_filter_univ] at hπ
  have hl := invCount_mul_adjSwap_of_lt hπ
  have h1 : standardBasis a b (m + 1) π⁻¹ * (HeckeAlgebraB.T a b i : HeckeAlgebraB R a b (m + 1)) =
      standardBasis a b (m + 1) (π⁻¹ * adjSwap i) := by
    rw [← standardBasis_adjSwap, standardBasis_mul]
    rw [hl, invCount_adjSwap]
  have h2 : standardBasis a b (m + 1) (π⁻¹ * adjSwap i) *
        (HeckeAlgebraB.T a b i : HeckeAlgebraB R a b (m + 1)) =
      a • standardBasis a b (m + 1) (π⁻¹ * adjSwap i) + b • standardBasis a b (m + 1) π⁻¹ := by
    rw [← h1, mul_assoc, HeckeAlgebraB.T_mul_self, mul_add, mul_smul_comm, Algebra.algebraMap_eq_smul_one,
      mul_smul_comm, mul_one]
  rw [Equiv.inv_apply, mul_inv_rev, adjSwap_inv, smul_mul_assoc, smul_mul_assoc, h1, h2, hl,
    pow_succ]
  have e : c ^ invCount π⁻¹ * (b * c ^ 2) = c ^ invCount π⁻¹ * (a * c + 1) := by rw [h]
  match_scalars
  · linear_combination -e
  · ring

/-- For `b c ^ 2 = a c + 1` a basis vector multiplies the weighted sum by a power of `b c`. -/
theorem standardBasis_mul_weightedSum {n : ℕ} (h : b * c ^ 2 = a * c + 1) (ρ : Equiv.Perm (Fin n)) :
    standardBasis a b n ρ * ∑ π, c ^ invCount π • standardBasis a b n π =
      (b * c) ^ invCount ρ • ∑ π, c ^ invCount π • standardBasis a b n π := by
  obtain ⟨w, hw⟩ := exists_isReducedWord ρ
  rw [standardBasis_apply a b hw, ← length_eq_invCount hw]
  clear hw
  rcases n with _ | m
  · obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun i => i.elim0
    simp
  · induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, mul_assoc, ih, mul_smul_comm, T_mul_weightedSum (m := m) h i, smul_smul,
        List.length_cons, pow_succ]

/-- The square of the weighted sum is a multiple of it. -/
theorem weightedSum_mul_self {n : ℕ} (h : b * c ^ 2 = a * c + 1) :
    (∑ π, c ^ invCount π • standardBasis a b n π) * ∑ π, c ^ invCount π • standardBasis a b n π =
      (∑ π : Equiv.Perm (Fin n), (b * c ^ 2) ^ invCount π) •
        ∑ π, c ^ invCount π • standardBasis a b n π := by
  rw [sum_mul, sum_smul]
  refine sum_congr rfl fun ρ _ => ?_
  rw [smul_mul_assoc, standardBasis_mul_weightedSum h, smul_smul, ← mul_pow]
  congr 2
  ring

/-- The standard trace of the weighted sum is `1`. -/
theorem standardTrace_weightedSum (a b c : R) (n : ℕ) :
    standardTrace a b n (∑ π, c ^ invCount π • standardBasis a b n π) = 1 := by
  rw [map_sum, sum_eq_single 1]
  · rw [map_smul, standardTrace_standardBasis, if_pos rfl, invCount_one, pow_zero, one_smul]
  · intro π _ hπ
    rw [map_smul, standardTrace_standardBasis, if_neg hπ, smul_zero]
  · exact fun h => absurd (mem_univ _) h

end Published2.HeckeA
