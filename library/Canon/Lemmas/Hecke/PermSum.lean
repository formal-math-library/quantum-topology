/-
The generating function of the number of inversions of the permutations of `Fin n`.
-/
import Canon.Lemmas.Garside.Inversion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Fin

/-!
# The generating function of the number of inversions

A permutation of `Fin (n + 1)` is determined by its value `p` at `0` and by the permutation `e`
of `Fin n` that lists the remaining values in their order; its number of inversions is the sum of
`p` and of the number of inversions of `e`.  Summing over all permutations gives the product
formula for the generating function of the number of inversions.

## Main results

* `Garside.Perm.insertZero p e`: the permutation with the value `p` at `0` and the remaining
  values listed by `e`.
* `Garside.Perm.invCount_insertZero`: its number of inversions is `p + invCount e`.
* `Garside.Perm.sum_pow_invCount`: the sum of `t ^ invCount π` over the permutations `π` of
  `Fin n` is the product of the sums `1 + t + ⋯ + t ^ j` for `j < n`.
* `Garside.Perm.sum_neg_one_pow_invCount`: for `n ≥ 2` the sum of the signs `(-1) ^ invCount π`
  is zero.
-/

open Equiv Finset

namespace Garside.Perm

variable {n : ℕ}

/-- The permutation of `Fin (n + 1)` that sends `0` to `p` and `j + 1` to the point of rank `e j`
among the points other than `p`. -/
def insertZero (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  p.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, e)

/-- The value of `insertZero p e` at `0` is `p`. -/
@[simp] theorem insertZero_zero (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    insertZero p e 0 = p := by
  rw [insertZero, Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_zero]
  exact Fin.cycleRange_symm_zero p

/-- The value of `insertZero p e` at `j + 1` is the point of rank `e j` among the points other
than `p`. -/
@[simp] theorem insertZero_succ (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) (j : Fin n) :
    insertZero p e j.succ = p.succAbove (e j) := by
  rw [insertZero, Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
    Equiv.refl_apply]
  exact Fin.cycleRange_symm_succ p (e j)

/-- A permutation of `Fin (n + 1)` is `insertZero p e` for exactly one pair `(p, e)`. -/
theorem insertZero_bijective :
    Function.Bijective fun x : Fin (n + 1) × Equiv.Perm (Fin n) => insertZero x.1 x.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨p, e⟩ ⟨p', e'⟩ h
    have hp : p = p' := by
      have := congrArg (fun π : Equiv.Perm (Fin (n + 1)) => π 0) h
      simpa using this
    subst hp
    refine Prod.ext rfl (Equiv.ext fun j => ?_)
    have := congrArg (fun π : Equiv.Perm (Fin (n + 1)) => π j.succ) h
    simp only [insertZero_succ] at this
    exact Fin.succAbove_right_injective this
  · rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fin, Nat.factorial_succ]

/-- The number of points `j` of `Fin n` with `j < p` is `p`, for `p ≤ n`. -/
theorem card_filter_castSucc_lt (p : Fin (n + 1)) :
    (univ.filter fun j : Fin n => j.castSucc < p).card = p := by
  have h : (univ.filter fun j : Fin n => j.castSucc < p).card =
      ((range n).filter fun i => i < (p : ℕ)).card := by
    rw [card_filter, card_filter,
      ← Fin.sum_univ_eq_sum_range (fun i => if i < (p : ℕ) then 1 else 0)]
    rfl
  rw [h]
  have h2 : (range n).filter (fun i => i < (p : ℕ)) = range p := by
    ext i
    simp only [mem_filter, mem_range]
    have := p.isLt
    omega
  rw [h2, card_range]

/-- The number of inversions of `insertZero p e` is `p` plus the number of inversions of `e`. -/
theorem invCount_insertZero (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    invCount (insertZero p e) = p + invCount e := by
  have h1 : invCount (insertZero p e) =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        if a < b ∧ insertZero p e b < insertZero p e a then 1 else 0 := by
    rw [invCount, inversions, card_filter, Fintype.sum_prod_type]
  have h2 : invCount e = ∑ a : Fin n, ∑ b : Fin n, if a < b ∧ e b < e a then 1 else 0 := by
    rw [invCount, inversions, card_filter, Fintype.sum_prod_type]
  have h3 : (p : ℕ) = ∑ b : Fin n, if (e b).castSucc < p then 1 else 0 := by
    rw [← card_filter_castSucc_lt p, card_filter]
    exact (Equiv.sum_comp e fun j : Fin n => if j.castSucc < p then 1 else 0).symm
  rw [h1, h2, h3, Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp only [lt_self_iff_false, false_and, if_false, zero_add, insertZero_zero, insertZero_succ,
      Fin.succ_pos, true_and, Fin.succAbove_lt_iff_castSucc_lt]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.not_lt_zero, false_and, if_false, zero_add, insertZero_succ,
      Fin.succ_lt_succ_iff, Fin.succAbove_lt_succAbove_iff]

/-- **The generating function of the number of inversions.**  The sum of `t ^ invCount π` over
the permutations `π` of `Fin n` is the product of the sums `1 + t + ⋯ + t ^ j` for `j < n`. -/
theorem sum_pow_invCount {R : Type*} [CommSemiring R] (t : R) (n : ℕ) :
    ∑ π : Equiv.Perm (Fin n), t ^ invCount π = ∏ j ∈ range n, ∑ i ∈ range (j + 1), t ^ i := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique, prod_range_zero]
    simp [invCount, inversions]
  | succ n ih =>
    rw [prod_range_succ, ← ih, ← Fintype.sum_bijective _ insertZero_bijective
      (fun x : Fin (n + 1) × Equiv.Perm (Fin n) => t ^ (x.1 : ℕ) * t ^ invCount x.2)
      (fun π => t ^ invCount π) (fun x => by rw [invCount_insertZero, pow_add]),
      Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun i => t ^ i) (n + 1), mul_comm,
      Finset.sum_mul_sum]

/-- For `n ≥ 2` the sum of the signs `(-1) ^ invCount π` over the permutations of `Fin n` is
zero. -/
theorem sum_neg_one_pow_invCount {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    ∑ π : Equiv.Perm (Fin n), (-1 : R) ^ invCount π = 0 := by
  rw [sum_pow_invCount]
  refine prod_eq_zero (i := 1) (mem_range.2 (by omega)) ?_
  simp [sum_range_succ]

/-- A sum over the permutations of two points has two terms, for the identity and for the
transposition. -/
theorem sum_perm_fin_two {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 2) → M) :
    ∑ π : Equiv.Perm (Fin 2), f π = f 1 + f (Equiv.swap 0 1) := by
  have hu : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hu, sum_pair (by decide)]

end Garside.Perm
