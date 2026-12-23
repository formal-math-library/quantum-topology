/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.TropicalARun
import Canon.Cluster.UpperAlgebras
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ExchangeableBlock

/-!
# Runs of mutations in a block, and the tropical ensemble map

Mutations at the indices of the first block act on the points that are trivial in the second one as
in the seed of the first block.  The linear map of an exchange matrix carries the tropical
mutations of the cluster `A`-variety to those of the cluster Poisson variety.

## Main statements

* `FurtherTheorems.ThetaBases.principalARun_sumElim_one`;
* `FurtherTheorems.ThetaBases.tropicalARun_sumElim_zero`;
* `FurtherTheorems.ThetaBases.tropicalXMutation_mulVec`.
-/

namespace FurtherTheorems.ThetaBases

open Cluster GarsideBaxter.DonaldsonThomas Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **A run in the first block** moves the variables of a point that has the value `1` at the
second block, and the coefficients `1`, as in the seed of the first block. -/
theorem principalARun_sumElim_one {K : Type*} [Field K] (ks : List ι) :
    ∀ (η : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) (x : ι → K),
      (fun s => principalARun η (ks.map Sum.inl) (Sum.elim (Sum.elim x 1) 1) (.inl s)) =
        Sum.elim (fun i => principalARun (η.submatrix Sum.inl Sum.inl) ks (Sum.elim x 1) (.inl i))
          1 := by
  induction ks with
  | nil => exact fun _ _ => rfl
  | cons k ks ih =>
    intro η x
    set y := principalAMutation (η.submatrix Sum.inl Sum.inl) k (Sum.elim x 1) (.inl k) with hy
    have h1 : principalAMutation (η.submatrix Sum.inl Sum.inl) k (Sum.elim x 1) =
        Sum.elim (Function.update x k y) 1 := by
      funext s
      rcases s with i | i
      · by_cases hi : i = k
        · subst hi
          simp [hy]
        · simp [principalAMutation, hi]
      · by_cases hi : i = k <;> simp [principalAMutation, hi]
    have h2 : principalAMutation η (Sum.inl k) (Sum.elim (Sum.elim x 1) 1) =
        Sum.elim (Sum.elim (Function.update x k y) 1) 1 := by
      funext s
      rcases s with (i | i) | i
      · by_cases hi : i = k
        · subst hi
          simp [hy, principalAMutation, Fintype.prod_sum_type, -Sum.elim_update_left]
        · simp [principalAMutation, hi, -Sum.elim_update_left]
      · simp [principalAMutation, -Sum.elim_update_left]
      · by_cases hi : i = Sum.inl k <;> simp [principalAMutation, hi, -Sum.elim_update_left]
    rw [List.map_cons, principalARun, principalARun, h1, h2, ih,
      submatrix_matrixMutation_comp Sum.inl_injective]

/-- **A tropical run in the first block** moves a point that vanishes at the second one as in the
seed of the first block. -/
theorem tropicalARun_sumElim_zero (ks : List ι) :
    ∀ (η : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) (n : ι → ℤ),
      tropicalARun η (ks.map Sum.inl) (Sum.elim n 0) =
        Sum.elim (tropicalARun (η.submatrix Sum.inl Sum.inl) ks n) 0 := by
  induction ks with
  | nil => exact fun _ _ => rfl
  | cons k ks ih =>
    intro η n
    have h : tropicalAMutation η (Sum.inl k) (Sum.elim n 0) =
        Sum.elim (tropicalAMutation (η.submatrix Sum.inl Sum.inl) k n) 0 := by
      funext s
      rcases s with i | i
      · by_cases hi : i = k
        · subst hi
          simp [tropicalAMutation, Fintype.sum_sum_type]
        · simp [tropicalAMutation, hi]
      · simp [tropicalAMutation]
    rw [List.map_cons, tropicalARun, tropicalARun, h, ih,
      submatrix_matrixMutation_comp Sum.inl_injective]

/-- **The tropical ensemble map** carries the tropical mutation of the cluster `A`-variety to that
of the cluster Poisson variety. -/
theorem tropicalXMutation_mulVec {η : Matrix ι ι ℤ} {k : ι} (hk : η k k = 0) (m : ι → ℤ) :
    tropicalXMutation η k (η *ᵥ m) = matrixMutation id η k *ᵥ tropicalAMutation η k m := by
  set P := ∑ j, max (η k j) 0 * m j with hP
  set M := ∑ j, max (-η k j) 0 * m j with hM
  have hx : (η *ᵥ m) k = P - M := by
    rw [hP, hM, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← sub_mul, max_zero_sub_max_neg_zero]
  have hother : ∀ j, j ≠ k → tropicalAMutation η k m j = m j := fun j hj =>
    Function.update_of_ne hj _ _
  have hself : tropicalAMutation η k m k = -m k + min P M := Function.update_self _ _ _
  funext i
  have hsplit : (matrixMutation id η k *ᵥ tropicalAMutation η k m) i =
      -η i k * (-m k + min P M) + ∑ j ∈ Finset.univ.erase k, matrixMutation id η k i j * m j := by
    rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hself,
      matrixMutation_of_eq id η k i k (.inr rfl)]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [hother j (Finset.ne_of_mem_erase hj)]
  rw [hsplit]
  by_cases hi : i = k
  · subst hi
    rw [tropicalXMutation, if_pos rfl, hk, neg_zero, zero_mul, zero_add, mulVec, dotProduct,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hk, zero_mul, zero_add,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [matrixMutation_of_eq id η i i j (.inl rfl), neg_mul]
  · have hsum : ∑ j ∈ Finset.univ.erase k, matrixMutation id η k i j * m j =
        (η *ᵥ m) i - η i k * m k + max (η i k) 0 * (P - M) + η i k * M := by
      rw [← hx, mulVec, mulVec, dotProduct, dotProduct, hM,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ (fun j => η k j * m j) (Finset.mem_univ k),
        ← Finset.add_sum_erase _ (fun j => max (-η k j) 0 * m j) (Finset.mem_univ k), hk,
        neg_zero, max_self, zero_mul, zero_add, zero_add, add_sub_cancel_left, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [matrixMutation_of_ne id η k i j hi (Finset.ne_of_mem_erase hj)]
      simp only [id]
      ring
    rw [tropicalXMutation, if_neg hi, hx, hsum]
    rcases lt_trichotomy (η i k) 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h, max_eq_right h.le]
      rcases le_total P M with h' | h'
      · rw [min_eq_left h', min_eq_right (by linarith)]; ring
      · rw [min_eq_right h', min_eq_left (by linarith)]; ring
    · rw [h]; simp
    · rw [Int.sign_eq_one_of_pos h, max_eq_left h.le]
      rcases le_total P M with h' | h'
      · rw [min_eq_left h', min_eq_left (by linarith)]; ring
      · rw [min_eq_right h', min_eq_right (by linarith)]; ring

end FurtherTheorems.ThetaBases
