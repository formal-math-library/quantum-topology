import Canon.Published3.Changemaker.StandardBasis
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-!
# The largest change of a coin

In a changemaker the coins that are smaller than a given one give change for every amount up to
their sum. So a coin that is not tight has a largest change, and it contains the previous coin. If
its indices are consecutive, it is determined by their number.
-/

namespace Published3

open Finset

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

theorem Iio_succ_eq_insert (j : Fin n) : Iio j.succ = insert j.castSucc (Iio j.castSucc) := by
  ext a
  have h : (j.castSucc : ℕ) = j := rfl
  rw [mem_insert, mem_Iio, mem_Iio, Fin.lt_def, Fin.lt_def, Fin.ext_iff, Fin.val_succ, h]
  omega

theorem IsChangemaker.one_le (h : IsChangemaker σ) (i : Fin (n + 1)) : 1 ≤ σ i :=
  h.zero_eq ▸ h.monotone (Fin.zero_le i)

theorem IsChangemaker.le_one_add_sum (h : IsChangemaker σ) (j : Fin (n + 1)) :
    σ j ≤ 1 + ∑ i ∈ Iio j, σ i := by
  by_contra! hlt
  have h0 : 0 ≤ ∑ i ∈ Iio j, σ i := sum_nonneg fun i _ => zero_le_one.trans (h.one_le i)
  have h1 : ∑ i ∈ Iio j, σ i + σ j ≤ ∑ i, σ i := by
    rw [← sum_singleton σ j, ← sum_union (by simp)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      zero_le_one.trans (h.one_le i)
  obtain ⟨A, hA⟩ := h.exists_sum_eq (1 + ∑ i ∈ Iio j, σ i) (by linarith) (by linarith)
  by_cases hj : ∃ a ∈ A, j ≤ a
  · obtain ⟨a, ha, hja⟩ := hj
    have h2 := single_le_sum (f := σ) (fun i _ => zero_le_one.trans (h.one_le i)) ha
    have h3 := h.monotone hja
    linarith
  · push Not at hj
    have h2 : ∑ i ∈ A, σ i ≤ ∑ i ∈ Iio j, σ i :=
      sum_le_sum_of_subset_of_nonneg (fun a ha => mem_Iio.2 (hj a ha)) fun i _ _ =>
        zero_le_one.trans (h.one_le i)
    linarith

/-- The smaller coins give change for every amount up to their sum. -/
theorem IsChangemaker.exists_subset_Iio (h : IsChangemaker σ) (j : Fin (n + 1)) :
    ∀ k, 0 ≤ k → k ≤ ∑ i ∈ Iio j, σ i → ∃ A ⊆ Iio j, ∑ i ∈ A, σ i = k := by
  induction j using Fin.induction with
  | zero =>
    intro k h0 h1
    refine ⟨∅, empty_subset _, ?_⟩
    rw [show Iio (0 : Fin (n + 1)) = ∅ by ext; simp, sum_empty] at h1
    rw [sum_empty]
    exact le_antisymm h0 h1
  | succ j ih =>
    intro k h0 h1
    have hI := Iio_succ_eq_insert j
    rw [hI, sum_insert (by simp)] at h1
    obtain h2 | h2 := le_or_gt k (∑ i ∈ Iio j.castSucc, σ i)
    · obtain ⟨A, hA, hk⟩ := ih k h0 h2
      exact ⟨A, hA.trans (hI ▸ subset_insert _ _), hk⟩
    · have h3 := h.le_one_add_sum j.castSucc
      obtain ⟨A, hA, hk⟩ := ih (k - σ j.castSucc) (by linarith) (by linarith)
      refine ⟨insert j.castSucc A, hI ▸ insert_subset_insert _ hA, ?_⟩
      rw [sum_insert fun hj => by simpa using hA hj, hk]
      ring

namespace Changemaker

/-- The change of a coin that is not tight, and that it is the largest one. -/
theorem changeSet_spec (h : IsChangemaker σ) {j : Fin (n + 1)} (hj : ¬ IsTight σ j) :
    changeSet σ j ⊆ Iio j ∧ ∑ i ∈ changeSet σ j, σ i = σ j ∧
      ∀ B ⊆ Iio j, ∑ i ∈ B, σ i = σ j → toColex B ≤ toColex (changeSet σ j) := by
  have h1 : σ j ≤ ∑ i ∈ Iio j, σ i := by
    have h2 := h.le_one_add_sum j
    have h3 : σ j ≠ 1 + ∑ i ∈ Iio j, σ i := hj
    omega
  obtain ⟨A, hA, hk⟩ := h.exists_subset_Iio j (σ j) (zero_le_one.trans (h.one_le j)) h1
  obtain ⟨B, hB, hB'⟩ := exists_mem_eq_sup ((Iio j).powerset.filter fun A => ∑ i ∈ A, σ i = σ j)
    ⟨A, mem_filter.2 ⟨mem_powerset.2 hA, hk⟩⟩ toColex
  rw [mem_filter, mem_powerset] at hB
  have hc : changeSet σ j = B := by rw [changeSet, hB', ofColex_toColex]
  refine ⟨hc ▸ hB.1, hc ▸ hB.2, fun C hC hC' => ?_⟩
  rw [hc, ← hB']
  exact le_sup (f := toColex) (mem_filter.2 ⟨mem_powerset.2 hC, hC'⟩)

/-- The largest change contains the previous coin. -/
theorem castSucc_mem_changeSet (h : IsChangemaker σ) {j : Fin n} (hj : ¬ IsTight σ j.succ) :
    j.castSucc ∈ changeSet σ j.succ := by
  obtain ⟨h1, -, h3⟩ := changeSet_spec h hj
  have hI := Iio_succ_eq_insert j
  have h4 : σ j.succ ≤ σ j.castSucc + ∑ i ∈ Iio j.castSucc, σ i := by
    have h5 := h.le_one_add_sum j.succ
    have h6 : σ j.succ ≠ 1 + ∑ i ∈ Iio j.succ, σ i := hj
    rw [hI, sum_insert (by simp)] at h5 h6
    omega
  have h5 : σ j.castSucc ≤ σ j.succ := h.monotone (Fin.castSucc_lt_succ).le
  obtain ⟨A, hA, hk⟩ := h.exists_subset_Iio j.castSucc (σ j.succ - σ j.castSucc) (by linarith)
    (by linarith)
  have h6 := h3 (insert j.castSucc A) (hI ▸ insert_subset_insert _ hA) (by
    rw [sum_insert fun hj => by simpa using hA hj, hk]
    ring)
  by_contra h7
  obtain ⟨b, hb, hb', hb''⟩ := Colex.toColex_le_toColex.1 h6 (mem_insert_self _ _) h7
  have h8 := h1 hb
  rw [hI, mem_insert] at h8
  obtain rfl | h8 := h8
  · exact h7 hb
  · exact (mem_Iio.1 h8).not_ge hb''

/-- The coefficients of a vector of the standard basis that is not tight. -/
theorem standardVector_apply (h : IsChangemaker σ) {i : Fin (n + 1)} (hi : ¬ IsTight σ i)
    (b : Fin (n + 1)) :
    standardVector σ i b = if b = i then -1 else if b ∈ changeSet σ i then 1 else 0 := by
  have h1 : i ∉ changeSet σ i := fun h1 => by simpa using (changeSet_spec h hi).1 h1
  rw [standardVector, if_neg hi, Pi.add_apply, Pi.neg_apply, sum_apply]
  by_cases hb : b = i
  · subst hb
    simp [Pi.single_apply, h1]
  · simp [Pi.single_apply, hb]

/-- The norm of such a vector is one more than the number of coins in the change. -/
theorem norm_standardVector (h : IsChangemaker σ) {i : Fin (n + 1)} (hi : ¬ IsTight σ i) :
    standardVector σ i ⬝ᵥ standardVector σ i = (#(changeSet σ i) + 1 : ℕ) := by
  have h1 : i ∉ changeSet σ i := fun h1 => by simpa using (changeSet_spec h hi).1 h1
  have h2 (b : Fin (n + 1)) : standardVector σ i b * standardVector σ i b =
      if b ∈ insert i (changeSet σ i) then 1 else 0 := by
    rw [standardVector_apply h hi]
    by_cases hb : b = i
    · simp [hb]
    · by_cases hb' : b ∈ changeSet σ i <;> simp [hb, hb']
  rw [dotProduct, sum_congr rfl fun b _ => h2 b, sum_boole, filter_mem_eq_inter, univ_inter,
    card_insert_of_notMem h1]

/-- A vector that is just right is determined by its index and its norm. -/
theorem mem_changeSet_iff (h : IsChangemaker σ) {i : Fin (n + 1)} (hi : IsJustRight σ i) {N : ℕ}
    (hN : standardVector σ i ⬝ᵥ standardVector σ i = N) (b : Fin (n + 1)) :
    b ∈ changeSet σ i ↔ b < i ∧ (i : ℕ) < b + N := by
  obtain rfl | ⟨j, rfl⟩ := i.eq_zero_or_eq_succ
  · exact (hi.1 (by simpa [IsTight, h.zero_eq] using sum_eq_zero (by simp))).elim
  have h1 := castSucc_mem_changeSet h hi.1
  have h2 := (changeSet_spec h hi.1).1
  have h3 := (changeSet σ j.succ).min'_mem ⟨_, h1⟩
  have h4 : changeSet σ j.succ = Ico ((changeSet σ j.succ).min' ⟨_, h1⟩) j.succ := by
    ext b
    refine ⟨fun hb => mem_Ico.2 ⟨min'_le _ _ hb, mem_Iio.1 (h2 hb)⟩, fun hb => ?_⟩
    rw [mem_Ico] at hb
    exact hi.2.out (mem_coe.2 h3) (mem_coe.2 h1) ⟨hb.1, Fin.le_castSucc_iff.2 hb.2⟩
  generalize (changeSet σ j.succ).min' ⟨_, h1⟩ = a at h3 h4
  have h5 : a < j.succ := mem_Iio.1 (h2 h3)
  rw [norm_standardVector h hi.1, h4, Fin.card_Ico] at hN
  have h6 : (j.succ : ℕ) - a + 1 = N := by exact_mod_cast hN
  rw [h4, mem_Ico, Fin.le_def, Fin.lt_def]
  rw [Fin.lt_def] at h5
  omega

end Changemaker

end Published3
