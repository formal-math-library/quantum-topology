/-
Changemaker vectors and the standard basis of their orthogonal complement.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

/-!
# Changemakers and standard vectors

Section 3.4 of Greene's paper on the lens space realisation problem.  A vector `σ` of
`Fin (n + 1) → ℤ` is a changemaker if it starts with `1`, is monotone and never exceeds one more
than the sum of the previous entries.  Then every amount up to the total is a subset sum, and
every index `j ≠ 0` has a standard vector orthogonal to `σ`, with entry `-1` at `j` and support
in the indices `≤ j`.

## Main results

* `Greene.IsChangemaker.exists_subset_sum_eq`: making change from an initial segment.
* `Greene.isChangemaker_iff_exists_subset_sum_eq`: the two descriptions agree.
* `Greene.IsChangemaker.standardVector_dotProduct`: standard vectors are orthogonal to `σ`.
* `Greene.IsChangemaker.standardVector_pred`: their entry at `j - 1`.
* `Greene.IsChangemaker.neg_one_le_standardVector_dotProduct`: pairings are at least `-1`.
* `Greene.IsChangemaker.three_le_dotProduct_self_of_gappy`: the vector after a gap has norm `≥ 3`.
* `Greene.IsChangemaker.eq_zero_of_pos_of_gt`: a unique negative entry `-1` is at the largest
  index of the support, unless the norm is `2`.
-/

open Finset

namespace Greene

variable {n : ℕ}

/-- A vector is a changemaker if its first entry is `1`, it is monotone, and each later entry is
at most one more than the sum of the entries before it. -/
structure IsChangemaker (σ : Fin (n + 1) → ℤ) : Prop where
  /-- The first entry is `1`. -/
  zero_eq : σ 0 = 1
  /-- The entries increase weakly. -/
  monotone : Monotone σ
  /-- No entry exceeds one more than the sum of the entries before it. -/
  le_one_add : ∀ j, j ≠ 0 → σ j ≤ 1 + ∑ i ∈ Iio j, σ i

/-- The entry at `j` of `σ` is tight if it is one more than the sum of the entries before it. -/
def IsTightAt (σ : Fin (n + 1) → ℤ) (j : Fin (n + 1)) : Prop :=
  σ j = 1 + ∑ i ∈ Iio j, σ i

instance (σ : Fin (n + 1) → ℤ) (j : Fin (n + 1)) : Decidable (IsTightAt σ j) :=
  inferInstanceAs (Decidable (_ = _))

/-- The subsets of the indices before `j` whose entries add up to the entry at `j`. -/
def changeSets (σ : Fin (n + 1) → ℤ) (j : Fin (n + 1)) : Finset (Finset (Fin (n + 1))) :=
  (Iio j).powerset.filter fun A => ∑ i ∈ A, σ i = σ j

/-- The colexicographically largest subset of the indices before `j` whose entries add up to the
entry at `j`, empty if there is none. -/
def maxSet (σ : Fin (n + 1) → ℤ) (j : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  ofColex (((changeSets σ j).image toColex).max.unbotD ⊥)

/-- The standard vector of index `j` orthogonal to a changemaker `σ`. -/
def standardVector (σ : Fin (n + 1) → ℤ) (j : Fin (n + 1)) : Fin (n + 1) → ℤ := fun i =>
  if i = j then -1
  else if IsTightAt σ j then (if i = 0 then 2 else if i < j then 1 else 0)
  else if i ∈ maxSet σ j then 1 else 0

variable {σ : Fin (n + 1) → ℤ}

namespace IsChangemaker

/-- All entries of a changemaker are at least `1`. -/
theorem one_le (h : IsChangemaker σ) (i : Fin (n + 1)) : 1 ≤ σ i :=
  h.zero_eq ▸ h.monotone (Fin.zero_le i)

/-- All entries of a changemaker are positive. -/
theorem pos (h : IsChangemaker σ) (i : Fin (n + 1)) : 0 < σ i :=
  lt_of_lt_of_le one_pos (h.one_le i)

/-- Sums of entries of a changemaker are nonnegative. -/
theorem sum_nonneg (h : IsChangemaker σ) (s : Finset (Fin (n + 1))) : 0 ≤ ∑ i ∈ s, σ i :=
  Finset.sum_nonneg fun i _ => (h.pos i).le

/-- Change can be made in every amount up to the sum of an initial segment. -/
theorem exists_subset_sum_eq (h : IsChangemaker σ) :
    ∀ (m : ℕ) (k : ℤ), 0 ≤ k → k ≤ ∑ i ∈ univ.filter (fun i : Fin (n + 1) => (i : ℕ) < m), σ i →
      ∃ A ⊆ univ.filter (fun i : Fin (n + 1) => (i : ℕ) < m), ∑ i ∈ A, σ i = k
  | 0, k, h0, hk => ⟨∅, empty_subset _, by simp at hk ⊢; omega⟩
  | m + 1, k, h0, hk => by
    have hmono : univ.filter (fun i : Fin (n + 1) => (i : ℕ) < m) ⊆
        univ.filter (fun i : Fin (n + 1) => (i : ℕ) < m + 1) := fun i hi => by simp at hi ⊢; omega
    by_cases hm : m < n + 1
    · let j : Fin (n + 1) := ⟨m, hm⟩
      have hset : univ.filter (fun i : Fin (n + 1) => (i : ℕ) < m + 1) =
          insert j (univ.filter fun i : Fin (n + 1) => (i : ℕ) < m) := by
        ext i
        simp [j, Fin.ext_iff, le_iff_eq_or_lt]
      have hj : j ∉ univ.filter (fun i : Fin (n + 1) => (i : ℕ) < m) := by simp [j]
      rw [hset, sum_insert hj] at hk
      by_cases hk' : k ≤ ∑ i ∈ univ.filter (fun i : Fin (n + 1) => (i : ℕ) < m), σ i
      · obtain ⟨A, hA, hAk⟩ := exists_subset_sum_eq h m k h0 hk'
        exact ⟨A, hA.trans hmono, hAk⟩
      · have hIio : univ.filter (fun i : Fin (n + 1) => (i : ℕ) < m) = Iio j := by
          ext i
          simp [j, Fin.lt_def]
        have hle : σ j ≤ k := by
          by_cases hj0 : j = 0
          · have : 0 ≤ ∑ i ∈ Iio j, σ i := h.sum_nonneg _
            rw [hIio] at hk'
            rw [hj0, h.zero_eq]
            omega
          · have := h.le_one_add j hj0
            rw [hIio] at hk'
            omega
        obtain ⟨A, hA, hAk⟩ := exists_subset_sum_eq h m (k - σ j) (by omega) (by omega)
        have hjA : j ∉ A := fun hmem => hj (hA hmem)
        exact ⟨insert j A, hset ▸ insert_subset_insert j hA, by rw [sum_insert hjA]; omega⟩
    · have hall : univ.filter (fun i : Fin (n + 1) => (i : ℕ) < m + 1) =
          univ.filter (fun i : Fin (n + 1) => (i : ℕ) < m) :=
        filter_congr fun i _ => by omega
      rw [hall] at hk ⊢
      exact exists_subset_sum_eq h m k h0 hk

/-- Change can be made in every amount up to the sum of the entries before `j`. -/
theorem exists_subset_Iio_sum_eq (h : IsChangemaker σ) (j : Fin (n + 1)) {k : ℤ} (h0 : 0 ≤ k)
    (hk : k ≤ ∑ i ∈ Iio j, σ i) : ∃ A ⊆ Iio j, ∑ i ∈ A, σ i = k := by
  have hIio : univ.filter (fun i : Fin (n + 1) => (i : ℕ) < j) = Iio j := by ext i; simp
  simpa only [hIio] using h.exists_subset_sum_eq j k h0 (by rwa [hIio])

end IsChangemaker

/-- The two descriptions of changemakers in Greene's definition agree: the inequalities hold if
and only if every amount up to the total is a subset sum. -/
theorem isChangemaker_iff_exists_subset_sum_eq (h0 : σ 0 = 1) (hm : Monotone σ) :
    IsChangemaker σ ↔
      ∀ k : ℤ, 0 ≤ k → k ≤ ∑ i, σ i → ∃ A : Finset (Fin (n + 1)), ∑ i ∈ A, σ i = k := by
  refine ⟨fun h k hk hk' => ?_, fun h => ⟨h0, hm, fun j hj => ?_⟩⟩
  · have hall : univ.filter (fun i : Fin (n + 1) => (i : ℕ) < n + 1) = univ :=
      filter_true_of_mem fun i _ => i.isLt
    obtain ⟨A, -, hA⟩ := h.exists_subset_sum_eq (n + 1) k hk (by rwa [hall])
    exact ⟨A, hA⟩
  · have hpos : ∀ i, 0 < σ i := fun i => lt_of_lt_of_le (h0 ▸ one_pos) (hm (Fin.zero_le i))
    by_contra hlt
    push Not at hlt
    have hS : 0 ≤ ∑ i ∈ Iio j, σ i := sum_nonneg fun i _ => (hpos i).le
    have hj' : σ j ≤ ∑ i, σ i := single_le_sum (fun i _ => (hpos i).le) (mem_univ j)
    obtain ⟨A, hA⟩ := h (σ j - 1) (by omega) (by omega)
    by_cases hsub : A ⊆ Iio j
    · have := sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (hpos i).le
      omega
    · obtain ⟨i, hiA, hi⟩ := not_subset.1 hsub
      have h1 : σ j ≤ σ i := hm (by simpa using hi)
      have h2 : σ i ≤ ∑ x ∈ A, σ x := single_le_sum (fun x _ => (hpos x).le) hiA
      omega

theorem maxSet_subset (σ : Fin (n + 1) → ℤ) (j : Fin (n + 1)) : maxSet σ j ⊆ Iio j := by
  unfold maxSet
  cases hmax : ((changeSets σ j).image toColex).max with
  | bot => simp
  | coe a =>
    obtain ⟨A, hA, rfl⟩ := mem_image.1 (mem_of_max hmax)
    simpa using mem_powerset.1 (mem_filter.1 hA).1

/-- A member of the largest subset lies before `j`. -/
theorem lt_of_mem_maxSet {i j : Fin (n + 1)} (hi : i ∈ maxSet σ j) : i < j :=
  mem_Iio.1 (maxSet_subset σ j hi)

/-- The largest subset is at least as large as every subset that makes change for the entry. -/
theorem toColex_le_maxSet {A : Finset (Fin (n + 1))} {j : Fin (n + 1)} (hA : A ⊆ Iio j)
    (hsum : ∑ i ∈ A, σ i = σ j) : toColex A ≤ toColex (maxSet σ j) := by
  have hmem : toColex A ∈ (changeSets σ j).image toColex :=
    mem_image_of_mem _ (mem_filter.2 ⟨mem_powerset.2 hA, hsum⟩)
  obtain ⟨a, ha⟩ := max_of_mem hmem
  have := le_max hmem
  rw [ha] at this
  simp only [maxSet, ha, WithBot.unbotD_coe, toColex_ofColex]
  exact_mod_cast this

/-- The value of the standard vector at its own index. -/
@[simp]
theorem standardVector_self (σ : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    standardVector σ j j = -1 := if_pos rfl

/-- The standard vector vanishes after its index. -/
theorem standardVector_of_gt {i j : Fin (n + 1)} (hij : j < i) : standardVector σ j i = 0 := by
  have h1 : i ∉ maxSet σ j := fun hi => (lt_asymm hij) (lt_of_mem_maxSet hi)
  have h2 : i ≠ 0 := (Fin.zero_le j).trans_lt hij |>.ne'
  simp [standardVector, hij.ne', h1, h2, lt_asymm hij]

/-- The standard vector is nonnegative away from its index. -/
theorem standardVector_nonneg {i j : Fin (n + 1)} (hij : i ≠ j) : 0 ≤ standardVector σ j i := by
  simp only [standardVector, if_neg hij]
  split_ifs <;> norm_num

/-- The standard vector takes the value `2` only at `0`, and only if its index is tight. -/
theorem standardVector_le_one {i j : Fin (n + 1)} (h : ¬ IsTightAt σ j ∨ i ≠ 0) :
    standardVector σ j i ≤ 1 := by
  by_cases hij : i = j
  · simp [hij]
  simp only [standardVector, if_neg hij]
  split_ifs with h1 h2 <;> first | omega | exact (h.elim (· h1) (· h2)).elim

/-- A standard vector at a tight index. -/
theorem standardVector_of_isTightAt {j : Fin (n + 1)} (h : IsTightAt σ j) (i : Fin (n + 1)) :
    standardVector σ j i =
      if i = j then -1 else if i = 0 then 2 else if i < j then 1 else 0 := by
  simp [standardVector, h]

/-- A standard vector at an index that is not tight. -/
theorem standardVector_of_not_isTightAt {j : Fin (n + 1)} (h : ¬ IsTightAt σ j)
    (i : Fin (n + 1)) :
    standardVector σ j i = if i = j then -1 else if i ∈ maxSet σ j then 1 else 0 := by
  simp [standardVector, h]

namespace IsChangemaker

/-- At an index that is not tight, the largest subset makes change for the entry. -/
theorem sum_maxSet (h : IsChangemaker σ) {j : Fin (n + 1)} (hj : j ≠ 0) (ht : ¬ IsTightAt σ j) :
    ∑ i ∈ maxSet σ j, σ i = σ j := by
  have hlt : σ j ≤ ∑ i ∈ Iio j, σ i := by
    have h1 := h.le_one_add j hj
    have h2 : σ j ≠ 1 + ∑ i ∈ Iio j, σ i := ht
    omega
  obtain ⟨A, hA, hsum⟩ := h.exists_subset_Iio_sum_eq j (h.pos j).le hlt
  have hmem : toColex A ∈ (changeSets σ j).image toColex :=
    mem_image_of_mem _ (mem_filter.2 ⟨mem_powerset.2 hA, hsum⟩)
  obtain ⟨a, ha⟩ := max_of_mem hmem
  obtain ⟨B, hB, rfl⟩ := mem_image.1 (mem_of_max ha)
  simpa [maxSet, ha] using (mem_filter.1 hB).2

/-- The pairing of a vector with a standard vector at a tight index. -/
theorem dotProduct_standardVector_of_isTightAt {j : Fin (n + 1)} (hj : j ≠ 0)
    (ht : IsTightAt σ j) (z : Fin (n + 1) → ℤ) :
    standardVector σ j ⬝ᵥ z = -z j + z 0 + ∑ i ∈ Iio j, z i := by
  have hv : ∀ i, standardVector σ j i * z i =
      (if i = j then -z i else 0) + (if i = 0 then z i else 0) +
        (if i ∈ Iio j then z i else 0) := fun i => by
    rw [standardVector_of_isTightAt ht]
    by_cases h1 : i = j
    · subst h1; simp [hj]
    by_cases h2 : i = 0
    · subst h2; simp [h1, Fin.pos_iff_ne_zero.2 hj]; ring
    simp [h1, h2]
  simp only [dotProduct, hv, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_ite_mem,
    univ_inter]

/-- The pairing of a vector with a standard vector at an index that is not tight. -/
theorem dotProduct_standardVector_of_not_isTightAt {j : Fin (n + 1)} (ht : ¬ IsTightAt σ j)
    (z : Fin (n + 1) → ℤ) :
    standardVector σ j ⬝ᵥ z = -z j + ∑ i ∈ maxSet σ j, z i := by
  have hv : ∀ i, standardVector σ j i * z i =
      (if i = j then -z i else 0) + (if i ∈ maxSet σ j then z i else 0) := fun i => by
    rw [standardVector_of_not_isTightAt ht]
    by_cases h1 : i = j
    · subst h1
      have hi : i ∉ maxSet σ i := fun hi => lt_irrefl _ (lt_of_mem_maxSet hi)
      simp [hi]
    by_cases h2 : i ∈ maxSet σ j <;> simp [h1, h2]
  simp only [dotProduct, hv, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_ite_mem,
    univ_inter]

/-- Standard vectors are orthogonal to the changemaker. -/
theorem standardVector_dotProduct (h : IsChangemaker σ) {j : Fin (n + 1)} (hj : j ≠ 0) :
    standardVector σ j ⬝ᵥ σ = 0 := by
  by_cases ht : IsTightAt σ j
  · rw [dotProduct_standardVector_of_isTightAt hj ht, h.zero_eq, add_assoc, ← ht, neg_add_cancel]
  · rw [dotProduct_standardVector_of_not_isTightAt ht, h.sum_maxSet hj ht, neg_add_cancel]

/-- The largest subset contains the index just before `j`. -/
theorem mem_maxSet_of_succ (h : IsChangemaker σ) {i j : Fin (n + 1)} (hij : (i : ℕ) + 1 = j)
    (ht : ¬ IsTightAt σ j) : i ∈ maxSet σ j := by
  have hlt : i < j := by rw [Fin.lt_def]; omega
  have hj : j ≠ 0 := (Fin.zero_le i).trans_lt hlt |>.ne'
  have hins : Iio j = insert i (Iio i) := by
    ext x
    simp only [mem_Iio, mem_insert, Fin.ext_iff, Fin.lt_def]
    omega
  have hle : σ j ≤ ∑ x ∈ Iio j, σ x := by
    have h1 := h.le_one_add j hj
    have h2 : σ j ≠ 1 + ∑ i ∈ Iio j, σ i := ht
    omega
  rw [hins, sum_insert (by simp)] at hle
  obtain ⟨B, hB, hsum⟩ := h.exists_subset_Iio_sum_eq i (k := σ j - σ i)
    (sub_nonneg.2 (h.monotone hlt.le)) (by omega)
  have hiB : i ∉ B := fun hi => lt_irrefl i (mem_Iio.1 (hB hi))
  have hle' : toColex (insert i B) ≤ toColex (maxSet σ j) :=
    toColex_le_maxSet (hins ▸ insert_subset_insert i hB) (by rw [sum_insert hiB, hsum]; ring)
  by_contra hi
  obtain ⟨b, hb, -, hib⟩ := Finset.Colex.toColex_le_toColex.1 hle' (mem_insert_self i B) hi
  have := lt_of_mem_maxSet hb
  rw [Fin.lt_def] at this
  rw [Fin.le_def] at hib
  exact hi (Fin.ext (show (i : ℕ) = b by omega) ▸ hb)

/-- The entry of a standard vector just before its index is `1`, except `2` for a tight `v₁`. -/
theorem standardVector_pred (h : IsChangemaker σ) {i j : Fin (n + 1)} (hij : (i : ℕ) + 1 = j) :
    standardVector σ j i = if IsTightAt σ j ∧ i = 0 then 2 else 1 := by
  have hlt : i < j := by rw [Fin.lt_def]; omega
  by_cases ht : IsTightAt σ j
  · simp [standardVector_of_isTightAt ht, hlt.ne, hlt, ht]
  · simp [standardVector_of_not_isTightAt ht, hlt.ne, h.mem_maxSet_of_succ hij ht, ht]

/-- The pairing of two standard vectors is at least `-1`. -/
theorem neg_one_le_standardVector_dotProduct {i j : Fin (n + 1)} (hi : i ≠ 0) (hj : j ≠ 0)
    (hij : i ≠ j) : -1 ≤ standardVector σ i ⬝ᵥ standardVector σ j := by
  wlog hlt : i < j generalizing i j with key
  · rw [dotProduct_comm]
    exact key hj hi hij.symm ((not_lt.1 hlt).lt_of_ne hij.symm)
  have hnn : ∀ x ∈ univ.erase i, 0 ≤ standardVector σ i x * standardVector σ j x := fun x hx => by
    by_cases hxj : x = j
    · simp [hxj, standardVector_of_gt hlt]
    · exact mul_nonneg (standardVector_nonneg (ne_of_mem_erase hx)) (standardVector_nonneg hxj)
  rw [dotProduct, ← Finset.sum_erase_add _ _ (mem_univ i)]
  have h1 := Finset.sum_nonneg hnn
  have h2 : standardVector σ j i ≤ 1 := standardVector_le_one (Or.inr hi)
  simp only [standardVector_self]
  linarith

/-- A standard vector of norm `2` comes from two equal consecutive entries. -/
theorem eq_of_dotProduct_self_eq_two (h : IsChangemaker σ) {i j : Fin (n + 1)}
    (hij : (i : ℕ) + 1 = j) (h2 : standardVector σ j ⬝ᵥ standardVector σ j = 2) :
    σ j = σ i := by
  have hlt : i < j := by rw [Fin.lt_def]; omega
  have hj : j ≠ 0 := (Fin.zero_le i).trans_lt hlt |>.ne'
  by_cases ht : IsTightAt σ j
  · rw [dotProduct_standardVector_of_isTightAt hj ht, standardVector_self,
      standardVector_of_isTightAt ht 0, if_neg hj.symm, if_pos rfl] at h2
    have := Finset.sum_nonneg (s := Iio j) fun x hx =>
      standardVector_nonneg (σ := σ) (mem_Iio.1 hx).ne
    omega
  · have hone : ∑ x ∈ maxSet σ j, standardVector σ j x = (maxSet σ j).card := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      exact sum_congr rfl fun x hx => by
        simp [standardVector_of_not_isTightAt ht, hx, (lt_of_mem_maxSet hx).ne]
    rw [dotProduct_standardVector_of_not_isTightAt ht, standardVector_self, hone] at h2
    obtain ⟨a, ha⟩ := card_eq_one.1 (show (maxSet σ j).card = 1 by omega)
    have hi := h.mem_maxSet_of_succ hij ht
    rw [ha, mem_singleton] at hi
    rw [← h.sum_maxSet hj ht, ha, sum_singleton, hi]

/-- Standard vectors have norm at least `2`. -/
theorem two_le_dotProduct_self (h : IsChangemaker σ) {j : Fin (n + 1)} (hj : j ≠ 0) :
    2 ≤ standardVector σ j ⬝ᵥ standardVector σ j := by
  let i : Fin (n + 1) := ⟨(j : ℕ) - 1, by omega⟩
  have hpos : (0 : ℕ) < j := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 hj)
  have hij : (i : ℕ) + 1 = j := by simp [i]; omega
  have hne : i ≠ j := fun e => by simp [i, Fin.ext_iff] at e; omega
  have h1 : 1 ≤ standardVector σ j i := by rw [h.standardVector_pred hij]; split_ifs <;> norm_num
  calc (2 : ℤ) ≤ standardVector σ j i * standardVector σ j i +
        standardVector σ j j * standardVector σ j j := by
          simp only [standardVector_self]; nlinarith
    _ = ∑ x ∈ {i, j}, standardVector σ j x * standardVector σ j x := by rw [sum_pair hne]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => mul_self_nonneg _

/-- If `k` is a gappy index of the standard vector of index `j`, then the standard vector of index
`k + 1` has norm at least `3`. -/
theorem three_le_dotProduct_self_of_gappy (h : IsChangemaker σ) {j k l : Fin (n + 1)}
    (ht : ¬ IsTightAt σ j) (hk : k ∈ maxSet σ j) (hkl : (k : ℕ) + 1 = l) (hlj : l < j)
    (hl : l ∉ maxSet σ j) : 3 ≤ standardVector σ l ⬝ᵥ standardVector σ l := by
  have hkl' : k < l := by rw [Fin.lt_def]; omega
  have hl0 : l ≠ 0 := (Fin.zero_le k).trans_lt hkl' |>.ne'
  have hj : j ≠ 0 := (Fin.zero_le l).trans_lt hlj |>.ne'
  by_contra hlt
  have he := h.eq_of_dotProduct_self_eq_two hkl (by have := h.two_le_dotProduct_self hl0; omega)
  have hins : l ∉ (maxSet σ j).erase k := fun hm => hl (mem_of_mem_erase hm)
  have hle : toColex (insert l ((maxSet σ j).erase k)) ≤ toColex (maxSet σ j) := by
    refine toColex_le_maxSet ?_ ?_
    · exact insert_subset (mem_Iio.2 hlj) ((erase_subset _ _).trans (maxSet_subset σ j))
    · rw [sum_insert hins, he, add_sum_erase _ _ hk, h.sum_maxSet hj ht]
  obtain ⟨b, hb, hb', hlb⟩ :=
    Finset.Colex.toColex_le_toColex.1 hle (mem_insert_self _ _) hl
  have hbk : b ≠ k := fun e => absurd (hkl'.trans_le hlb) (by simp [e])
  exact hb' (mem_insert_of_mem (mem_erase.2 ⟨hbk, hb⟩))

/-- A vector orthogonal to a changemaker with a single negative entry `-1`, at `j`, and a positive
entry after `j` has norm `2`. -/
theorem dotProduct_self_eq_two_of_pos_of_gt (h : IsChangemaker σ) {z : Fin (n + 1) → ℤ}
    (hz : z ⬝ᵥ σ = 0) {j k : Fin (n + 1)} (hneg : z j = -1) (hnn : ∀ i, i ≠ j → 0 ≤ z i)
    (hjk : j < k) (hk : 0 < z k) : z ⬝ᵥ z = 2 := by
  have hsplit : ∀ f : Fin (n + 1) → ℤ,
      ∑ x, f x = f j + f k + ∑ x ∈ (univ.erase j).erase k, f x := fun f => by
    rw [← add_sum_erase _ f (mem_univ j), ← add_sum_erase _ f (mem_erase.2 ⟨hjk.ne', mem_univ k⟩)]
    ring
  have hrest : ∀ x ∈ (univ.erase j).erase k, 0 ≤ z x * σ x := fun x hx =>
    mul_nonneg (hnn x (ne_of_mem_erase (mem_of_mem_erase hx))) (h.pos x).le
  have e := hsplit fun x => z x * σ x
  rw [show ∑ x, z x * σ x = 0 from hz, hneg] at e
  have hr := Finset.sum_nonneg hrest
  have hσ := h.monotone hjk.le
  have hp := h.pos k
  have hzk : z k = 1 := by nlinarith
  rw [hzk] at e
  have hzero : ∀ x ∈ (univ.erase j).erase k, z x * σ x = 0 :=
    (sum_eq_zero_iff_of_nonneg hrest).1 (by linarith)
  have hz0 : ∀ x ∈ (univ.erase j).erase k, z x = 0 := fun x hx =>
    (mul_eq_zero.1 (hzero x hx)).resolve_right (h.pos x).ne'
  rw [dotProduct, hsplit fun x => z x * z x, hneg, hzk,
    sum_eq_zero fun x hx => by rw [hz0 x hx, mul_zero]]
  norm_num

/-- The largest index of the support of a vector of norm at least `3` with a single negative
entry `-1`, orthogonal to a changemaker, is the index of that entry. -/
theorem eq_zero_of_pos_of_gt (h : IsChangemaker σ) {z : Fin (n + 1) → ℤ} (hz : z ⬝ᵥ σ = 0)
    {j : Fin (n + 1)} (hneg : z j = -1) (hnn : ∀ i, i ≠ j → 0 ≤ z i) (h3 : 3 ≤ z ⬝ᵥ z)
    {k : Fin (n + 1)} (hjk : j < k) : z k = 0 := by
  by_contra hk
  have := h.dotProduct_self_eq_two_of_pos_of_gt hz hneg hnn hjk
    ((hnn k hjk.ne').lt_of_ne' hk)
  omega

end IsChangemaker

end Greene
