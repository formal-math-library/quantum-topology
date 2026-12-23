import Canon.Lemmas.Greene.Changemaker

/-!
# Norms and pairings of standard vectors

The norms and pairings of standard vectors of a changemaker that section 4 of Greene's paper
uses, and the vectors with entries `-1`, `0`, `1` that arise as their sums and differences.

## Main results

* `Greene.IsChangemaker.dotProduct_standardVector_eq_card`: a pairing as a count of indices.
* `Greene.IsChangemaker.exists_four_of_dotProduct_add_one_eq_card`: the shape of the difference of
  two vectors of equal norm with pairing one less than the largest possible.
* `Greene.exists_mul_eq_zero_of_add_eq`: a sum with small entries and non-negative pairing has
  disjoint supports.
-/

open Finset

namespace Greene

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- If a sum of two integer vectors has entries in `-1, 0, 1` and the vectors pair non-negatively,
then their supports are disjoint. -/
theorem exists_mul_eq_zero_of_add_eq {ι : Type*} [Fintype ι] {x y : ι → ℤ}
    (hle : ∀ m, |x m + y m| ≤ 1) (hxy : 0 ≤ x ⬝ᵥ y) (m : ι) : x m * y m = 0 := by
  have hneg : ∀ a, x a * y a ≤ 0 := fun a => by
    have h1 := abs_le.1 (hle a)
    rcases le_or_gt (x a) 0 with hx | hx
    · rcases le_or_gt 0 (y a) with hy | hy
      · exact mul_nonpos_of_nonpos_of_nonneg hx hy
      · rcases eq_or_lt_of_le hx with hx' | hx'
        · simp [hx']
        · omega
    · rcases le_or_gt (y a) 0 with hy | hy
      · exact mul_nonpos_of_nonneg_of_nonpos hx.le hy
      · omega
  exact (sum_eq_zero_iff_of_nonpos fun a _ => hneg a).1
    (le_antisymm (sum_nonpos fun a _ => hneg a) hxy) m (mem_univ m)

namespace IsChangemaker

/-- The values of a standard vector on its largest subset. -/
theorem standardVector_of_mem_maxSet {j i : Fin (n + 1)} (ht : ¬ IsTightAt σ j)
    (hi : i ∈ maxSet σ j) : standardVector σ j i = 1 := by
  simp [standardVector_of_not_isTightAt ht, hi, (lt_of_mem_maxSet hi).ne]

/-- The norm of a standard vector at an index that is not tight. -/
theorem dotProduct_self_of_not_isTightAt {j : Fin (n + 1)} (ht : ¬ IsTightAt σ j) :
    standardVector σ j ⬝ᵥ standardVector σ j = (maxSet σ j).card + 1 := by
  rw [dotProduct_standardVector_of_not_isTightAt ht, standardVector_self,
    sum_congr rfl fun i hi => standardVector_of_mem_maxSet ht hi, sum_const, nsmul_one]
  ring

/-- The norm of a standard vector at a tight index `t` is `t + 4`. -/
theorem dotProduct_self_of_isTightAt {t : Fin (n + 1)} (h0 : t ≠ 0) (ht : IsTightAt σ t) :
    standardVector σ t ⬝ᵥ standardVector σ t = (t : ℕ) + 4 := by
  have hsum : ∑ i ∈ Iio t, standardVector σ t i = (t : ℕ) + 1 := by
    rw [← add_sum_erase (Iio t) _ (mem_Iio.2 (Fin.pos_iff_ne_zero.2 h0)),
      sum_congr rfl (g := fun _ => (1 : ℤ)) fun i hi => ?_]
    · rw [standardVector_of_isTightAt ht, if_neg h0.symm, if_pos rfl, sum_const, nsmul_one,
        card_erase_of_mem (mem_Iio.2 (Fin.pos_iff_ne_zero.2 h0)), Fin.card_Iio]
      have : 0 < (t : ℕ) := Fin.pos_iff_ne_zero.2 h0
      push_cast [Nat.cast_sub this]
      ring
    · have h1 := mem_Iio.1 (mem_of_mem_erase hi)
      simp [standardVector_of_isTightAt ht, h1.ne, ne_of_mem_erase hi, h1]
  rw [dotProduct_standardVector_of_isTightAt h0 ht, hsum, standardVector_self,
    standardVector_of_isTightAt ht, if_neg h0.symm, if_pos rfl]
  ring

/-- Two standard vectors at tight indices `t < j` pair to `t + 2`. -/
theorem dotProduct_of_isTightAt_of_isTightAt {t j : Fin (n + 1)} (h0 : t ≠ 0) (ht : IsTightAt σ t)
    (hj : IsTightAt σ j) (htj : t < j) :
    standardVector σ t ⬝ᵥ standardVector σ j = (t : ℕ) + 2 := by
  have hsum : ∑ i ∈ Iio t, standardVector σ j i = (t : ℕ) + 1 := by
    rw [← add_sum_erase (Iio t) _ (mem_Iio.2 (Fin.pos_iff_ne_zero.2 h0)),
      sum_congr rfl (g := fun _ => (1 : ℤ)) fun i hi => ?_]
    · rw [standardVector_of_isTightAt hj, if_neg ((Fin.pos_iff_ne_zero.2 h0).trans htj).ne,
        if_pos rfl, sum_const, nsmul_one,
        card_erase_of_mem (mem_Iio.2 (Fin.pos_iff_ne_zero.2 h0)), Fin.card_Iio]
      have : 0 < (t : ℕ) := Fin.pos_iff_ne_zero.2 h0
      push_cast [Nat.cast_sub this]
      ring
    · have h1 := (mem_Iio.1 (mem_of_mem_erase hi)).trans htj
      simp [standardVector_of_isTightAt hj, h1.ne, ne_of_mem_erase hi, h1]
  rw [dotProduct_standardVector_of_isTightAt h0 ht, hsum, standardVector_of_isTightAt hj,
    standardVector_of_isTightAt hj, if_neg htj.ne, if_neg h0, if_pos htj,
    if_neg ((Fin.pos_iff_ne_zero.2 h0).trans htj).ne, if_pos rfl]
  ring

/-- A standard vector at a tight index `t` pairs with one that is not tight, has a higher index
or the same norm, to at most `t + 1`. -/
theorem dotProduct_le_of_isTightAt {t j : Fin (n + 1)} (h0 : t ≠ 0) (ht : IsTightAt σ t)
    (hj : ¬ IsTightAt σ j) (htj : t < j) :
    standardVector σ t ⬝ᵥ standardVector σ j ≤ (t : ℕ) + 1 := by
  rw [dotProduct_standardVector_of_isTightAt h0 ht]
  have h1 : 0 ≤ standardVector σ j t := standardVector_nonneg htj.ne
  have h2 : standardVector σ j 0 ≤ 1 := standardVector_le_one (Or.inl hj)
  have h3 : ∑ i ∈ Iio t, standardVector σ j i ≤ ∑ _i ∈ Iio t, (1 : ℤ) :=
    sum_le_sum fun i _ => standardVector_le_one (Or.inl hj)
  simp only [sum_const, nsmul_one, Fin.card_Iio] at h3
  omega

/-- The pairing of two standard vectors at indices that are not tight, as a count. -/
theorem dotProduct_standardVector_eq_card {i j : Fin (n + 1)} (hi : ¬ IsTightAt σ i)
    (hj : ¬ IsTightAt σ j) (hij : i < j) :
    standardVector σ i ⬝ᵥ standardVector σ j =
      (maxSet σ i ∩ maxSet σ j).card - (if i ∈ maxSet σ j then 1 else 0) := by
  rw [dotProduct_standardVector_of_not_isTightAt hi, standardVector_of_not_isTightAt hj,
    if_neg hij.ne]
  have : ∀ x ∈ maxSet σ i, standardVector σ j x = if x ∈ maxSet σ j then 1 else 0 := fun x hx => by
    rw [standardVector_of_not_isTightAt hj, if_neg ((lt_of_mem_maxSet hx).trans hij).ne]
  rw [sum_congr rfl this, sum_boole, filter_mem_eq_inter]
  ring

/-- An index above all members of the largest subset cannot have the same entry as `j`, unless
the largest subset is a single index. -/
theorem card_le_one_of_eq (h : IsChangemaker σ) {i j : Fin (n + 1)} (hij : i < j)
    (hj : ¬ IsTightAt σ j) (hi : i ∉ maxSet σ j) (he : σ i = σ j) : (maxSet σ j).card ≤ 1 := by
  have hle : toColex {i} ≤ toColex (maxSet σ j) :=
    toColex_le_maxSet (singleton_subset_iff.2 (mem_Iio.2 hij)) (by rw [sum_singleton, he])
  obtain ⟨b, hb, -, hib⟩ :=
    Finset.Colex.toColex_le_toColex.1 hle (mem_singleton_self i) hi
  have hs := h.sum_maxSet ((Fin.zero_le i).trans_lt hij).ne' hj
  rw [← add_sum_erase _ _ hb] at hs
  have h1 := h.monotone hib
  have h2 : ∀ x ∈ (maxSet σ j).erase b, 0 ≤ σ x := fun x _ => (h.pos x).le
  have h3 := (sum_eq_zero_iff_of_nonneg h2).1 (by have := Finset.sum_nonneg h2; omega)
  have h4 : (maxSet σ j).erase b = ∅ :=
    eq_empty_of_forall_notMem fun x hx => (h.pos x).ne' (h3 x hx)
  rw [← card_erase_add_one hb, h4, card_empty]

/-- The indices of the difference of two standard vectors of equal norm whose pairing is one less
than the largest possible: four entries of absolute value one with no two of them balanced. -/
theorem exists_four_of_dotProduct_add_one_eq_card (h : IsChangemaker σ) {i j : Fin (n + 1)}
    (hi0 : i ≠ 0) (hi : ¬ IsTightAt σ i) (hj : ¬ IsTightAt σ j) (hij : i < j)
    (hcard : (maxSet σ i).card = (maxSet σ j).card) (hne : i ∉ maxSet σ j)
    (h2 : 2 ≤ (maxSet σ j).card)
    (hint : (maxSet σ i ∩ maxSet σ j).card + 1 = (maxSet σ j).card) :
    ∃ k l, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l ∧
      standardVector σ j - standardVector σ i =
        (fun m => (if m = k then 1 else 0) + (if m = i then 1 else 0) -
          (if m = j then 1 else 0) - (if m = l then 1 else 0)) ∧
      σ j ≠ σ k ∧ σ j ≠ σ i := by
  obtain ⟨k, hk⟩ : ∃ k, maxSet σ j \ maxSet σ i = {k} := by
    refine card_eq_one.1 ?_
    have := card_sdiff_add_card_inter (maxSet σ j) (maxSet σ i)
    rw [inter_comm] at this
    omega
  obtain ⟨l, hl⟩ : ∃ l, maxSet σ i \ maxSet σ j = {l} := by
    refine card_eq_one.1 ?_
    have := card_sdiff_add_card_inter (maxSet σ i) (maxSet σ j)
    omega
  have hk' : k ∈ maxSet σ j ∧ k ∉ maxSet σ i := mem_sdiff.1 (hk ▸ mem_singleton_self k)
  have hl' : l ∈ maxSet σ i ∧ l ∉ maxSet σ j := mem_sdiff.1 (hl ▸ mem_singleton_self l)
  have hlt1 := lt_of_mem_maxSet hk'.1
  have hlt2 := lt_of_mem_maxSet hl'.1
  have hki : k ≠ i := fun e => hne (e ▸ hk'.1)
  refine ⟨k, l, hki, hlt1.ne, hlt2.ne, (hlt2.trans hij).ne, fun e => hl'.2 (e ▸ hk'.1), ?_, ?_, ?_⟩
  · funext m
    simp only [Pi.sub_apply]
    by_cases hmj : m = j
    · subst hmj
      simp [standardVector_of_gt hij, hlt1.ne', hij.ne', (hlt2.trans hij).ne']
    by_cases hmi : m = i
    · subst hmi
      simp [standardVector_of_not_isTightAt hj, hne, hki.symm, hlt2.ne', hij.ne]
    rw [standardVector_of_not_isTightAt hj, standardVector_of_not_isTightAt hi, if_neg hmj,
      if_neg hmi, if_neg hmj, if_neg hmi]
    have hmk : m = k ↔ m ∈ maxSet σ j ∧ m ∉ maxSet σ i := by rw [← mem_sdiff, hk, mem_singleton]
    have hml : m = l ↔ m ∈ maxSet σ i ∧ m ∉ maxSet σ j := by rw [← mem_sdiff, hl, mem_singleton]
    by_cases h1 : m ∈ maxSet σ j <;> by_cases h3 : m ∈ maxSet σ i <;> simp [h1, h3, hmk, hml]
  · intro e
    have hs := h.sum_maxSet ((Fin.zero_le i).trans_lt hij).ne' hj
    rw [← add_sum_erase _ _ hk'.1] at hs
    have h3 := (sum_eq_zero_iff_of_nonneg fun x _ => (h.pos x).le).1
      (show ∑ x ∈ (maxSet σ j).erase k, σ x = 0 by omega)
    have h4 : (maxSet σ j).erase k = ∅ :=
      eq_empty_of_forall_notMem fun x hx => (h.pos x).ne' (h3 x hx)
    have := card_erase_add_one hk'.1
    rw [h4, card_empty] at this
    omega
  · intro e
    have := card_le_one_of_eq h hij hj hne e.symm
    omega

/-- Two standard vectors at indices that are not tight, of equal norm at least three, do not
have the same largest subset. -/
theorem maxSet_ne (h : IsChangemaker σ) {i j : Fin (n + 1)} (hi0 : i ≠ 0)
    (hi : ¬ IsTightAt σ i) (hj : ¬ IsTightAt σ j) (hij : i < j) (hne : i ∉ maxSet σ j)
    (h2 : 2 ≤ (maxSet σ j).card) : maxSet σ i ≠ maxSet σ j := by
  intro e
  have hsi := h.sum_maxSet hi0 hi
  rw [e, h.sum_maxSet ((Fin.zero_le i).trans_lt hij).ne' hj] at hsi
  have := card_le_one_of_eq h hij hj hne hsi.symm
  omega

/-- A standard vector of norm two is `e_{j-1} - e_j`: pairing with it takes the difference of the
two entries. -/
theorem dotProduct_of_norm_eq_two (h : IsChangemaker σ) {i j : Fin (n + 1)}
    (hij : (i : ℕ) + 1 = j) (h2 : standardVector σ j ⬝ᵥ standardVector σ j = 2)
    (z : Fin (n + 1) → ℤ) : standardVector σ j ⬝ᵥ z = z i - z j := by
  have hlt : i < j := by rw [Fin.lt_def]; omega
  have hj : j ≠ 0 := (Fin.zero_le i).trans_lt hlt |>.ne'
  have ht : ¬ IsTightAt σ j := fun ht => by
    rw [dotProduct_self_of_isTightAt hj ht] at h2; omega
  rw [dotProduct_self_of_not_isTightAt ht] at h2
  obtain ⟨a, ha⟩ := card_eq_one.1 (show (maxSet σ j).card = 1 by omega)
  have hi := h.mem_maxSet_of_succ hij ht
  rw [ha, mem_singleton] at hi
  rw [dotProduct_standardVector_of_not_isTightAt ht, ha, sum_singleton, hi]
  ring

end IsChangemaker

end Greene
