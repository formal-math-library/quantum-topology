/-
Webs that are ladders, and invertible ladders between rearranged labels.
-/
import Canon.Lemmas.FoamCategories.Sl2.Webs.PaddedLadders
import Canon.Lemmas.FoamCategories.Sl2.Webs.Strips

/-!
# Which webs are ladders

A web in which the heights rise by at most `2` from column to column, and change at one brick from
row to row, is a ladder.

* `FoamCat.Sl2.exists_ladderWeb`: **the ladder.**
* `FoamCat.Sl2.exists_inversePair`: rearranged labels are joined by an invertible ladder.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m L : ℕ} {W : ℤ × ℤ → ℤ} {ℓ ℓ' s t : Labels m} {Q : List (Rung m)}

/-! ### Ladders -/

/-- The heights at the uprights determine the labels. -/
theorem labels_ext (h : ∀ i ≤ m, labelSum ℓ i = labelSum ℓ' i) : ℓ = ℓ' := by
  funext i
  have := labelSum_succ ℓ i
  have := labelSum_succ ℓ' i
  have := h (i + 1) i.2
  have := h i i.2.le
  exact Fin.ext (by omega)

/-- Labels with the same sum whose heights differ at one place are joined by at most one rung. -/
theorem exists_row {i₀ : ℕ} (h : ∀ i ≤ m, i ≠ i₀ → labelSum ℓ' i = labelSum ℓ i)
    (hm : labelSum ℓ' m = labelSum ℓ m) :
    ∃ r : Option (Rung m), wordAct Rung.act [r].reduceOption (some ℓ) = some ℓ' := by
  by_cases h₀ : i₀ ≤ m → labelSum ℓ' i₀ = labelSum ℓ i₀
  · refine ⟨none, congrArg some (labels_ext fun i hi => ?_)⟩
    by_cases h' : i = i₀
    · exact (h' ▸ h₀ (h' ▸ hi)).symm
    · exact (h i hi h').symm
  obtain ⟨hi, hne⟩ := not_forall.1 h₀
  have h0 : i₀ ≠ 0 := by
    rintro rfl
    simp [labelSum] at hne
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have him : i + 1 < m := lt_of_le_of_ne hi fun e => hne (by rw [Nat.succ_eq_add_one, e, hm])
  -- the labels of the two uprights
  have a₁ := labelSum_succ ℓ ⟨i, by omega⟩
  have a₂ := labelSum_succ ℓ' ⟨i, by omega⟩
  have b₁ := labelSum_succ ℓ ⟨i + 1, him⟩
  have b₂ := labelSum_succ ℓ' ⟨i + 1, him⟩
  have c₁ := h i (by omega) (by omega)
  have c₂ := h (i + 2) (by omega) (by omega)
  have d₁ := (ℓ ⟨i, by omega⟩).isLt
  have d₂ := (ℓ' ⟨i, by omega⟩).isLt
  have d₃ := (ℓ ⟨i + 1, him⟩).isLt
  have d₄ := (ℓ' ⟨i + 1, him⟩).isLt
  simp only [Nat.succ_eq_add_one, add_assoc, Nat.reduceAdd] at *
  -- the rung
  obtain ⟨ε, k, hk, hε⟩ : ∃ (ε : ℤˣ) (k : ℕ), (k = 1 ∨ k = 2) ∧
      labelSum ℓ' (i + 1) = labelSum ℓ (i + 1) + ε * k := by
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨-1, (labelSum ℓ (i + 1) - labelSum ℓ' (i + 1)).toNat, by omega, by simp; omega⟩
    · exact ⟨1, (labelSum ℓ' (i + 1) - labelSum ℓ (i + 1)).toNat, by omega, by simp; omega⟩
  obtain ⟨r, hr, hr'⟩ : ∃ r : Rung m, r.step = (ε, ⟨i, by omega⟩) ∧ r.label = k := by
    rcases hk with rfl | rfl
    · exact ⟨.single _, rfl, rfl⟩
    · exact ⟨.double _, rfl, rfl⟩
  have hact : ∃ ν, r.act (some ℓ) = some ν := by
    refine ⟨_, dif_pos ?_⟩
    rw [hr, hr']
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp [Step.source, Step.target, Step.left, Step.right] at hε ⊢ <;> omega
  obtain ⟨ν, hν⟩ := hact
  refine ⟨some r, hν.trans (congrArg some (labels_ext fun j hj => ?_))⟩
  rw [labelSum_act hν, hr, hr']
  split_ifs with e
  · rw [e, hε]
  · rw [h j hj e, add_zero]

/-- **A web whose heights rise by at most `2` from column to column** and change at one brick from
row to row is a ladder. -/
theorem exists_ladderWeb
    (h : ∀ i j : ℤ, 0 ≤ i → i < m → W (i, j) ≤ W (i + 1, j) ∧ W (i + 1, j) ≤ W (i, j) + 2)
    (hl : ∀ j : ℤ, W (0, j) = W (0, 0)) (hr : ∀ j : ℤ, W (m, j) = W (m, 0))
    (hc : ∀ j : ℤ, ∃ i₀ : ℤ, ∀ i : ℤ, 0 ≤ i → i ≤ m → i ≠ i₀ → W (i, j + 1) = W (i, j))
    (ha : ∀ i j : ℤ, 0 ≤ i → i ≤ m → j ≤ 0 → W (i, j) = W (i, 0))
    (hb : ∀ i j : ℤ, 0 ≤ i → i ≤ m → L ≤ j → W (i, j) = W (i, L)) :
    ∃ (ℓ ℓ' : Labels m) (w : Rows m), w.length = L ∧
      wordAct Rung.act w.reduceOption (some ℓ) = some ℓ' ∧
        ∀ i j : ℤ, 0 ≤ i → i ≤ m → W (i, j) = W (0, 0) + ladderWeb ℓ w (i, j) := by
  -- the labels of a row
  obtain ⟨lab, hlab⟩ : ∃ lab : ℤ → Labels m, ∀ (j : ℤ) (i : ℕ), i ≤ m →
      W (i, j) = W (0, 0) + labelSum (lab j) i := by
    refine ⟨fun j s => ⟨(W (s.1 + 1, j) - W (s.1, j)).toNat, ?_⟩, fun j i hi => ?_⟩
    · have := h s.1 j (by omega) (by omega)
      omega
    · induction i with
      | zero => simp [labelSum, hl j]
      | succ i ih =>
        rw [labelSum_succ _ ⟨i, hi⟩, ← add_assoc, ← ih (by omega)]
        have := h i j (by omega) (by omega)
        push_cast
        omega
  -- the rows
  obtain ⟨w, hw, hk⟩ : ∃ w : Rows m, w.length = L ∧ ∀ k ≤ L,
      wordAct Rung.act (w.drop k).reduceOption (some (lab L)) = some (lab k) := by
    clear hb
    induction L with
    | zero => exact ⟨[], rfl, fun k hk => by simp [Nat.le_zero.1 hk]⟩
    | succ n ih =>
      obtain ⟨w, hw, hk⟩ := ih
      obtain ⟨i₀, hi₀⟩ := hc n
      obtain ⟨r, hr'⟩ := exists_row (ℓ := lab (n + 1)) (ℓ' := lab n) (i₀ := i₀.toNat)
        (fun i hi hne => by
          have := hlab n i hi
          have := hlab (n + 1) i hi
          have := hi₀ i (by omega) (by omega) (by omega)
          omega) (by
          have := hlab n m le_rfl
          have := hlab (n + 1) m le_rfl
          have := hr n
          have := hr (n + 1)
          omega)
      refine ⟨w ++ [r], by simp [hw], fun k hk' => ?_⟩
      obtain rfl | hk'' := hk'.eq_or_lt
      · rw [List.drop_of_length_le (by simp [hw])]
        rfl
      · rw [List.drop_append_of_le_length (by omega), List.reduceOption_append, wordAct_append]
        push_cast
        rw [hr', hk k (by omega)]
  refine ⟨lab L, lab 0, w, hw, hk 0 (Nat.zero_le L), fun i j hi hi' => ?_⟩
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  have hj : W (i, j) = W (i, (min j.toNat L : ℕ)) := by
    rcases le_total j 0 with h₀ | h₀
    · rw [ha i j hi hi' h₀, Int.toNat_of_nonpos h₀, Nat.zero_min, Nat.cast_zero]
    rcases le_total j L with h₁ | h₁
    · rw [min_eq_left (by omega), Int.toNat_of_nonneg h₀]
    · rw [hb i j hi hi' h₁, min_eq_right (by omega)]
  have hl : levelLabels (lab L) w j = lab (min j.toNat L : ℕ) := by
    rcases le_total j.toNat L with h₁ | h₁
    · rw [levelLabels, hk _ h₁, min_eq_left h₁, Option.getD_some]
    · rw [levelLabels, List.drop_of_length_le (hw.trans_le h₁), min_eq_right h₁]
      rfl
  rw [hj, hlab _ i (by omega), ladderWeb, hl, Int.toNat_natCast]

/-! ### Rearranged labels -/

/-- The number of labels that are not `0` and the sum of the labels, from the numbers of labels `1`
and `2`. -/
theorem card_le_labels (ℓ : Labels m) :
    (Finset.univ.filter fun i => 1 ≤ ℓ i).card =
        ones ℓ + (Finset.univ.filter fun i => 2 ≤ ℓ i).card ∧
      ∑ i, (ℓ i : ℕ) = ones ℓ + 2 * (Finset.univ.filter fun i => 2 ≤ ℓ i).card := by
  simp only [ones, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  have key : ∀ a : Fin 3,
      (if 1 ≤ a then 1 else 0) = (if a = 1 then 1 else 0) + (if 2 ≤ a then 1 else 0) ∧
        (a : ℕ) = (if a = 1 then 1 else 0) + 2 * if 2 ≤ a then 1 else 0 := by decide
  exact ⟨Finset.sum_congr rfl fun i _ => (key _).1, Finset.sum_congr rfl fun i _ => (key _).2⟩

/-- Sorting keeps the sum of the labels. -/
theorem Sorting.sum_eq (h : Sorting ℓ s Q) : ∑ i, (s i : ℕ) = ∑ i, (ℓ i : ℕ) := by
  induction h with
  | nil _ => rfl
  | @step ℓ s Q i _ _ ih =>
    exact ih.trans (Equiv.sum_comp (Equiv.swap (upStep i).source (upStep i).target)
      fun j => (ℓ j : ℕ))

/-- Sorted labels are determined by the numbers of labels `1` and `2`. -/
theorem IsSorted.eq (hs : IsSorted s) (ht : IsSorted t) (h : ones s = ones t)
    (h' : ∑ i, (s i : ℕ) = ∑ i, (t i : ℕ)) : s = t := by
  obtain ⟨s₁, s₂⟩ := card_le_labels s
  obtain ⟨t₁, t₂⟩ := card_le_labels t
  have key : ∀ c : Fin 3, (Finset.univ.filter (c ≤ s ·)).card =
      (Finset.univ.filter (c ≤ t ·)).card := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    exact ⟨by simp, by simp only [Fin.succ_zero_eq_one]; omega,
      by simp only [Fin.succ_one_eq_two]; omega⟩
  exact funext fun i => eq_of_forall_le_iff fun c => by rw [hs.le_iff, ht.le_iff, key]

/-- **Rearranged labels** are joined by an invertible ladder. -/
theorem exists_inversePair [FoamRelations m] (h : ones ℓ = ones ℓ')
    (hs : ∑ s, (ℓ s : ℕ) = ∑ s, (ℓ' s : ℕ)) :
    ∃ Q Q' : List (Rung m), InversePair (some ℓ) (some ℓ') Q Q' := by
  obtain ⟨s, P, hP⟩ := exists_sorting ℓ
  obtain ⟨t, Q, hQ⟩ := exists_sorting ℓ'
  obtain rfl := hP.isSorted.eq hQ.isSorted (by rw [hP.ones_eq, hQ.ones_eq, h])
    (by rw [hP.sum_eq, hQ.sum_eq, hs])
  exact ⟨_, _, hP.inversePair.comp hQ.inversePair.symm⟩

end FoamCat.Sl2
