import Canon.Lemmas.BMW.ContentSequence
import Canon.Published2.YoungDiagram.Addable

/-!
# Addable and removable contents

The proofs on the Birman–Wenzl–Murakami algebra record the shape of a Young diagram by the number of
boxes on each diagonal, and they say that a content can be added to it or removed from it.  This
holds exactly when the official diagram has an addable or a removable box of that content.

## Main results

* `Published2.Links.YoungDiagram.isAddable_iff`
* `Published2.Links.YoungDiagram.isRemovable_iff`
-/

namespace Published2.Links.YoungDiagram

/-- The number of boxes of content `z` of a Young diagram, the content of the box in row `i` and
column `j` being `j - i`. -/
def diagonalCard (μ : YoungDiagram) (z : ℤ) : ℤ :=
  (μ.cells.filter fun c => (c.2 : ℤ) - c.1 = z).card

/-- A box belongs to a Young diagram exactly when its diagonal has more boxes than there are boxes
before it on that diagonal. -/
theorem mem_iff_lt_diagonalCard (μ : YoungDiagram) {i j : ℕ} {z : ℤ} (hz : (j : ℤ) - i = z) :
    (i, j) ∈ μ ↔ ((min i j : ℕ) : ℤ) < diagonalCard μ z := by
  subst hz
  rw [diagonalCard, Nat.cast_lt]
  constructor
  · intro h
    rw [← Nat.succ_le_iff, ← Finset.card_range (min i j).succ]
    refine Finset.card_le_card_of_injOn (fun l => (i - (min i j - l), j - (min i j - l)))
      (fun l hl => ?_) fun l hl m hm hlm => ?_
    · have : l ≤ min i j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      refine Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨(μ.mem_cells _).2 (μ.up_left_mem (Nat.sub_le _ _) (Nat.sub_le _ _) h), ?_⟩)
      simp only
      omega
    · have hl : l ≤ min i j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      have hm : m ≤ min i j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      have := congrArg Prod.fst hlm
      simp only at this
      omega
  · contrapose!
    intro h
    rw [← Finset.card_range (min i j)]
    refine Finset.card_le_card_of_injOn (fun c => min c.1 c.2) (fun c hc => ?_)
      fun c hc d hd hcd => ?_
    · obtain ⟨hc, hz⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hc)
      refine Finset.mem_coe.2 (Finset.mem_range.2 (lt_of_not_ge fun hle => h ?_))
      have hle : min i j ≤ min c.1 c.2 := hle
      have hi : i ≤ c.1 := by omega
      have hj : j ≤ c.2 := by omega
      exact μ.up_left_mem hi hj ((μ.mem_cells c).1 hc)
    · have hc := (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
      have hd := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
      simp only at hcd
      exact Prod.ext (by omega) (by omega)

/-- A box can be added to a Young diagram exactly when it is missing and its neighbours above and to
the left are not. -/
theorem isAddable_iff_mem (μ : YoungDiagram) (i j : ℕ) :
    Published2.YoungDiagram.IsAddable μ (i, j) ↔
      (i, j) ∉ μ ∧ (0 < i → (i - 1, j) ∈ μ) ∧ (0 < j → (i, j - 1) ∈ μ) := by
  refine and_congr_right fun h => ⟨fun h' => ⟨fun hi => ?_, fun hj => ?_⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  · have hle : ((i - 1, j) : ℕ × ℕ) ≤ (i, j) := ⟨Nat.sub_le _ _, le_rfl⟩
    refine (h' hle (Set.mem_insert _ _)).resolve_left fun h => ?_
    have := congrArg Prod.fst h
    simp only at this
    omega
  · have hle : ((i, j - 1) : ℕ × ℕ) ≤ (i, j) := ⟨le_rfl, Nat.sub_le _ _⟩
    refine (h' hle (Set.mem_insert _ _)).resolve_left fun h => ?_
    have := congrArg Prod.snd h
    simp only at this
    omega
  · rintro c ⟨k, l⟩ hle (rfl | hc)
    · obtain ⟨hk, hl⟩ : k ≤ i ∧ l ≤ j := hle
      by_cases hki : k = i
      · by_cases hlj : l = j
        · exact Or.inl (by rw [hki, hlj])
        · exact Or.inr (μ.up_left_mem hk (by omega) (h₂ (by omega)))
      · exact Or.inr (μ.up_left_mem (by omega) hl (h₁ (by omega)))
    · exact Or.inr (μ.isLowerSet hle hc)

/-- A box can be removed from a Young diagram exactly when it belongs to it and its neighbours below
and to the right do not. -/
theorem isRemovable_iff_mem (μ : YoungDiagram) (i j : ℕ) :
    Published2.YoungDiagram.IsRemovable μ (i, j) ↔
      (i, j) ∈ μ ∧ (i + 1, j) ∉ μ ∧ (i, j + 1) ∉ μ := by
  refine and_congr_right fun h => ⟨fun h' => ⟨fun hi => ?_, fun hj => ?_⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  · have hle : ((i, j) : ℕ × ℕ) ≤ (i + 1, j) := ⟨Nat.le_succ _, le_rfl⟩
    exact absurd (h' hle (by simpa using hi)) (by simp)
  · have hle : ((i, j) : ℕ × ℕ) ≤ (i, j + 1) := ⟨le_rfl, Nat.le_succ _⟩
    exact absurd (h' hle (by simpa using hj)) (by simp)
  · rintro ⟨k, l⟩ c hle hc
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hc ⊢
    refine ⟨μ.isLowerSet hle hc.1, ?_⟩
    rintro rfl
    obtain ⟨hk, hl⟩ : i ≤ k ∧ j ≤ l := hle
    by_cases hki : k = i
    · exact h₂ (μ.up_left_mem hk (Nat.lt_of_le_of_ne hl fun h => hc.2 (by rw [hki, h])) hc.1)
    · exact h₁ (μ.up_left_mem (by omega) hl hc.1)

/-- The number of boxes on a diagonal is not negative. -/
theorem diagonalCard_nonneg (μ : YoungDiagram) (z : ℤ) : 0 ≤ diagonalCard μ z :=
  Int.natCast_nonneg _

/-- On and above the main diagonal the next diagonal has as many boxes or one less. -/
theorem diagonalCard_add_one (μ : YoungDiagram) {z : ℤ} (hz : 0 ≤ z) :
    diagonalCard μ (z + 1) ≤ diagonalCard μ z ∧ diagonalCard μ z ≤ diagonalCard μ (z + 1) + 1 := by
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  have h (k : ℕ) : (k, k + p) ∈ μ ↔ (k : ℤ) < diagonalCard μ p := by
    rw [mem_iff_lt_diagonalCard μ (z := p) (by omega), min_eq_left (by omega)]
  have h' (k : ℕ) : (k, k + p + 1) ∈ μ ↔ (k : ℤ) < diagonalCard μ (p + 1) := by
    rw [mem_iff_lt_diagonalCard μ (z := p + 1) (by omega), min_eq_left (by omega)]
  have h₁ := diagonalCard_nonneg μ p
  have h₂ := diagonalCard_nonneg μ (p + 1)
  constructor
  · by_contra hlt
    have := (h (diagonalCard μ p).toNat).1
      (μ.up_left_mem le_rfl (Nat.le_succ _) ((h' _).2 (by omega)))
    omega
  · by_contra hlt
    have := (h' (diagonalCard μ (p + 1)).toNat).1 (μ.up_left_mem (Nat.le_succ _) (by omega)
      ((h (_ + 1)).2 (by omega)))
    omega

/-- On and below the main diagonal the previous diagonal has as many boxes or one less. -/
theorem diagonalCard_sub_one (μ : YoungDiagram) {z : ℤ} (hz : z ≤ 0) :
    diagonalCard μ (z - 1) ≤ diagonalCard μ z ∧ diagonalCard μ z ≤ diagonalCard μ (z - 1) + 1 := by
  have htr (w : ℤ) : diagonalCard μ w = diagonalCard μ.transpose (-w) := by
    refine congrArg Nat.cast (Finset.card_equiv (Equiv.prodComm ℕ ℕ) fun c => ?_)
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, Equiv.prodComm_apply,
      YoungDiagram.mem_transpose, Prod.swap_swap, Prod.fst_swap, Prod.snd_swap]
    exact and_congr_right fun _ => by omega
  have := diagonalCard_add_one μ.transpose (z := -z) (by omega)
  rwa [htr, htr, neg_sub, sub_eq_neg_add]

/-- **Addable contents agree.**  A content can be added to the shape of a Young diagram in the sense
of the proofs exactly when some box of this content can be added to the diagram. -/
theorem isAddable_iff (μ : YoungDiagram) (z : ℤ) :
    BMW.IsAddable (diagonalCard μ) z ↔
      ∃ c : ℕ × ℕ, (c.2 : ℤ) - c.1 = z ∧ Published2.YoungDiagram.IsAddable μ c := by
  have h₀ := diagonalCard_nonneg μ z
  have key {i j : ℕ} (hz : (j : ℤ) - i = z) : Published2.YoungDiagram.IsAddable μ (i, j) ↔
      ¬((min i j : ℕ) : ℤ) < diagonalCard μ z ∧
      (0 < i → ((min (i - 1) j : ℕ) : ℤ) < diagonalCard μ (z + 1)) ∧
      (0 < j → ((min i (j - 1) : ℕ) : ℤ) < diagonalCard μ (z - 1)) := by
    rw [isAddable_iff_mem, mem_iff_lt_diagonalCard μ hz]
    exact and_congr_right fun _ => and_congr
      (imp_congr_right fun hi => mem_iff_lt_diagonalCard μ (by omega))
      (imp_congr_right fun hj => mem_iff_lt_diagonalCard μ (by omega))
  have h₁ (h : 0 < z) := diagonalCard_add_one μ (z := z - 1) (by omega)
  have h₂ (h : z < 0) := diagonalCard_sub_one μ (z := z + 1) (by omega)
  have h₃ (h : 0 ≤ z) := diagonalCard_add_one μ h
  have h₄ (h : z ≤ 0) := diagonalCard_sub_one μ h
  rw [sub_add_cancel] at h₁
  rw [add_sub_cancel_right] at h₂
  constructor
  · rintro ⟨h₅, h₆⟩
    refine ⟨((diagonalCard μ z - min z 0).toNat, (diagonalCard μ z + max z 0).toNat), ?_, ?_⟩
    · simp only
      omega
    · rw [key (by omega)]
      split_ifs at h₅ h₆ <;> omega
  · rintro ⟨⟨i, j⟩, hz, h⟩
    have hz : (j : ℤ) - i = z := hz
    have h₅ := diagonalCard_nonneg μ (z + 1)
    have h₆ := diagonalCard_nonneg μ (z - 1)
    rw [key hz] at h
    unfold BMW.IsAddable
    split_ifs <;> omega

/-- **Removable contents agree.**  A content can be removed from the shape of a Young diagram in the
sense of the proofs exactly when some box of this content can be removed from the diagram. -/
theorem isRemovable_iff (μ : YoungDiagram) (z : ℤ) :
    BMW.IsRemovable (diagonalCard μ) z ↔
      ∃ c : ℕ × ℕ, (c.2 : ℤ) - c.1 = z ∧ Published2.YoungDiagram.IsRemovable μ c := by
  have key {i j : ℕ} (hz : (j : ℤ) - i = z) : Published2.YoungDiagram.IsRemovable μ (i, j) ↔
      ((min i j : ℕ) : ℤ) < diagonalCard μ z ∧
      ¬((min (i + 1) j : ℕ) : ℤ) < diagonalCard μ (z - 1) ∧
      ¬((min i (j + 1) : ℕ) : ℤ) < diagonalCard μ (z + 1) := by
    rw [isRemovable_iff_mem, mem_iff_lt_diagonalCard μ hz,
      mem_iff_lt_diagonalCard μ (z := z - 1) (by omega),
      mem_iff_lt_diagonalCard μ (z := z + 1) (by omega)]
  have h₁ (h : 0 < z) := diagonalCard_add_one μ (z := z - 1) (by omega)
  have h₂ (h : z < 0) := diagonalCard_sub_one μ (z := z + 1) (by omega)
  have h₃ (h : 0 ≤ z) := diagonalCard_add_one μ h
  have h₄ (h : z ≤ 0) := diagonalCard_sub_one μ h
  rw [sub_add_cancel] at h₁
  rw [add_sub_cancel_right] at h₂
  constructor
  · rintro ⟨h₀, h₅, h₆⟩
    refine ⟨((diagonalCard μ z - 1 - min z 0).toNat, (diagonalCard μ z - 1 + max z 0).toNat),
      ?_, ?_⟩
    · simp only
      omega
    · rw [key (by omega)]
      split_ifs at h₅ h₆ <;> omega
  · rintro ⟨⟨i, j⟩, hz, h⟩
    have hz : (j : ℤ) - i = z := hz
    rw [key hz] at h
    unfold BMW.IsRemovable
    split_ifs <;> omega

end Published2.Links.YoungDiagram
