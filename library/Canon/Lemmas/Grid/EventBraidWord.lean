/-
The braid word of a grid diagram is the braid word of the list of its columns.
-/
import Canon.Lemmas.Grid.JumpWordOrder
import Canon.Lemmas.Grid.EventState
import Canon.Lemmas.Grid.BraidWord

/-!
# The braid word of a grid diagram and of the list of its columns

The braid of a grid diagram is read off the diagram itself in `Grid.Diagram.braidWord`, and off
the list of its columns, each recorded by the heights of its `X` and of its `O`, in
`Grid.Events.word`.  The two readings agree: the rows met by a vertical line on the left of a
column are the rows that carry a strand after the events of the columns before it, and the jump
made in a column crosses the same strands in both descriptions.

## Main results

* `Grid.Diagram.IsDiagOf.braidStrands_eq`, `Grid.Diagram.IsDiagOf.braidLetters_eq`: the number
  of strands and the crossings of a grid diagram are those of any list of its columns.
-/

namespace Grid

namespace Events

variable {H H' : Type*} [LinearOrder H] [LinearOrder H']

/-- The number of the rows below a given row does not change when the heights of the rows are
changed by a strictly increasing map. -/
theorem card_filter_lt_image {β : H → H'} (hβ : StrictMono β) (A : Finset H) (x : H) :
    ((A.image β).filter (· < β x)).card = (A.filter (· < x)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ hβ.injective]
  congr 1
  exact Finset.filter_congr fun r _ => hβ.lt_iff_lt

/-- The jump of an event does not change when the heights of the rows are changed by a strictly
increasing map. -/
theorem sym_image {β : H → H'} (hβ : StrictMono β) (A : Finset H) (x o : H) :
    sym (A.image β) (β x, β o) = sym A (x, o) := by
  simp only [sym, ← Finset.image_erase hβ.injective, card_filter_lt_image hβ, hβ.lt_iff_lt]

/-- The descending list of the `k` numbers from `q + k - 1` down to `q`. -/
theorem reverse_range' (q k : ℕ) :
    (List.range' q k).reverse = (List.range k).map fun a => q + k - 1 - a := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.length_reverse, List.length_range'] at h₁
  simp only [List.getElem_reverse, List.getElem_range', List.getElem_map, List.getElem_range,
    List.length_range']
  omega

/-- The crossings of a jump upwards over `k` strands. -/
theorem letters_add (p k : ℕ) :
    letters p (p + k) = (List.range k).map fun a => (p + a, false) := by
  rw [letters, if_pos (Nat.le_add_right p k), Nat.add_sub_cancel_left, List.range'_eq_map_range,
    List.map_map]
  rfl

/-- The crossings of a jump downwards over `k` strands. -/
theorem letters_add_left (q k : ℕ) :
    letters (q + k) q = (List.range k).map fun a => (q + k - 1 - a, true) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [letters]
  · rw [letters, if_neg (by omega), Nat.add_sub_cancel_left, reverse_range', List.map_map]
    rfl

end Events

namespace Diagram

open Events

variable {n : ℕ}

/-- The rows met on the left of the column `c` are the rows that carry a strand there. -/
theorem rowsBefore_eq (D : Diagram n) (c : ℕ) :
    D.rowsBefore c = Finset.univ.filter fun r => D.RowAlive r c := by
  refine Finset.filter_congr fun r _ => ?_
  unfold RowAlive
  rw [or_comm (a := (D.O.symm r : ℕ) < c) (b := c ≤ (D.X.symm r : ℕ))]

/-- The number of strands of a grid diagram is the number of strands of any list of its
columns. -/
theorem IsDiagOf.braidStrands_eq {D : Diagram n} {E : List (ℝ × ℝ)} (h : D.IsDiagOf E) :
    D.braidStrands = Events.strands E := by
  obtain ⟨β, hβ, rfl⟩ := h
  rw [braidStrands, strands, rowsBefore_eq]
  exact ((congrArg Finset.card (D.init_eventsAt hβ.injective)).trans
    (Finset.card_image_of_injective _ hβ.injective)).symm

/-- The jumps of the list of the columns of a grid diagram, in terms of the rows met on the left
of each column. -/
theorem jw_eventsAt (D : Diagram n) {β : Fin n → ℝ} (hβ : StrictMono β) :
    jw (init (D.eventsAt β)) (D.eventsAt β) =
      List.ofFn fun j : Fin n => sym (D.rowsBefore j) (D.X j, D.O j) := by
  refine List.ext_getElem (by simp [length_jw, length_eventsAt]) fun k h₁ h₂ => ?_
  have hk : k < n := by simpa using h₂
  rw [getElem_jw _ _ k (by rw [length_eventsAt]; exact hk),
    D.after_take_eventsAt hβ.injective k hk.le, getElem_eventsAt _ _ _ hk, List.getElem_ofFn,
    sym_image hβ, rowsBefore_eq]

/-- The crossings made in a column of a grid diagram are those of its jump. -/
theorem letters_sym_rowsBefore (D : Diagram n) (j : Fin n) :
    letters (sym (D.rowsBefore j) (D.X j, D.O j)).1 (sym (D.rowsBefore j) (D.X j, D.O j)).2.1 =
      D.columnLetters j := by
  have hO : D.O j ∉ D.rowsBefore j := by
    rw [rowsBefore_eq]
    simpa using D.not_rowAlive_O j
  have hne : D.O j ≠ D.X j := D.O_ne_X j
  simp only [sym, columnLetters]
  split_ifs with hlt
  · have hq : ((D.rowsBefore j).erase (D.X j)).filter (· < D.O j) =
        ((D.rowsBefore j).filter (· < D.X j)) ∪
          ((D.rowsBefore j).filter fun r => D.X j < r ∧ r < D.O j) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨⟨hr, hA⟩, hro⟩
        rcases lt_or_gt_of_ne hr with h | h
        · exact Or.inl ⟨hA, h⟩
        · exact Or.inr ⟨hA, h, hro⟩
      · rintro (⟨hA, h⟩ | ⟨hA, h, hro⟩)
        · exact ⟨⟨h.ne, hA⟩, h.trans hlt⟩
        · exact ⟨⟨h.ne', hA⟩, hro⟩
    have hd : Disjoint ((D.rowsBefore j).filter (· < D.X j))
        ((D.rowsBefore j).filter fun r => D.X j < r ∧ r < D.O j) := by
      refine Finset.disjoint_left.2 fun r h₁ h₂ => ?_
      exact lt_asymm (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2.1
    rw [hq, Finset.card_union_of_disjoint hd, letters_add]
  · have hlt' : D.O j < D.X j := lt_of_le_of_ne (not_lt.1 hlt) hne
    have hq : ((D.rowsBefore j).erase (D.X j)).filter (· < D.O j) =
        (D.rowsBefore j).filter (· < D.O j) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hA⟩, hro⟩ => ⟨hA, hro⟩,
        fun ⟨hA, hro⟩ => ⟨⟨(hro.trans hlt').ne, hA⟩, hro⟩⟩
    have hp : (D.rowsBefore j).filter (· < D.X j) =
        ((D.rowsBefore j).filter (· < D.O j)) ∪
          ((D.rowsBefore j).filter fun r => D.O j < r ∧ r < D.X j) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hA, hrx⟩
        rcases lt_trichotomy r (D.O j) with h | h | h
        · exact Or.inl ⟨hA, h⟩
        · exact absurd (h ▸ hA) hO
        · exact Or.inr ⟨hA, h, hrx⟩
      · rintro (⟨hA, h⟩ | ⟨hA, -, hrx⟩)
        · exact ⟨hA, h.trans hlt'⟩
        · exact ⟨hA, hrx⟩
    have hd : Disjoint ((D.rowsBefore j).filter (· < D.O j))
        ((D.rowsBefore j).filter fun r => D.O j < r ∧ r < D.X j) := by
      refine Finset.disjoint_left.2 fun r h₁ h₂ => ?_
      exact lt_asymm (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2.1
    rw [hq, hp, Finset.card_union_of_disjoint hd, letters_add_left]

/-- The crossings of a grid diagram are those of any list of its columns. -/
theorem IsDiagOf.braidLetters_eq {D : Diagram n} {E : List (ℝ × ℝ)} (h : D.IsDiagOf E) :
    D.braidLetters = Events.word E := by
  obtain ⟨β, hβ, rfl⟩ := h
  change D.braidLetters = wordOf (jw (init (D.eventsAt β)) (D.eventsAt β))
  rw [D.jw_eventsAt hβ, wordOf, List.ofFn_eq_map, List.flatMap_map, braidLetters]
  exact List.flatMap_congr fun j _ => (D.letters_sym_rowsBefore j).symm

end Diagram

end Grid
