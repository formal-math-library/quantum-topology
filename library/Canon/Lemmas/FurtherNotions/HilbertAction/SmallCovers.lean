/-
The diagrams with one or two boxes.
-/
import Canon.Lemmas.Young.Covers

/-!
# Diagrams with at most two boxes

The empty diagram is covered by that of one box, which is covered by the row and the column of two
boxes.
-/

namespace FurtherNotions.HilbertAction

/-- The diagrams that cover the empty diagram. -/
theorem bot_covBy_iff {μ : YoungDiagram} : ⊥ ⋖ μ ↔ μ.cells = {(0, 0)} := by
  refine YoungDiagram.covBy_iff.trans ⟨fun h => ?_, fun h => ⟨bot_le, ?_⟩⟩
  · obtain ⟨⟨i, j⟩, hb⟩ := Finset.card_eq_one.1 (h.2.trans (by simp))
    have h0 : (0, 0) ∈ μ.cells :=
      μ.up_left_mem i.zero_le j.zero_le (hb ▸ Finset.mem_singleton_self (i, j) : (i, j) ∈ μ.cells)
    have h1 : (0, 0) = (i, j) := Finset.mem_singleton.1 (hb ▸ h0)
    rwa [← h1] at hb
  · rw [YoungDiagram.card, h, YoungDiagram.card_bot, Finset.card_singleton]

/-- A diagram with two boxes is a row or a column. -/
theorem cells_eq_of_card_eq_two {μ : YoungDiagram} (h : μ.cells.card = 2) :
    μ.cells = {(0, 0), (0, 1)} ∨ μ.cells = {(0, 0), (1, 0)} := by
  obtain ⟨⟨i, j⟩, hb, h0⟩ := Finset.exists_mem_ne (h ▸ one_lt_two) (0, 0)
  have h1 : {(0, 0), (i, j)} = μ.cells := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset (μ.up_left_mem i.zero_le j.zero_le hb) (Finset.singleton_subset_iff.2 hb))
    (by rw [h, Finset.card_pair h0.symm])
  rcases i.eq_zero_or_pos with rfl | hi
  · have h2 : (0, 1) ∈ μ.cells :=
      μ.up_left_mem le_rfl (Nat.pos_of_ne_zero fun h => h0 (by rw [h])) hb
    obtain rfl : 1 = j := by simpa [← h1] using h2
    exact Or.inl h1.symm
  · have h2 : (1, 0) ∈ μ.cells := μ.up_left_mem hi j.zero_le hb
    obtain ⟨rfl, rfl⟩ : 1 = i ∧ 0 = j := by simpa [← h1] using h2
    exact Or.inr h1.symm

/-- The diagrams that cover the diagram of one box. -/
theorem box_covBy_iff {ν μ : YoungDiagram} (hν : ν.cells = {(0, 0)}) :
    ν ⋖ μ ↔ μ.cells = {(0, 0), (0, 1)} ∨ μ.cells = {(0, 0), (1, 0)} := by
  rw [YoungDiagram.covBy_iff, ← YoungDiagram.cells_subset_iff, YoungDiagram.card, YoungDiagram.card,
    hν, Finset.card_singleton]
  refine ⟨fun h => cells_eq_of_card_eq_two h.2, ?_⟩
  rintro (h | h) <;> rw [h] <;> exact ⟨by simp, rfl⟩

end FurtherNotions.HilbertAction
