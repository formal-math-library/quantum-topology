/-
The rows and columns of a Young diagram with one box more.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.RowSums
import Canon.Lemmas.Young.Covers

/-!
# Rows and columns of covers

A diagram that covers `ν` in Young's lattice has one row that is longer by a box, and the box lies
in the column after the end of this row.

## Main results

* `FurtherNotions.HilbertAction.exists_row_of_covBy`: the row and the column of the new box.
* `FurtherNotions.HilbertAction.exists_covBy_of_row`: the rows that can be made longer.
-/

namespace FurtherNotions.HilbertAction

open YoungDiagram

/-- The new box of a cover lies at the end of a row and of a column of the smaller diagram. -/
theorem exists_row_of_covBy {ν μ : YoungDiagram} (h : ν ⋖ μ) :
    ∃ i, (i, ν.rowLen i) ∉ ν.cells ∧ μ.cells = insert (i, ν.rowLen i) ν.cells ∧
      ν.colLen (ν.rowLen i) = i ∧ μ.rowLen = Function.update ν.rowLen i (ν.rowLen i + 1) ∧
      μ.colLen = Function.update ν.colLen (ν.rowLen i) (i + 1) := by
  obtain ⟨⟨i, j⟩, hc, hins, h1, h2⟩ := exists_cell_of_le_of_card (covBy_iff.1 h).1 (covBy_iff.1 h).2
  simp only at h1 h2
  have hc1 := hc
  have hc2 := hc
  rw [mem_iff_lt_rowLen, not_lt] at hc1
  rw [mem_iff_lt_colLen, not_lt] at hc2
  obtain rfl : ν.rowLen i = j := by
    rcases h2 with rfl | h2
    · omega
    · have := mem_iff_lt_rowLen.1 h2
      omega
  have hi : ν.colLen (ν.rowLen i) = i := by
    rcases h1 with rfl | h1
    · omega
    · have := mem_iff_lt_colLen.1 h1
      omega
  have hmem : ∀ a b, (a, b) ∈ μ ↔ a = i ∧ b = ν.rowLen i ∨ (a, b) ∈ ν := fun a b => by
    rw [← mem_cells, hins, Finset.mem_insert, mem_cells, Prod.mk.injEq]
  refine ⟨i, fun hm => hc ((mem_cells _).1 hm), hins, hi, funext fun a => ?_, funext fun b => ?_⟩
  · refine eq_of_forall_lt_iff fun b => ?_
    rw [← mem_iff_lt_rowLen, hmem, mem_iff_lt_rowLen]
    rcases eq_or_ne a i with rfl | ha
    · rw [Function.update_self]
      omega
    · rw [Function.update_of_ne ha]
      simp [ha]
  · refine eq_of_forall_lt_iff fun a => ?_
    rw [← mem_iff_lt_colLen, hmem, mem_iff_lt_colLen]
    rcases eq_or_ne b (ν.rowLen i) with rfl | hb
    · rw [Function.update_self, hi]
      omega
    · rw [Function.update_of_ne hb]
      simp [hb]

/-- A row shorter than the row before it, or the first row, can be made longer by a box. -/
theorem exists_covBy_of_row {ν : YoungDiagram} {i : ℕ}
    (h : i = 0 ∨ ν.rowLen i < ν.rowLen (i - 1)) :
    ∃ μ, ν ⋖ μ ∧ μ.rowLen = Function.update ν.rowLen i (ν.rowLen i + 1) := by
  have hnot : (i, ν.rowLen i) ∉ ν := fun hm => lt_irrefl _ (mem_iff_lt_rowLen.1 hm)
  have hcov : ν ⋖ ν.insertCell (i, ν.rowLen i)
      (h.imp id fun h => mem_iff_lt_rowLen.2 h)
      ((Nat.eq_zero_or_pos (ν.rowLen i)).imp id fun h => mem_iff_lt_rowLen.2 (by
        simp only
        omega)) :=
    covBy_iff.2 ⟨cells_subset_iff.1 (Finset.subset_insert _ _),
      Finset.card_insert_of_notMem fun hm => hnot ((mem_cells _).1 hm)⟩
  refine ⟨_, hcov, ?_⟩
  obtain ⟨i', hi', hins, -, hrow, -⟩ := exists_row_of_covBy hcov
  have hmem : (i, ν.rowLen i) ∈ insert (i', ν.rowLen i') ν.cells :=
    hins ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.1 hmem with e | e
  · obtain rfl : i = i' := congrArg Prod.fst e
    exact hrow
  · exact absurd ((mem_cells _).1 e) hnot

end FurtherNotions.HilbertAction
