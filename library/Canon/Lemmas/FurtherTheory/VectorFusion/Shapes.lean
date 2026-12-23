import Canon.Lemmas.BoxRule.YoungDiagram

/-!
# The rows and columns of Young diagrams one box apart
-/

namespace FurtherTheory.VectorFusion

open YoungDiagram

variable {lam mu : YoungDiagram}

/-- A Young diagram is determined by the lengths of its columns. -/
theorem eq_of_colLen_eq (h : ∀ j, lam.colLen j = mu.colLen j) : lam = mu := by
  refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ => ?_)
  rw [mem_cells, mem_cells, mem_iff_lt_colLen, mem_iff_lt_colLen, h]

/-- The columns of the diagram with one row. -/
theorem colLen_hrow (n j : ℕ) : (hrow n).colLen j = if j < n then 1 else 0 := by
  refine eq_of_forall_lt_iff fun i => ?_
  rw [← mem_iff_lt_colLen, mem_hrow]
  split_ifs with h <;> simp [h]

/-- The rows of the diagram with one row. -/
theorem rowLen_hrow_eq (n i : ℕ) : (hrow n).rowLen i = if i = 0 then n else 0 := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← mem_iff_lt_rowLen, mem_hrow]
  split_ifs with h <;> simp [h]

/-- A diagram with one box more: the box is at the end of a row and of a column. -/
theorem exists_box (h : lam ≤ mu) (hc : mu.card = lam.card + 1) :
    ∃ r j, lam.rowLen r = j ∧ lam.colLen j = r ∧
      (∀ i, mu.rowLen i = lam.rowLen i + if i = r then 1 else 0) ∧
      ∀ i, mu.colLen i = lam.colLen i + if i = j then 1 else 0 := by
  obtain ⟨⟨r, j⟩, hnot, hins, h1, h2⟩ := exists_cell_of_le_of_card h hc
  simp only at h1 h2
  have hmem : ∀ a b, (a, b) ∈ mu ↔ (a, b) ∈ lam ∨ a = r ∧ b = j := fun a b => by
    rw [← mem_cells, hins, Finset.mem_insert, mem_cells, or_comm, Prod.mk.injEq]
  have hr : lam.rowLen r = j := by
    refine le_antisymm (rowLen_le_iff.2 hnot) ?_
    rcases h2 with h2 | h2
    · exact h2 ▸ Nat.zero_le _
    · have := mem_iff_lt_rowLen.1 h2
      omega
  have hj : lam.colLen j = r := by
    refine le_antisymm (colLen_le_iff.2 hnot) ?_
    rcases h1 with h1 | h1
    · exact h1 ▸ Nat.zero_le _
    · have := mem_iff_lt_colLen.1 h1
      omega
  refine ⟨r, j, hr, hj, fun i => eq_of_forall_lt_iff fun b => ?_,
    fun i => eq_of_forall_lt_iff fun a => ?_⟩
  · rw [← mem_iff_lt_rowLen, hmem, mem_iff_lt_rowLen]
    split_ifs with hi
    · subst hi
      omega
    · omega
  · rw [← mem_iff_lt_colLen, hmem, mem_iff_lt_colLen]
    split_ifs with hi
    · subst hi
      omega
    · omega

end FurtherTheory.VectorFusion
