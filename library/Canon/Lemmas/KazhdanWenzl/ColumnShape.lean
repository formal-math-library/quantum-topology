/-
The shape of the column tableau.
-/
import Canon.Lemmas.Hecke.Seminormal.SignIdem
import Canon.Lemmas.KazhdanWenzl.YoungChains

/-!
# The shape of the column tableau

The column tableau with `j` cells has the shape of a column with `j` cells.
-/

universe u

namespace KazhdanWenzl

namespace YDn

open YoungDiagram

/-- The shape of the column tableau with `j` cells is the column with `j` cells. -/
theorem shape_column (j : ℕ) : (Std.column j).shape = colDiagram j := by
  ext x
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, Std.mem_shape, mem_colDiagram]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨rfl, i.2⟩
  · rintro ⟨h0, hx⟩
    exact ⟨⟨x.1, hx⟩, Prod.ext rfl h0.symm⟩

end YDn

end KazhdanWenzl

namespace QuantumGroup

namespace OqSL

open CategoryTheory MonoidalCategory HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram
  KazhdanWenzl

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ) (hn : 2 ≤ n) (ht : Admissible (q ^ 2))

/-- The column tableau with `n` cells has at most `n` rows. -/
theorem colLen_shape_column_le : (Std.column n).shape.colLen 0 ≤ n := by
  have h : ((n, 0) : ℕ × ℕ) ∉ (Std.column n).shape := by
    rw [YDn.shape_column, mem_colDiagram]
    exact fun h => lt_irrefl n h.2
  rw [mem_iff_lt_colLen] at h
  omega

end OqSL

end QuantumGroup
