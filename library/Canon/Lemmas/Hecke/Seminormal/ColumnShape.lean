/-
The shape of a column tableau.
-/
import Canon.Lemmas.Hecke.Seminormal.SignIdem

/-!
# The shape of a column tableau
-/

namespace YoungDiagram

namespace Std

variable {n : ℕ}

/-- The cells of the shape of the column tableau: the first `n` cells of the first column. -/
theorem mem_shape_column {x : ℕ × ℕ} : x ∈ (column n).shape ↔ x.2 = 0 ∧ x.1 < n := by
  rw [mem_shape]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨rfl, j.isLt⟩
  · rintro ⟨h2, h1⟩
    exact ⟨⟨x.1, h1⟩, Prod.ext rfl h2.symm⟩

end Std

end YoungDiagram
