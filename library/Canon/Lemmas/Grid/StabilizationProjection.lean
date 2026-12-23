/-
The new column of a stabilization next to an `X` and the column of that `X` are adjacent.
-/
import Canon.Lemmas.Grid.StabilizationMaps

/-!
# Stabilization: the two columns of the block

Let `G'` arise from `G` by a stabilization next to an `X` (`Grid.Diagram.StabX`), with new column
`p`, and let `c` be the column of the `X` of the split row `j`.  The new column `p` and the old
column `c`, which is the column `p.succAbove c` of `G'`, are the two columns of the block of four
squares around the lattice point `(c.succ, j.succ)`: they are adjacent, in one of the two orders
(`Grid.Diagram.StabX.val_add_one_eq_or`).  This is the form in which the comparisons of the empty
rectangles of `G` and of `G'` take the position of the new column.
-/

namespace Grid

namespace Diagram

variable {n : ℕ} {G : Diagram n} {G' : Diagram (n + 1)} {j : Fin n} {p rO rX : Fin (n + 1)}

/-- In a stabilization next to an `X`, the new column `p` and the column `p.succAbove c` of the
old `X` of the split row are adjacent, in one of the two orders. -/
theorem StabX.val_add_one_eq_or (h : G.StabX G' j p rO rX) :
    (p : ℕ) + 1 = (p.succAbove (G.X.symm j) : ℕ) ∨
      (p.succAbove (G.X.symm j) : ℕ) + 1 = p := by
  rcases h.col with hc | hc
  · left
    rw [hc, Fin.succAbove_castSucc_self, Fin.val_castSucc, Fin.val_succ]
  · right
    rw [hc, Fin.succAbove_succ_self, Fin.val_castSucc, Fin.val_succ]

end Diagram

end Grid
