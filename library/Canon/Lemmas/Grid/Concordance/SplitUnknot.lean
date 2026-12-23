/-
A grid diagram with a small unknot added.
-/
import Canon.Lemmas.Grid.StabilizationInsert
import Mathlib.Tactic.SplitIfs

/-!
# A grid diagram with a small unknot

`Grid.Diagram.splitUnknot G p r b` is the grid diagram `G` with two new columns at the position
`p` and two new rows at the position `r`, whose four new squares carry an unknot of grid number
two: the `O`s lie on the rising diagonal exactly if `b` holds.

## Main definitions

* `Grid.Diagram.splitUnknot`
-/

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The diagram with a small unknot in two new columns at `p` and two new rows at `r`; the two
new `O`s lie on the rising diagonal exactly if `b` holds. -/
def splitUnknot (G : Diagram n) (p r : Fin (n + 1)) (b : Bool) : Diagram (n + 2) where
  O := insertPoint p.succ (if b then r.succ else r.castSucc) (insertPoint p r G.O)
  X := insertPoint p.succ (if b then r.castSucc else r.succ) (insertPoint p r G.X)
  O_ne_X i := by
    rcases eq_or_ne i p.succ with rfl | hi
    · rw [insertPoint_apply_self, insertPoint_apply_self]
      cases b <;> simp [Fin.ext_iff]
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [insertPoint_apply_succAbove, insertPoint_apply_succAbove]
    rcases eq_or_ne i p with rfl | hi'
    · rw [insertPoint_apply_self, insertPoint_apply_self]
      cases b <;> simp [Fin.ext_iff, Fin.succAbove_castSucc_self, Fin.succAbove_succ_self]
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi'
    rw [insertPoint_apply_succAbove, insertPoint_apply_succAbove]
    have hne : r.succAbove (G.O i) ≠ r.succAbove (G.X i) := fun h =>
      G.O_ne_X i (Fin.succAbove_right_injective h)
    have hO : r.succAbove (G.O i) ≠ r := Fin.succAbove_ne r _
    have hX : r.succAbove (G.X i) ≠ r := Fin.succAbove_ne r _
    revert hne hO hX
    generalize r.succAbove (G.O i) = u, r.succAbove (G.X i) = v
    intro hne hO hX
    cases b <;> simp only [Fin.succAbove, Fin.lt_def, Fin.ext_iff, ne_eq, if_true, if_false,
      Bool.false_eq_true] at hne hO hX ⊢ <;> split_ifs <;> simp at * <;> omega

end Diagram

end Grid
