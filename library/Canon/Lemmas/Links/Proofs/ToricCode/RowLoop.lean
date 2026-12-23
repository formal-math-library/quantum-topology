import Canon.Lemmas.ToricCode.CodeSpace
import Canon.Published.ToricCode.SquareLattice

/-!
# The horizontal loops of the square lattice on the torus

The horizontal edges of one row of the `L × L` square lattice on the torus form a loop. It is given
by its row for `ToricCode.rowLoop`, and it is the horizontal case of the straight loops
`Published.ToricCode.straightLoop`.

## Main results

* `Published.Links.ToricRowLoop.rowLoop_eq_straightLoop`: the two chains of edges are equal.
* `Published.Links.ToricRowLoop.straightLoop_eq_rowLoop_iff`: no other straight loop is a row.
-/

open ToricCode (rowLoop)
open Published.ToricCode (straightLoop)

namespace Published.Links.ToricRowLoop

variable {L : ℕ}

/-- The chain `ToricCode.rowLoop c` of the horizontal edges of the row `c` is the straight loop
`Published.ToricCode.straightLoop 0 c`, for every row of every lattice. -/
theorem rowLoop_eq_straightLoop (c : ZMod L) : rowLoop c = straightLoop 0 c :=
  funext fun _ => if_congr and_comm rfl rfl

/-- Among the straight loops `Published.ToricCode.straightLoop` only the horizontal loop at the
height `c` is the loop `ToricCode.rowLoop c`. -/
theorem straightLoop_eq_rowLoop_iff (i : Fin 2) (b c : ZMod L) :
    straightLoop i b = rowLoop c ↔ i = 0 ∧ b = c := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2, rowLoop_eq_straightLoop]⟩
  have h' := congrFun h (b, b, i)
  fin_cases i
  · simpa [straightLoop, rowLoop] using h'
  · simp [straightLoop, rowLoop] at h'

end Published.Links.ToricRowLoop
