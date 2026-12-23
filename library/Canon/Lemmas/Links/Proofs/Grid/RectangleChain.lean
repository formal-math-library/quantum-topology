import Canon.Grid.State
import Canon.Lemmas.Grid.RectPair

/-!
# The two-chain of a grid rectangle, by columns

A rectangle that leaves a grid state is determined by its two columns. The two-chain of such a
rectangle is written directly in terms of the columns as `Grid.colChain`.

## Main result

* `Published.Links.Grid.colChain_eq`: the two-chains agree.
-/

namespace Published.Links.Grid

open _root_.Grid

variable {n : ℕ} (x : State n)

/-- For a rectangle that leaves the grid state `x`, so that its lower left and its upper right
corner are points of `x`, the multiplicity of a cell is `Grid.colChain`. -/
theorem colChain_eq {r : RectB n} (hl : x r.left = r.bottom) (hr : x r.right = r.top)
    (i j : Fin n) : colChain x r.left r.right i j = r.chain (i, j) := by
  rw [r.chain_apply, colChain, hl, hr]

/-- Equal columns bound no rectangle, and the multiplicities `Grid.colChain x a a` vanish. -/
theorem colChain_self (a i j : Fin n) : colChain x a a i j = 0 := by
  simp [colChain, arcInd, InArc]

end Published.Links.Grid
