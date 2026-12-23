/-
The braid word read off a planar grid diagram.
-/
import Canon.Grid.Diagram

/-!
# The braid word of a grid diagram

The link of a planar grid diagram becomes a closed braid when every horizontal segment whose `X`
lies on the left of its `O` is replaced by the complementary arc of its row, run around the back
of a cylinder on which the diagram is wrapped: all horizontal segments then run towards the
right, around an axis parallel to the columns.  The strands of this braid are the rows met by a
vertical line between two columns, ordered from the bottom; in every column the strand that
arrives in the row of the `X` jumps to the row of the `O`, passing over the strands of the rows
in between.

## Main definitions

* `Grid.Diagram.rowsBefore G c`: the rows met just before the column `c`.
* `Grid.Diagram.braidStrands G`: the number of strands.
* `Grid.Diagram.columnLetters G i`: the crossings made in the column `i`.
* `Grid.Diagram.braidWord G`: the braid word of the diagram.
-/

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The rows met by the vertical line between the columns `c - 1` and `c`, when every horizontal
segment is run from its `O` towards the right until its `X`, passing around the back if the `X`
lies on the left of the `O`: the row `j`, with its `O` in the column `a` and its `X` in the
column `b`, is met if `a < c ≤ b`, or if `b < a` and `a < c` or `c ≤ b`. -/
def rowsBefore (G : Diagram n) (c : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n =>
    ((G.O.symm j : ℕ) < c ∧ c ≤ (G.X.symm j : ℕ)) ∨
      ((G.X.symm j : ℕ) < (G.O.symm j : ℕ) ∧
        ((G.O.symm j : ℕ) < c ∨ c ≤ (G.X.symm j : ℕ)))

/-- The number of strands of the braid of a grid diagram: the number of rows whose `X` lies on
the left of their `O`, which are the rows met on the left of the first column. -/
def braidStrands (G : Diagram n) : ℕ := (G.rowsBefore 0).card

/-- The crossings made in the column `i`, as pairs of a position and a sign.  The strands are
numbered from the bottom.  The strand in the row of the `X`, which is number `p` among the rows
met before the column, jumps to the row of the `O` over the `k` strands in between: upwards
through the positions `p, p + 1, …, p + k - 1` with the sign `false`, downwards through the
positions `p - 1, p - 2, …, p - k` with the sign `true`. -/
def columnLetters (G : Diagram n) (i : Fin n) : List (ℕ × Bool) :=
  if G.X i < G.O i then
    (List.range ((G.rowsBefore i).filter fun j => G.X i < j ∧ j < G.O i).card).map fun a =>
      (((G.rowsBefore i).filter fun j => j < G.X i).card + a, false)
  else
    (List.range ((G.rowsBefore i).filter fun j => G.O i < j ∧ j < G.X i).card).map fun a =>
      (((G.rowsBefore i).filter fun j => j < G.X i).card - 1 - a, true)

/-- The crossings of all columns, from the first column to the last. -/
def braidLetters (G : Diagram n) : List (ℕ × Bool) :=
  (List.finRange n).flatMap G.columnLetters

/-- The braid word of a grid diagram, in the generators of the braid group on
`G.braidStrands` strands and their inverses: the crossings of all columns, from the first
column to the last.  (Every position is smaller than the number of strands minus one, see
`Grid.Diagram.lt_of_mem_braidLetters`; a position out of range would be dropped.) -/
def braidWord (G : Diagram n) : List (Fin (G.braidStrands - 1) × Bool) :=
  G.braidLetters.filterMap fun l =>
    if h : l.1 < G.braidStrands - 1 then some (⟨l.1, h⟩, l.2) else none

end Diagram

end Grid
