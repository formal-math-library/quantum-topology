/-
The strands through the three crossings of the lower side of a third move.
-/
import Mathlib.Data.Fin.VecNotation

/-!
# The strands of three crossings

The three crossings of the lower side of a third move are joined by nine strands: three come in
from below, three run between the crossings or past one of them, and three leave at the top.

* `FurtherTheory.ThirdMoveUnique.IsEnd`: the four ends of a crossing.
* `FurtherTheory.ThirdMoveUnique.strandAt`: the strand at an end.
-/

namespace FurtherTheory.ThirdMoveUnique

/-- The pieces of a crossing at its ends: lower left, lower right, upper right and upper left. -/
abbrev IsEnd (k : Fin 8) : Prop := k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7

/-- The number of the strand at an end of one of the three crossings: `0`, `1` and `2` come in,
`7`, `8` and `6` leave. -/
def strandAt : Fin 3 → Fin 8 → Fin 9 :=
  ![![0, 1, 0, 0, 0, 0, 4, 3], ![4, 2, 0, 0, 0, 0, 6, 5], ![3, 5, 0, 0, 0, 0, 8, 7]]

end FurtherTheory.ThirdMoveUnique
