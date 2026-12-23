import Canon.Lemmas.Grid.UnknotTwo
import Canon.Published.Grid.UnknotTwo

/-!
# The smallest grid diagram of the unknot

The grid diagram of grid number two with its `O`s on the rising diagonal and its `X`s on the falling
one is defined twice, as `Grid.Diagram.unknotTwo` and as `Published.Grid.unknotTwo`.  The two
definitions give the same grid diagram.
-/

namespace Published.Links.Grid

/-- The grid diagram `Grid.Diagram.unknotTwo` is the grid diagram `Published.Grid.unknotTwo`. -/
theorem unknotTwo_eq : Grid.Diagram.unknotTwo = Published.Grid.unknotTwo :=
  rfl

end Published.Links.Grid
