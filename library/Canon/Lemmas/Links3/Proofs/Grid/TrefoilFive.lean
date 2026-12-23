/-
A grid diagram of the trefoil of grid number five.
-/
import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.Grid.TrefoilFive
import Canon.Published3.Grid.Symmetry
import Canon.Published3.Grid.TorusGrid

/-!
# The grid diagram of the trefoil of grid number five

The diagram with the `O`s on the rising diagonal and the `X`s two rows above them is the standard
grid diagram of the torus link `T(2, 3)`, reflected in a vertical line.

## Main results

* `Published3.Links.TrefoilFive.trefoilFive_eq`: the two diagrams are equal.
-/

namespace Published3.Links.TrefoilFive

/-- The grid diagram of the trefoil with the `O`s on the rising diagonal is the reflection of the
standard grid diagram of the torus link `T(2, 3)`. -/
theorem trefoilFive_eq :
    Grid.Diagram.trefoilFive = Published3.Grid.reflect (Published3.Grid.torusGrid 2 3) :=
  Grid.Diagram.ext (by decide) (by decide)

end Published3.Links.TrefoilFive
