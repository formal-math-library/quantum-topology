import Canon.Lemmas.Grid.HopfFour
import Canon.Published.Grid.TorusLink

/-!
# Grid diagrams of torus links

The grid diagram `Grid.Diagram.hopfFour` of the Hopf link is the standard grid diagram
`Published.Grid.negativeTorusLink` of the negative torus link with parameters `2` and `2`.

## Main results

* `hopfFour_eq_negativeTorusLink`: the two diagrams are equal.
-/

namespace Published.Links.GridTorusLink

/-- The grid diagram `Grid.Diagram.hopfFour` of the Hopf link is the diagram
`Published.Grid.negativeTorusLink p q` for `p = q = 2`. -/
theorem hopfFour_eq_negativeTorusLink :
    Grid.Diagram.hopfFour = Published.Grid.negativeTorusLink 2 2 :=
  (Grid.Diagram.mk.injEq ..).mpr ⟨rfl, Equiv.ext (by decide)⟩

end Published.Links.GridTorusLink
