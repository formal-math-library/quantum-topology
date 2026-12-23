import Canon.Lemmas.FloerAnalysis.Grid.TorusCircles
import Canon.Published2.Grid.Torus

/-!
# The grid circles on the torus and the official toroidal grid diagrams

The grid points and the horizontal and vertical grid circles of the Floer theory of grid diagrams
are those of the official toroidal grid diagrams, for every grid number.
-/

namespace Published2.Links.Grid

/-- The point of the torus of given grid coordinates is the official point over them. -/
theorem gridPoint_eq_point (n : ℕ) (x : ℝ × ℝ) :
    FloerAnalysis.Grid.gridPoint n x = ToroidalGrid.point n x.1 x.2 := rfl

/-- **The horizontal grid circles** are the official horizontal circles of a toroidal grid diagram,
with the same numbers and the same parameters, for every grid number. -/
theorem horizontal_eq_horizontal : FloerAnalysis.Grid.horizontal = ToroidalGrid.horizontal := rfl

/-- **The vertical grid circles** are the official vertical circles of a toroidal grid diagram, with
the same numbers and the same parameters, for every grid number. -/
theorem vertical_eq_vertical : FloerAnalysis.Grid.vertical = ToroidalGrid.vertical := rfl

end Published2.Links.Grid
