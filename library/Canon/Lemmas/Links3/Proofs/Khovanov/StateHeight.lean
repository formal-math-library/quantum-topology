import Canon.Lemmas.Dowlin.CubePage
import Canon.Topology.Knot.Khovanov.CubeComplex

/-!
# The height of a state of a diagram

The cube of factorisations is graded with the number `Dowlin.stateHeight s` of ones of a state `s`.
This is the height of the vertex `s` of the cube of the crossings.

## Main results

* `Published3.Links.stateHeight_eq_cubeHeight`
-/

namespace Published3.Links

/-- **The height of a state** of a diagram is its height as a vertex of the cube of crossings. -/
theorem stateHeight_eq_cubeHeight (D : Diagram.PD) (s : D.State) :
    Dowlin.stateHeight s = (Khovanov.cubeHeight s : ℤ) :=
  rfl

end Published3.Links
