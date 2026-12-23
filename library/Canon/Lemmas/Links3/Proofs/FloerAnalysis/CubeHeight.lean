/-
The height of a state in the cube of resolutions: two versions.
-/
import Canon.Lemmas.FloerAnalysis.BDC.KhovanovPage
import Canon.Topology.Knot.Khovanov.CubeComplex

/-!
# The height of a state

The spectral sequence of the cube of resolutions filters by the number of ones of a state.  This
is the height of the vertex in the cube of the crossings.

## Main results

* `Published3.Links.khovanovPageHeight_eq_cubeHeight`.
-/

namespace Published3.Links

/-- **The height of a state** of a diagram is its height as a vertex of the cube of crossings. -/
theorem khovanovPageHeight_eq_cubeHeight (D : Diagram.PD) (s : D.State) :
    FloerAnalysis.KhovanovPage.height D s = (Khovanov.cubeHeight s : ℤ) :=
  rfl

end Published3.Links
