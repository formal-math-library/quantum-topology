/-
The height of a generator of a point cube is the official height of its state.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.PageBound
import Canon.Topology.Knot.Khovanov.CubeComplex

/-!
# The height of a generator of a point cube

Every generator of a `FarFloer.KhovanovRank.PointCube` lies over a vertex of the cube of
resolutions of a diagram.  Its height counts the crossings with the second resolution there, and is
the official height of the vertex.

## Main results

* `Published2.Links.Khovanov.pointCube_height_eq`
-/

namespace Published2.Links.Khovanov

open FarFloer.KhovanovRank Diagram

variable {D : PD} {R : Type} [CommRing R] [Algebra (ZMod 2) R] {σ : Type} [Fintype σ]
  {pt : D.Edge} {R₀ : Type} [CommRing R₀] [Algebra (ZMod 2) R₀] {m : ℕ}

/-- **The height of a generator of a point cube is the official height** of the vertex of the cube
below it. -/
theorem pointCube_height_eq (Q : PointCube D pt R R₀ σ m) (x : σ) :
    Q.height x = _root_.Khovanov.cubeHeight (Q.vertex x) :=
  rfl

end Published2.Links.Khovanov
