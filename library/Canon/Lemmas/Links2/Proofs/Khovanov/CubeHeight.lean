/-
The height of a generator of a cube of points.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.PageBound
import Canon.Topology.Knot.Khovanov.CubeComplex

/-!
# Heights of generators and of vertices of the cube

The proof that Khovanov homology bounds the rank of a spectral sequence grades the generators of a
`FarFloer.KhovanovRank.PointCube` by a height of their own.  It is the official height
`Khovanov.cubeHeight` of the vertex of the cube of resolutions at which the generator sits.

## Main results

* `Published2.Links.Khovanov.height_eq_cubeHeight`: the two heights agree.
-/

open Diagram FarFloer.KhovanovRank

namespace Published2.Links.Khovanov

variable {D : PD} {R : Type} [CommRing R] [Algebra (ZMod 2) R] {σ : Type} [Fintype σ]
  {pt : D.Edge} {R₀ : Type} [CommRing R₀] [Algebra (ZMod 2) R₀] {m : ℕ}
  (Q : PointCube D pt R R₀ σ m)

/-- **The heights agree.**  The height of a generator is the height of its vertex in the cube of
resolutions, the number of crossings with the second smoothing, for every cube of points and every
generator. -/
theorem height_eq_cubeHeight (x : σ) :
    Q.height x = _root_.Khovanov.cubeHeight (Q.vertex x) :=
  rfl

end Published2.Links.Khovanov
