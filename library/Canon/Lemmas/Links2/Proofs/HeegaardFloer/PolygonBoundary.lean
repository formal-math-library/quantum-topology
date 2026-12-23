/-
The boundary conditions of bigons and triangles in the proofs and officially.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PolygonClass

/-!
# Boundary conditions of Whitney disks and triangles

The proofs write the boundary condition of a map of the disc as a set for each point of the unit
circle. The maps that send every point of the circle into its set are the official Whitney disks,
and in the same way the official Whitney triangles.

## Main results

* `Published2.Links.HeegaardFloer.isWhitneyDisk_iff_discBoundary`
* `Published2.Links.HeegaardFloer.isWhitneyTriangle_iff_triangleBoundary`
-/

open Metric HeegaardFloer FloerAnalysis

namespace Published2.Links.HeegaardFloer

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc : Set X} {x y v : X}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- **Whitney disks.** For all subsets and points of every space, a map of the disc is an official
Whitney disk exactly when it sends every point `z` of the circle into the set `discBoundary` of the
proofs at `z`. -/
theorem isWhitneyDisk_iff_discBoundary :
    IsWhitneyDisk Ta Tb x y u ↔
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z ∈ discBoundary Ta Tb x y z :=
  boundaryIn_discBoundary.symm

/-- **Whitney triangles.** For all subsets and points of every space, a map of the disc is an
official Whitney triangle exactly when it sends every point `z` of the circle into the set
`triangleBoundary` of the proofs at `z`. -/
theorem isWhitneyTriangle_iff_triangleBoundary :
    IsWhitneyTriangle Ta Tb Tc x y v u ↔
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z ∈ triangleBoundary Ta Tb Tc x y v z :=
  boundaryIn_triangleBoundary.symm

end Published2.Links.HeegaardFloer
