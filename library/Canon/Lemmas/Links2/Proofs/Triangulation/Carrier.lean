import Canon.Lemmas.EulerStructure.Vect.Carrier
import Canon.Published2.Triangulation.Carrier

/-!
# Barycentric coordinates and carriers of points

The proofs about vector fields on triangulated manifolds use the barycentric coordinates of the
points of a triangulated space and the carrier of a point, the set of the vertices with a nonzero
coordinate.  For every triangulation and every point they are the official ones.

## Main results

* `Published2.Links.Triangulation.eulerVect_coords_eq`: the coordinates.
* `Published2.Links.Triangulation.eulerVect_carrier_eq`: the carriers.
-/

namespace Published2.Links.Triangulation

variable {M : Type*} [TopologicalSpace M] (T : TriangulationB M) (x : M)

/-- **Barycentric coordinates** `EulerVect.coords` of the points of any triangulated space are the
official ones. -/
theorem eulerVect_coords_eq :
    EulerVect.coords T x = Published2.Triangulation.barycentricCoord T x :=
  rfl

/-- **The carrier** `EulerVect.carrier` of a point of any triangulated space is the official one. -/
theorem eulerVect_carrier_eq : EulerVect.carrier T x = Published2.Triangulation.carrier T x :=
  rfl

end Published2.Links.Triangulation
