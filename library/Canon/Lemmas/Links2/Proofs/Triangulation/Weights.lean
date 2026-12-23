/-
The coordinates of the points of a triangulated space: the notion of the proofs, the official one.
-/
import Canon.Lemmas.Links2.Proofs.Triangulation.Simplex
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.FullSubcomplexRetraction
import Canon.Published2.Triangulation.Carrier

/-!
# Barycentric coordinates in a triangulated space

The weights of a point of a triangulated space, in the sense of the proofs, are its official
barycentric coordinates.

## Main results

* `Published2.Links.Triangulation.weights_eq_barycentricCoord`.
-/

namespace Published2.Links.Triangulation

variable {X : Type*} [TopologicalSpace X]

/-- **Barycentric coordinates.**  For every triangulation, every point and every vertex, the weight
of the point at the vertex in the sense of the proofs is the official barycentric coordinate. -/
theorem weights_eq_barycentricCoord (T : Canon.Triangulation X) (x : X)
    (v : Fin T.numVertices) : T.weights x v = Triangulation.barycentricCoord (equiv T) x v :=
  rfl

end Published2.Links.Triangulation
