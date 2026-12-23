import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Parallel
import Canon.Published2.Triangulation.Carrier

/-!
# Barycentric coordinates in the proof that the torsion is invariant

The proof that the one-loop torsion is invariant has its own barycentric coordinates of a point of
a triangulated space, and its own set of vertices with a nonzero coordinate.  They are the official
barycentric coordinates and the official carrier.
-/

namespace Published2.Links.Triangulation

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) (x : X)

/-- **The coordinates agree**, for every triangulation and every point. -/
theorem coords_eq : SpineCalculus.Singular.coords T x = Triangulation.barycentricCoord T x :=
  rfl

/-- **The carriers agree**: the set `supportFace` of the vertices with a nonzero coordinate is the
carrier of the point, for every triangulation and every point. -/
theorem supportFace_eq : SpineCalculus.Singular.supportFace T x = Triangulation.carrier T x := by
  ext i
  rw [SpineCalculus.Singular.supportFace, Triangulation.carrier, Finset.mem_filter_univ,
    Finset.mem_filter_univ, coords_eq]

end Published2.Links.Triangulation
