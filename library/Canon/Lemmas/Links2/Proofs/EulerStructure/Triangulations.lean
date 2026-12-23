import Canon.Bridge.Proofs.EulerStructure.Vect.CanonicalExists
import Canon.Published2.Triangulation.Map

/-!
# Triangulations moved by a homeomorphism

The comparison of Euler structures and nonsingular vector fields moves a triangulation of a manifold
by a homeomorphism of the manifold. This is the image of the triangulation in the official sense.
-/

namespace Published2.Links.EulerStructure

/-- **Moved triangulations.** A triangulation of a space moved by a homeomorphism of the space,
`EulerVect.moveTriangulation`, is its image under the homeomorphism, for all spaces. -/
theorem moveTriangulation_eq {M : Type*} [TopologicalSpace M] (T : TriangulationB M) (e : M ≃ₜ M) :
    EulerVect.moveTriangulation T e = Triangulation.map T e :=
  rfl

end Published2.Links.EulerStructure
