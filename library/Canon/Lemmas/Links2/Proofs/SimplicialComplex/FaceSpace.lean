import Canon.Lemmas.Links2.Proofs.SimplicialComplex.GeometricRealization
import Canon.Surface.ConjugacyProblem.Proofs.Double.Complex

/-!
# The union of the closed faces of a complex

The proofs about doubles of surfaces realise a complex on a finite vertex set `V` as the union of
its closed faces in `V → ℝ`. This is the polyhedron of the official realisation.

## Main results

* `Published2.Links.SimplicialComplex.image_realization_space_eq_faceSpace`: the two spaces agree.
-/

namespace Published2.Links.SimplicialComplex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For every complex on a finite vertex set, the linear isomorphism from the finitely supported
functions on the vertices to all functions takes the polyhedron of the official realisation onto the
union of the closed faces. -/
theorem image_realization_space_eq_faceSpace (F : PreAbstractSimplicialComplex V) :
    Finsupp.linearEquivFunOnFinite ℝ ℝ V '' F.realization.space =
      NormalSurfaces.Conjugacy.faceSpace F := by
  have h : F.realization.space = ⋃ s ∈ F.faces,
      convexHull ℝ ((s.image fun v => Finsupp.single v (1 : ℝ) : Finset (V →₀ ℝ)) :
        Set (V →₀ ℝ)) :=
    Set.biUnion_image
  rw [h, Set.image_iUnion₂]
  exact Set.iUnion₂_congr fun s _ => image_convexHull_single s

end Published2.Links.SimplicialComplex
