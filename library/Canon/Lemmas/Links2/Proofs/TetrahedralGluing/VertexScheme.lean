import Canon.Lemmas.Links2.Proofs.TetrahedralGluing.Vertices
import Canon.Lemmas.Topology.TetrahedralGluing.SimplicialGluing
import Canon.Published2.GluingComplex

/-!
# The vertex scheme of a gluing of tetrahedra

The sets of vertices of the tetrahedra of a gluing and their faces form an abstract simplicial
complex, in the proofs on the classes of corners and officially on the points of the glued space.

## Main results

* `Published2.Links.GluingCells.mem_simplicialComplex_iff`
-/

namespace Published2.Links.GluingCells

/-- A set of classes of corners is a simplex of the complex of the proofs exactly when the set of
the corresponding points of the glued space is a simplex of the official vertex scheme, for every
gluing of tetrahedra. -/
theorem mem_simplicialComplex_iff {τ : Type} (K : TetrahedralGluing τ) (s : Finset K.Vertices) :
    s ∈ K.simplicialComplex.faces ↔
      s.map (verticesEquiv K).toEmbedding ∈ (GluingComplex.vertexScheme K).faces := by
  have h : ∀ t v, v ∈ K.facet t ↔ ∃ a, K.vertex t a = verticesEquiv K v := fun t v => by
    have ht : ∀ a, K.vertex t a = verticesEquiv K (K.cornerVertex (t, a)) := fun a =>
      (verticesEquiv_cornerClass K (t, a)).symm
    simp only [TetrahedralGluing.facet, Finset.mem_image, Finset.mem_univ, true_and, ht,
      Subtype.val_inj, (verticesEquiv K).injective.eq_iff]
  refine and_congr Finset.map_nonempty.symm (exists_congr fun t => ?_)
  simp only [Finset.subset_iff, h, Finset.mem_map_equiv]
  exact ⟨fun H v hv => by simpa using H hv, fun H v hv => by simpa [hv] using H (verticesEquiv K v)⟩

end Published2.Links.GluingCells
