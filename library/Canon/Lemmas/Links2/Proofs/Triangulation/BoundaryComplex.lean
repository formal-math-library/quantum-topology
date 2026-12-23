import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BoundaryWeight
import Canon.Published2.Pseudomanifold.Boundary

/-!
# The boundary complex of a triangulated three-manifold

The bound on the number of moves between diagrams uses the complex of the boundary of a triangulated
three-manifold, on the same vertices as the triangulation. It is the official boundary of the
triangulation, with the vertices that lie on no boundary triangle added as isolated points.
-/

open LowDimensionalTopology.Tower NormalSurfaces.Haken

namespace Published2.Links.Triangulation

/-- A triangle of a triangulation lies in a single tetrahedron if and only if it is a triangle of
the official boundary. -/
theorem isBoundaryTriangle_iff {M : Type*} [TopologicalSpace M] (T : Canon.Triangulation M)
    (F : Finset (Fin T.numVertices)) : T.tetraComplex.IsBoundaryTriangle F ↔
      F ∈ Pseudomanifold.boundary T.complex.toPreAbstractSimplicialComplex 3 ∧ F.card = 3 := by
  classical
  have htets : ∀ s, s ∈ T.tetraComplex.tets ↔ s ∈ T.complex.faces ∧ s.card = 4 := fun s ↦ by
    change s ∈ T.simplicesOfDim 3 ↔ _
    rw [Canon.Triangulation.simplicesOfDim, Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ s)
  have hcard : (T.tetraComplex.tetsAt F).card = 1 ↔
      ∃! u, u ∈ T.complex.faces ∧ F ⊆ u ∧ u.card = 3 + 1 := by
    rw [Finset.card_eq_one]
    refine exists_congr fun u ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' : ∀ s, s ∈ T.complex.faces ∧ F ⊆ s ∧ s.card = 3 + 1 ↔ s = u := fun s ↦ by
        refine Iff.trans ?_ (Finset.mem_singleton (a := u) (b := s))
        rw [← h, Canon.TetraComplex.tetsAt, Finset.mem_filter, htets]
        tauto
      exact ⟨(h' u).2 rfl, fun s hs ↦ (h' s).1 hs⟩
    · refine Finset.ext fun s ↦ ?_
      rw [Finset.mem_singleton, Canon.TetraComplex.tetsAt, Finset.mem_filter, htets]
      exact ⟨fun hs ↦ h.2 s ⟨hs.1.1, hs.2, hs.1.2⟩,
        fun hs ↦ hs ▸ ⟨⟨h.1.1, h.1.2.2⟩, h.1.2.1⟩⟩
  constructor
  · rintro ⟨hF, h1⟩
    obtain ⟨s, hs, hFs, h3⟩ := (Canon.TetraComplex.mem_triangles _).1 hF
    have hne : F.Nonempty := Finset.card_pos.1 (by omega)
    have hFK : F ∈ T.complex.faces := (T.complex.isRelLowerSet_faces ((htets s).1 hs).1).2 hFs hne
    exact ⟨⟨hne, F, hFK, subset_rfl, h3, hcard.1 h1⟩, h3⟩
  · rintro ⟨⟨-, t, -, hFt, ht3, hu⟩, h3⟩
    obtain rfl : F = t := Finset.eq_of_subset_of_card_le hFt (by omega)
    obtain ⟨u, huK, hFu, hu4⟩ := hu.exists
    exact ⟨(Canon.TetraComplex.mem_triangles _).2 ⟨u, (htets u).2 ⟨huK, hu4⟩, hFu, h3⟩, hcard.2 hu⟩

variable (d : ℕ × List (List ℕ))

/-- The faces of the boundary complex of the proof are the simplices of the official boundary of the
triangulation and all single vertices. -/
theorem mem_boundaryComplex_iff (s : Finset (Fin (listTriangulation d).numVertices)) :
    s ∈ boundaryComplex d ↔ s.card = 1 ∨
      s ∈ Pseudomanifold.boundary (listTriangulation d).complex.toPreAbstractSimplicialComplex 3 := by
  constructor
  · rintro ⟨hne, h | ⟨F, hF, hsF⟩⟩
    · exact Or.inl h
    · have hF' := (isBoundaryTriangle_iff _ F).1 hF
      exact Or.inr ((PreAbstractSimplicialComplex.isRelLowerSet_faces _ hF'.1).2 hsF hne)
  · rintro (h | ⟨hne, t, ht, hst, h3, hu⟩)
    · exact ⟨Finset.card_pos.1 (by omega), Or.inl h⟩
    · refine ⟨hne, Or.inr ⟨t, (isBoundaryTriangle_iff _ t).2 ⟨⟨?_, t, ht, subset_rfl, h3, hu⟩, h3⟩,
        hst⟩⟩
      exact Finset.card_pos.1 (by omega)

end Published2.Links.Triangulation
