/-
The carrier of a face of a subdivision of a triangulation.
-/
import Canon.Lemmas.Links2.Proofs.Triangulation.Simplex
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.DiscCut
import Canon.Published2.Triangulation.Carrier

/-!
# The carrier of a face of a subdivision

The proofs assign to a face of a subdivision of a triangulation the simplex of the triangulation
whose interior contains the interior of this face.  It is the official carrier of every interior
point of the face.

## Main results

* `Published2.Links.Triangulation.carrier_eq`
-/

open Canon (IsSubdivision openFace unitVertex)

namespace Published2.Links.Triangulation

variable {X : Type*} [TopologicalSpace X]

/-- **The carriers agree**, for every triangulation `T` and every subdivision `K'` of its
polyhedron: the carrier of a face `a` of `K'` in the sense of the proofs is the official carrier of
each point `x` of the triangulated space whose barycentric coordinates form a point in the interior
of `a`. -/
theorem carrier_eq (T : Canon.Triangulation X)
    {K' : Geometry.SimplicialComplex ℝ (Fin T.numVertices → ℝ)}
    (hK' : IsSubdivision K' T.geometricComplex) {a : Finset (Fin T.numVertices → ℝ)}
    (ha : a ∈ K'.faces) {x : X}
    (hx : Triangulation.barycentricCoord (equiv T) x ∈ openFace a) :
    T.carrier a = Triangulation.carrier (equiv T) x := by
  have hex : ∃ t ∈ T.complex.faces, openFace a ⊆ openFace (t.map unitVertex) := by
    obtain ⟨_, ⟨t, ht, rfl⟩, hat⟩ := hK'.exists_openFace_subset ha
    exact ⟨t, ht, hat⟩
  have h : openFace a ⊆ openFace ((T.carrier a).map unitVertex) := by
    simp only [Canon.Triangulation.carrier, dif_pos hex]
    exact hex.choose_spec.2
  obtain ⟨w, hw, -, hwx⟩ := h hx
  ext v
  have hv : Triangulation.barycentricCoord (equiv T) x v =
      if v ∈ T.carrier a then w (unitVertex v) else 0 := by
    rw [← hwx, Finset.sum_map, Finset.sum_apply]
    simp [Canon.unitVertex_apply]
  refine Iff.trans ?_ (Finset.mem_filter_univ (α := Fin (equiv T).numVertices) v).symm
  rw [hv]
  split_ifs with hva
  · simpa [hva] using (hw _ (Finset.mem_map_of_mem _ hva)).ne'
  · simp [hva]

end Published2.Links.Triangulation
