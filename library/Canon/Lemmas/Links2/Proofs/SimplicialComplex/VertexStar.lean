/-
The open star of a vertex in barycentric coordinates.
-/
import Canon.Lemmas.Links2.Proofs.SimplicialComplex.GeometricRealization
import Canon.Lemmas.Links3.SimplicialComplex.OpenStar
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Smoothing.VertexCap

/-!
# The open star of a vertex

The proofs define the open star of a vertex of a finite complex by barycentric coordinates, as the
points with positive weight at the vertex.  It is the official open star
`Published2.OpenStar.openStar` of the vertex, the union of the interiors of the simplices that
contain it.

## Main results

* `Published2.Links.SimplicialComplex.image_openStar`
-/

open Geometry.SimplicialComplex Published2.OpenStar

namespace Published2.Links.SimplicialComplex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The open star of a vertex.**  For every vertex of a complex on a finite vertex set, the points
of the official open star are those with positive weight at the vertex. -/
theorem image_openStar (K : AbstractSimplicialComplex V) (v : V) :
    Finsupp.linearEquivFunOnFinite ℝ ℝ V ''
        openStar K.toPreAbstractSimplicialComplex.realization {Finsupp.single v 1} =
      Subtype.val '' Canon.PLSmoothing.vertexStar K v := by
  ext x
  rw [← (Finsupp.linearEquivFunOnFinite ℝ ℝ V).apply_symm_apply x,
    (Finsupp.linearEquivFunOnFinite ℝ ℝ V).injective.mem_set_image]
  generalize (Finsupp.linearEquivFunOnFinite ℝ ℝ V).symm x = w
  have hK : w ∈ K.toPreAbstractSimplicialComplex.realization.space ↔
      (w : V → ℝ) ∈ Canon.geometricRealization K := by
    rw [← image_realization_space]
    exact ((Finsupp.linearEquivFunOnFinite ℝ ℝ V).injective.mem_set_image).symm
  have h2 : Finsupp.linearEquivFunOnFinite ℝ ℝ V w ∈
      Subtype.val '' Canon.PLSmoothing.vertexStar K v ↔
        w ∈ K.toPreAbstractSimplicialComplex.realization.space ∧ 0 < w v := by
    rw [hK]
    constructor
    · rintro ⟨y, hy, h⟩
      have h' : (y : V → ℝ) = w := h
      exact ⟨h' ▸ y.2, h' ▸ hy⟩
    · exact fun h => ⟨⟨w, h.1⟩, h.2, rfl⟩
  have h1 : w ∈ openStar K.toPreAbstractSimplicialComplex.realization {Finsupp.single v 1} ↔
      ∃ t, (t ∈ K.toPreAbstractSimplicialComplex.realization.faces ∧ Finsupp.single v 1 ∈ t) ∧
        w ∈ simplexInterior t := by
    simp [openStar, starFaces]
  rw [h1, h2]
  constructor
  · rintro ⟨t, ⟨ht, hv⟩, hw⟩
    obtain ⟨s, hs, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    obtain ⟨h0, -, h⟩ := mem_simplexInterior_image_single.1 hw
    refine ⟨mem_space_iff.2 ⟨_, ht, hw.1⟩, (h0 v).lt_of_ne' ((h v).1 ?_)⟩
    exact (single_one_injective.mem_finset_image).1 hv
  · rintro ⟨hw, hv⟩
    obtain ⟨s, hs, h0, h1, h⟩ := (mem_space_onFinsupp _ _).1 hw
    have hsub : w.support ⊆ s := fun u hu =>
      not_not.1 fun hus => Finsupp.mem_support_iff.1 hu (h u hus)
    refine ⟨w.support.image fun v => Finsupp.single v (1 : ℝ), ⟨?_, ?_⟩, ?_⟩
    · exact (image_single_mem_faces_onFinsupp _ _).2
        (K.isRelLowerSet_faces.mem_of_le hs hsub ⟨v, Finsupp.mem_support_iff.2 hv.ne'⟩)
    · exact Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hv.ne')
    · refine mem_simplexInterior_image_single.2 ⟨h0, ?_, fun u => Finsupp.mem_support_iff⟩
      rw [← h1]
      exact Finset.sum_subset hsub fun u _ hu => Finsupp.notMem_support_iff.1 hu

end Published2.Links.SimplicialComplex
