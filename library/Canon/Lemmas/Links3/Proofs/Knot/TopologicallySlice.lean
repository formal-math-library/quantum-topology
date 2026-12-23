import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold.HalfSpaceEmbedding
import Canon.Lemmas.TopManifold.SliceDiscBasic
import Canon.Other.Proofs.Knot.Concordance.TopologicallySlice

/-!
# Topologically slice knots: half-plane charts and proper submanifolds

Some proofs ask of a slice disc that it is compact, that half-space charts of the four-manifold
carry it to the flat half-plane, and that it meets the boundary of the manifold in the knot. The
official slice discs are proper two-dimensional submanifolds, with charts of two kinds, whose
boundary circle is the knot. In a Hausdorff space, so in every four-manifold, the two notions of a
topologically slice knot are the same.

## Main results

* `Published3.Links.hasFlatHalfPlaneCharts_iff`
* `Published3.Links.isLocallyFlatSurface_iff_isProperSubmanifold`
* `Published3.Links.isTopologicallySliceIn_iff`
-/

open Set Metric TopManifold

namespace Published3.Links

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A chart carries a set onto the part of a model set in its image exactly when, on its domain, the
set is the preimage of the model set. -/
theorem image_source_inter_eq_iff (e : OpenPartialHomeomorph X Y) (D : Set X) (P : Set Y) :
    e '' (e.source ∩ D) = e.target ∩ P ↔ ∀ x ∈ e.source, x ∈ D ↔ e x ∈ P := by
  constructor
  · refine fun h x hx => ⟨fun hD => (h.subset ⟨x, ⟨hx, hD⟩, rfl⟩).2, fun hP => ?_⟩
    obtain ⟨y, hy, hxy⟩ := h.superset ⟨e.map_source hx, hP⟩
    exact e.injOn hy.1 hx hxy ▸ hy.2
  · refine fun h => Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, ⟨hx, hD⟩, rfl⟩
      exact ⟨e.map_source hx, (h x hx).1 hD⟩
    · have hs := e.map_target hy.1
      exact ⟨e.symm y, ⟨hs, (h _ hs).2 (by rw [e.right_inv hy.1]; exact hy.2)⟩, e.right_inv hy.1⟩

/-- The model plane of `ℝ⁴` is cut out by the last two coordinates. -/
theorem mem_coordPlane_four_two (y : EuclideanSpace ℝ (Fin 4)) :
    y ∈ coordPlane 4 2 ↔ y 2 = 0 ∧ y 3 = 0 := by
  refine ⟨fun h => ⟨h 2 le_rfl, h 3 (by decide)⟩, fun h i hi => ?_⟩
  fin_cases i
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact h.1
  · exact h.2

/-- A set has flat half-plane charts at its points exactly when each of them has a submanifold
chart of type (α) or (β), the two types that a proper surface has. -/
theorem hasFlatHalfPlaneCharts_iff (D : Set X) :
    Canon.HasFlatHalfPlaneCharts D ↔
      ∀ x ∈ D, HasFlatChartAt 4 2 D x ∨ HasBoundaryChartAt 4 2 D x := by
  refine forall₂_congr fun x hx => ⟨?_, ?_⟩
  · rintro ⟨e, hxe, he⟩
    by_cases h0 : (e x).1 0 = 0
    · refine Or.inr ⟨two_pos, e, hxe, h0, (image_source_inter_eq_iff _ _ _).2 fun y hy => ?_⟩
      exact (he y hy).trans (mem_coordPlane_four_two _).symm
    · refine Or.inl ⟨e.trans (EuclideanHalfSpace.expChart 4).symm, ?_, ?_⟩
      · rw [OpenPartialHomeomorph.trans_source]
        exact ⟨hxe, lt_of_le_of_ne (e x).2 (Ne.symm h0)⟩
      · refine (image_source_inter_eq_iff _ _ _).2 fun y hy => ?_
        rw [OpenPartialHomeomorph.trans_source] at hy
        rw [he y hy.1, mem_coordPlane_four_two]
        simp [EuclideanHalfSpace.expChart_symm_apply]
  · rintro (⟨e, hxe, he⟩ | ⟨-, e, hxe, -, he⟩)
    · refine ⟨e.trans (EuclideanHalfSpace.expChart 4), ?_, fun y hy => ?_⟩
      · rw [OpenPartialHomeomorph.trans_source]
        exact ⟨hxe, mem_univ _⟩
      · rw [OpenPartialHomeomorph.trans_source] at hy
        rw [(image_source_inter_eq_iff _ _ _).1 he y hy.1, mem_coordPlane_four_two]
        simp [EuclideanHalfSpace.expChart_apply]
    · exact ⟨e, hxe, fun y hy =>
        ((image_source_inter_eq_iff _ _ _).1 he y hy).trans (mem_coordPlane_four_two _)⟩

/-- In a Hausdorff space the locally flat surfaces are the compact proper submanifolds of
dimension two of a four-manifold. -/
theorem isLocallyFlatSurface_iff_isProperSubmanifold [T2Space X] (D : Set X) :
    Canon.IsLocallyFlatSurface D ↔ IsCompact D ∧ IsProperSubmanifold 4 2 D :=
  ⟨fun h => ⟨h.1, by decide, h.1.isClosed, (hasFlatHalfPlaneCharts_iff D).1 h.2⟩,
    fun h => ⟨h.1, (hasFlatHalfPlaneCharts_iff D).2 h.2.2.2⟩⟩

/-- A set with flat half-plane charts meets the two boundaries of the ambient space in the same
points. -/
theorem inter_manifoldBoundary_eq {D : Set X} (h : Canon.HasFlatHalfPlaneCharts D) :
    D ∩ Canon.manifoldBoundary 4 X = D ∩ boundary 4 X := by
  refine Subset.antisymm (fun x hx => ⟨hx.1, ?_⟩)
    (inter_subset_inter_right _ boundary_subset_other)
  obtain ⟨e, hxe, -⟩ := h x hx.1
  exact (exists_chart_of_mem_source e hxe).resolve_left hx.2

/-- **Topologically slice knots.** In a Hausdorff space, in particular in every four-manifold, a
set is the boundary of a locally flat proper disc exactly when it is topologically slice in the
official sense. -/
theorem isTopologicallySliceIn_iff [T2Space X] (K : Set X) :
    Canon.IsTopologicallySliceIn X K ↔ IsTopologicallySlice K := by
  constructor
  · rintro ⟨D, h, hD, -, hK⟩
    refine ⟨D, ((isLocallyFlatSurface_iff_isProperSubmanifold D).1 hD).2, h.symm, ?_⟩
    rw [← hK]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨h.symm p, by simpa using hp, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨h y, hy, by simp⟩
  · rintro ⟨D, hD⟩
    have hflat : Canon.IsLocallyFlatSurface D :=
      (isLocallyFlatSurface_iff_isProperSubmanifold D).2 ⟨hD.isCompact, hD.1⟩
    have hb : D ∩ Canon.manifoldBoundary 4 X = K := by
      rw [inter_manifoldBoundary_eq hflat.2, ← hD.boundary_eq_inter_boundary]
    obtain ⟨-, e, hK⟩ := hD
    refine ⟨D, e.symm, hflat, hb, ?_⟩
    rw [← hK]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e.symm y, hy, by simp⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨e p, by simpa using hp, rfl⟩

end Published3.Links
