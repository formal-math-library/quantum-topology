/-
The cut-open surface of a region of a triangulated simple polyhedron.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.CutSurfaceUnique
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SheetManifold
import Canon.Lemmas.Topology.PiecewiseLinear.SquareKinds
import Canon.Lemmas.SimplicialComplex.LinearBijOn

/-!
# Cut-open surfaces of regions exist

In a triangulated simple polyhedron without boundary the points with disc neighbourhoods are
those off the edges in three triangles, so a region is a sheet less that set and the sheet cut
open is a cut-open surface of it.

## Main results

* `HandleCalculus.LineField.discPoints_eq`: the disc points.
* `HandleCalculus.LineField.isCutSurface_sheetSurface`: the cut-open surface of the region.
-/

noncomputable section

open Set Topology Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open SpineModel SpinePointKinds SimplePolyhedronSanity

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : SimplicialComplex ℝ E}

/-- The cone on the edges of the tetrahedron has its centre. -/
theorem zero_mem_vertexCone : (0 : Fin 3 → ℝ) ∈ vertexCone := by
  simp only [vertexCone, mem_iUnion]
  exact ⟨0, 1, by decide, subset_convexHull ℝ _ (mem_insert _ _)⟩

/-- A finite complex over a simple polyhedron without boundary is one over a simple spine. -/
theorem isSimpleSpine_space (hL : L.faces.Finite) (hX : IsClosedPLSimplePolyhedron L.space) :
    IsSimpleSpine L.space := by
  refine ⟨hX.1.to_subtype, isCompact_iff_compactSpace.1 (isCompact_space_of_finite_faces hL),
    inferInstance, fun x ↦ ?_⟩
  rcases hX.2.2 x x.2 with h | h | h
  exacts [.inl (isSpinePointOfKind_of_isPLPointOfKind (by simp [disc]) x.2 h),
    .inr (.inl (isSpinePointOfKind_of_isPLPointOfKind (mem_tripleLine_iff.2 ⟨by simp, by simp⟩) x.2 h)),
    .inr (.inr (isSpinePointOfKind_of_isPLPointOfKind zero_mem_vertexCone x.2 h))]

variable [DecidableEq E] [FiniteDimensional ℝ E]

/-- The complex of a simple polyhedron without boundary is a spine complex. -/
theorem isSpineComplex (hL : L.faces.Finite) (hX : IsClosedPLSimplePolyhedron L.space) :
    IsSpineComplex L :=
  isSpineComplex_of_isSimpleSpine hL (isSimpleSpine_space hL hX)

/-- The disc points are the points off the edges in three triangles. -/
theorem discPoints_eq (hL : L.faces.Finite) (hX : IsClosedPLSimplePolyhedron L.space) :
    discPoints L.space = L.space \ singularSet hL := by
  have hspine := isSimpleSpine_space hL hX
  have : T2Space L.space := hspine.2.2.1
  ext x
  constructor
  · rintro ⟨hx, hd⟩
    have hd' := isSpinePointOfKind_of_isPLPointOfKind (by simp [disc]) hx hd
    refine ⟨hx, fun hs ↦ ?_⟩
    rcases (mem_spineSingularSet_iff hL hspine ⟨x, hx⟩).2 hs with h | h
    exacts [not_disc_of_tripleLine h hd', not_disc_of_vertexCone h hd']
  · rintro ⟨hx, hns⟩
    refine ⟨hx, ?_⟩
    rcases hX.2.2 x hx with h | h | h
    · exact h
    · exact absurd ((mem_spineSingularSet_iff hL hspine ⟨x, hx⟩).1
        (.inl (isSpinePointOfKind_of_isPLPointOfKind (mem_tripleLine_iff.2 ⟨by simp, by simp⟩) hx h))) hns
    · exact absurd ((mem_spineSingularSet_iff hL hspine ⟨x, hx⟩).1
        (.inr (isSpinePointOfKind_of_isPLPointOfKind zero_mem_vertexCone hx h))) hns

/-- The sheet of a triangle at a point of a region, cut open, is a cut-open surface of it. -/
theorem isCutSurface_sheetSurface (hL : L.faces.Finite)
    (hX : IsClosedPLSimplePolyhedron L.space) {x : E} (hx : x ∈ discPoints L.space)
    {t₀ : Finset E} (ht₀ : t₀ ∈ L.faces) (h3 : t₀.card = 3)
    (hxt : x ∈ convexHull ℝ (t₀ : Set E)) :
    IsCutSurface L.space (regionAt L.space x) (sheetSurface (isSpineComplex hL hX) t₀)
      (sheetProj (isSpineComplex hL hX) t₀) := by
  classical
  set hS := isSpineComplex hL hX
  have hdisc := discPoints_eq hL hX
  have hreg : regionAt L.space x =
      ⋃ u ∈ sheet hS t₀, convexHull ℝ (u : Set E) \ singularSet hS.finite := by
    show connectedComponentIn (discPoints L.space) x = _
    rw [hdisc]
    exact connectedComponentIn_diff_singularSet hS ht₀ h3 ⟨hxt, (hdisc ▸ hx).2⟩
  have hproj : ∀ y ∈ (sheetSurface hS t₀).space, ∃ t ∈ sheet hS t₀,
      sheetProj hS t₀ y ∈ convexHull ℝ (t : Set E) := fun y hy ↦ by
    obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy
    obtain ⟨t, ht, u, hu, -, rfl⟩ := mem_sheetSurface.1 hs
    exact ⟨t, ht, convexHull_mono (Finset.coe_subset.2 hu) (eq_vertexMap_of_mem ht hu hys).1⟩
  refine ⟨isCombinatorialManifoldWithBoundary_sheetSurface,
    isPLMap_of_linear finite_sheetSurface _ fun _ ↦ rfl, fun y hy ↦ ?_,
    ⟨fun y hy ↦ ?_, injOn_sheetProj_diff_boundary, fun z hz ↦ ?_⟩, fun y hy ↦ ?_⟩
  · obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace _ hy
    obtain ⟨t, ht, u, hu, hne, rfl⟩ := mem_sheetSurface.1 hs
    obtain ⟨v, hv⟩ := hne
    obtain ⟨U, hU, hyU, hstar⟩ := exists_star_nhds finite_sheetSurface hs hys
    refine ⟨(sheetSurface hS t₀).space ∩ U,
      Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hyU)),
      (injOn_sheetProj_star ht (hu hv)).mono fun p hp ↦ ?_⟩
    obtain ⟨r, hr, hsub, hpr⟩ := hstar p hp
    exact ⟨r, hr, hsub (Finset.mem_image_of_mem _ hv), openFace_subset_convexHull r hpr⟩
  · obtain ⟨t, ht, hyt⟩ := hproj y hy.1
    rw [hreg]
    exact mem_biUnion ht ⟨hyt, fun h ↦ hy.2 ((mem_boundary_sheetSurface_iff hy.1).2 h)⟩
  · rw [hreg] at hz
    obtain ⟨t, ht, hzt, hns⟩ := mem_iUnion₂.1 hz
    have hne : t.Nonempty := L.nonempty_of_mem_faces (mem_sheet.1 ht).1.1
    obtain ⟨hmem, hp⟩ := vertexMap_mem ht subset_rfl hne hzt
    have hspace := mem_space_iff.2 ⟨_, mem_sheetSurface.2 ⟨t, ht, t, subset_rfl, hne, rfl⟩, hmem⟩
    exact ⟨_, ⟨hspace, fun hb ↦
      hns (hp ▸ (mem_boundary_sheetSurface_iff hspace).1 hb)⟩, hp⟩
  · have hyC : y ∈ (sheetSurface hS t₀).space := IsCutSurface.boundary_subset hy
    obtain ⟨t, ht, hyt⟩ := hproj y hyC
    exact ⟨L.convexHull_subset_space (mem_sheet.1 ht).1.1 hyt,
      fun h ↦ (hdisc ▸ h).2 ((mem_boundary_sheetSurface_iff hyC).1 hy)⟩

end HandleCalculus.LineField

end
