/-
The surface made of the triangles of a sheet, separated along the singular set.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.EndsMatch
import Canon.Lemmas.HandleCalculus.LineField.Proofs.Sheets
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion

/-!
# The complex of a sheet cut open

A corner of a sheet is a vertex of one of its triangles together with the arc of the link on
which the triangle lies.  The complex on the corners, realised on coordinate vectors, is the
sheet cut open along the singular set; it is carried linearly back into the polyhedron.

## Main definitions and results

* `HandleCalculus.LineField.sheetSurface`, `HandleCalculus.LineField.sheetProj`: the surface and
  its map.
* `HandleCalculus.LineField.lift_eq_of_arcLinked`: the copies of triangles at one corner agree.
* `HandleCalculus.LineField.eq_of_sheetProj_eq`: two copies with one corner meet only in common
  faces.
-/

noncomputable section

open Set Topology Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Relation

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {L : SimplicialComplex ℝ E} (hS : IsSpineComplex L) (t₀ : Finset E) {t t' u : Finset E}
  {v x : E}

/-- The edges of a link on one arc with an edge. -/
def linkArc (v : E) (e : Finset E) : Finset (Finset E) := by
  classical exact (linkEdges hS.finite v).filter (ArcLinked (linkEdges hS.finite v) e)

/-- A vertex of a triangle with the arc of its link that the triangle is on. -/
def corner (t : Finset E) (v : E) : E × Finset (Finset E) :=
  (v, linkArc hS v (t.erase v))

/-- The corners of the triangles of a sheet. -/
def sheetCorners : Finset (E × Finset (Finset E)) := by
  classical exact (sheet hS t₀).biUnion fun t ↦ t.image (corner hS t)

/-- The space spanned by the corners of a sheet. -/
abbrev SheetSpace : Type :=
  Fin (sheetCorners hS t₀).card → ℝ

/-- The coordinate vector of a corner. -/
def cornerPoint (c : E × Finset (Finset E)) : SheetSpace hS t₀ := by
  classical exact if h : c ∈ sheetCorners hS t₀ then
    Pi.single ((sheetCorners hS t₀).equivFin ⟨c, h⟩) 1 else 0

/-- The copy of a vertex in the copy of a triangle. -/
def cornerLift (t : Finset E) (v : E) : SheetSpace hS t₀ :=
  cornerPoint hS t₀ (corner hS t v)

/-- The linear map taking each corner to its vertex. -/
def sheetProj : SheetSpace hS t₀ →ₗ[ℝ] E :=
  ∑ i, (LinearMap.proj i : SheetSpace hS t₀ →ₗ[ℝ] ℝ).smulRight
    (((sheetCorners hS t₀).equivFin.symm i).1.1)

/-- The sets of copies of vertices of single triangles of a sheet. -/
def sheetFaces : PreAbstractSimplicialComplex (SheetSpace hS t₀) where
  faces := {s | s.Nonempty ∧ ∃ t ∈ sheet hS t₀, s ⊆ t.image (cornerLift hS t₀ t)}
  isRelLowerSet_faces := fun _ hs ↦ ⟨hs.1, fun _ hus hu ↦
    ⟨hu, hs.2.imp fun _ ⟨ht, hst⟩ ↦ ⟨ht, hus.trans hst⟩⟩⟩

/-- The copies of the vertices are affinely independent. -/
theorem affineIndependent_sheetFaces :
    AffineIndependent ℝ (Subtype.val :
      (⋃ s ∈ (sheetFaces hS t₀).faces, (s : Set (SheetSpace hS t₀))) → SheetSpace hS t₀) := by
  classical
  have h := (Pi.basisFun ℝ (Fin (sheetCorners hS t₀).card)).linearIndependent.affineIndependent
  refine h.range.mono (iUnion₂_subset ?_)
  rintro s ⟨-, t, ht, hst⟩ y hy
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hst hy)
  have hmem : corner hS t v ∈ sheetCorners hS t₀ := by
    simp only [sheetCorners, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨t, ht, v, hv, rfl⟩
  refine ⟨(sheetCorners hS t₀).equivFin ⟨_, hmem⟩, ?_⟩
  simp [cornerLift, cornerPoint, hmem]

/-- The sheet cut open along the singular set. -/
def sheetSurface : SimplicialComplex ℝ (SheetSpace hS t₀) :=
  ofAffineIndependent (sheetFaces hS t₀) (affineIndependent_sheetFaces hS t₀)

variable {hS t₀}

/-- Membership in an arc. -/
theorem mem_linkArc {e f : Finset E} :
    f ∈ linkArc hS v e ↔ f ∈ linkEdges hS.finite v ∧ ArcLinked (linkEdges hS.finite v) e f := by
  simp [linkArc]

/-- Triangles at a vertex have one corner exactly when they lie on one arc. -/
theorem corner_eq_iff (ht' : t' ∈ L.faces) (h3' : t'.card = 3) (hv' : v ∈ t') :
    corner hS t v = corner hS t' v ↔
      ArcLinked (linkEdges hS.finite v) (t.erase v) (t'.erase v) := by
  refine ⟨fun h ↦ ?_, fun h ↦ Prod.ext rfl (Finset.ext fun g ↦ ?_)⟩
  · have : t'.erase v ∈ linkArc hS v (t'.erase v) :=
      mem_linkArc.2 ⟨erase_mem_linkEdges _ ht' h3' hv', .refl⟩
    rw [← show linkArc hS v (t.erase v) = linkArc hS v (t'.erase v) from (Prod.ext_iff.1 h).2]
      at this
    exact (mem_linkArc.1 this).2
  · show g ∈ linkArc hS v _ ↔ g ∈ linkArc hS v _
    rw [mem_linkArc, mem_linkArc]
    exact and_congr_right fun _ ↦ ⟨fun hg ↦ (ArcLinked.symm h).trans hg, fun hg ↦ h.trans hg⟩

/-- Corners of triangles of the sheet are corners of the sheet. -/
theorem corner_mem (ht : t ∈ sheet hS t₀) (hv : v ∈ t) : corner hS t v ∈ sheetCorners hS t₀ := by
  simp only [sheetCorners, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨t, ht, v, hv, rfl⟩

/-- A copy of a vertex goes to the vertex. -/
theorem sheetProj_cornerLift (ht : t ∈ sheet hS t₀) (hv : v ∈ t) :
    sheetProj hS t₀ (cornerLift hS t₀ t v) = v := by
  classical
  rw [cornerLift, cornerPoint, dif_pos (corner_mem ht hv)]
  simp [sheetProj, Pi.single_apply, corner]

/-- Copies of vertices are equal exactly when the corners are. -/
theorem cornerLift_eq_iff (ht : t ∈ sheet hS t₀) (hv : v ∈ t) (ht' : t' ∈ sheet hS t₀)
    (hx : x ∈ t') :
    cornerLift hS t₀ t v = cornerLift hS t₀ t' x ↔ corner hS t v = corner hS t' x := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [cornerLift, cornerLift, h]⟩
  simp only [cornerLift, cornerPoint, dif_pos (corner_mem ht hv), dif_pos (corner_mem ht' hx)] at h
  have h' := congrFun h ((sheetCorners hS t₀).equivFin ⟨_, corner_mem ht hv⟩)
  simpa [Pi.single_apply, Subtype.ext_iff] using h'

/-- A triangle keeps its vertices apart in its copy. -/
theorem injOn_cornerLift (ht : t ∈ sheet hS t₀) : InjOn (cornerLift hS t₀ t) t :=
  fun v hv x hx h ↦ by rw [← sheetProj_cornerLift ht hv, h, sheetProj_cornerLift ht hx]

/-- The vertices of a copy go back to the vertices of the triangle. -/
theorem image_sheetProj_image (ht : t ∈ sheet hS t₀) (hu : u ⊆ t) :
    (u.image (cornerLift hS t₀ t)).image (sheetProj hS t₀) = u := by
  rw [Finset.image_image]
  exact (Finset.image_congr fun v hv ↦ sheetProj_cornerLift ht (hu hv)).trans Finset.image_id

/-- The faces are the copies of the faces of the triangles. -/
theorem mem_sheetSurface {s : Finset (SheetSpace hS t₀)} :
    s ∈ (sheetSurface hS t₀).faces ↔
      ∃ t ∈ sheet hS t₀, ∃ u ⊆ t, u.Nonempty ∧ u.image (cornerLift hS t₀ t) = s := by
  show s ∈ (sheetFaces hS t₀).faces ↔ _
  constructor
  · rintro ⟨hne, t, ht, hst⟩
    obtain ⟨u, hu, rfl⟩ := Finset.subset_image_iff.1 hst
    exact ⟨t, ht, u, hu, Finset.image_nonempty.1 hne, rfl⟩
  · rintro ⟨t, ht, u, hu, hne, rfl⟩
    exact ⟨hne.image _, t, ht, Finset.image_subset_image hu⟩

/-- The surface is finite. -/
theorem finite_sheetSurface : (sheetSurface hS t₀).faces.Finite := by
  classical
  refine ((sheet hS t₀).biUnion fun t ↦ (t.image (cornerLift hS t₀ t)).powerset).finite_toSet.subset
    fun s hs ↦ ?_
  obtain ⟨t, ht, u, hu, -, rfl⟩ := mem_sheetSurface.1 hs
  exact Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_powerset.2 (Finset.image_subset_image hu)⟩

/-- Two triangles of a sheet on one arc at a vertex have one corner at each common point. -/
theorem lift_eq_of_arcLinked (ht : t ∈ L.faces) (h3 : t.card = 3) (ht' : t' ∈ L.faces)
    (h3' : t'.card = 3) (hv : v ∈ t) (hv' : v ∈ t')
    (h : ArcLinked (linkEdges hS.finite v) (t.erase v) (t'.erase v)) (hx : x ∈ t) (hx' : x ∈ t') :
    cornerLift hS t₀ t x = cornerLift hS t₀ t' x := by
  suffices corner hS t x = corner hS t' x by rw [cornerLift, cornerLift, this]
  by_cases hxv : x = v
  · subst hxv
    exact (corner_eq_iff ht' h3' hv').2 h
  by_cases htt : t = t'
  · rw [htt]
  obtain ⟨n, hn⟩ := hS.link v (L.down_closed ht (Finset.singleton_subset_iff.2 hv)
    (Finset.singleton_nonempty v))
  have he := erase_mem_linkEdges hS.finite ht h3 hv
  have hxe : x ∈ t.erase v := Finset.mem_erase.2 ⟨hxv, hx⟩
  have hd : ((linkEdges hS.finite v).filter (x ∈ ·)).card = 2 := by
    refine degree_eq_two_of_notMem_branch he hxe fun hb ↦ htt ?_
    have hn0 : n ≠ 0 := fun h0 ↦ by
      have := Finset.card_pos.2 ⟨x, hb⟩
      rw [hn.card_branch, h0] at this
      omega
    rw [← Finset.insert_erase hv, ← Finset.insert_erase hv',
      hn.eq_of_linked_at hn0 hb he hxe (Finset.mem_erase.2 ⟨hxv, hx'⟩) h]
  rw [card_filter_linkEdges hS.finite hxv, Finset.pair_comm] at hd
  refine (corner_eq_iff ht' h3' hx').2 (arcLinked_of_card_two hS ?_ ?_ (Ne.symm hxv) hd) <;>
    exact (mem_trianglesAt _).2 ⟨⟨by assumption, by assumption⟩,
      Finset.insert_subset (by assumption) (Finset.singleton_subset_iff.2 (by assumption))⟩

/-- A point of a copy of a face is read off its image by coordinates. -/
theorem eq_vertexMap_of_mem [FiniteDimensional ℝ E] (ht : t ∈ sheet hS t₀) (hu : u ⊆ t)
    {y : SheetSpace hS t₀}
    (hy : y ∈ convexHull ℝ (↑(u.image (cornerLift hS t₀ t)) : Set (SheetSpace hS t₀))) :
    sheetProj hS t₀ y ∈ convexHull ℝ (u : Set E) ∧
      y = vertexMap L (cornerLift hS t₀ t) (sheetProj hS t₀ y) := by
  obtain ⟨htf, -⟩ := (mem_sheet.1 ht).1
  obtain ⟨g, hg⟩ := exists_affine_interpolation (L.indep htf) (cornerLift hS t₀ t)
  have himg : (↑(u.image (cornerLift hS t₀ t)) : Set (SheetSpace hS t₀)) = g '' u := by
    rw [Finset.coe_image]
    exact image_congr fun v hv ↦ (hg v (hu hv)).symm
  rw [himg] at hy
  rw [show (g '' (u : Set E)) = (g : E →ᵃ[ℝ] SheetSpace hS t₀) '' u from rfl,
    ← AffineMap.image_convexHull] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have hzt := convexHull_mono (Finset.coe_subset.2 hu) hz
  have hval : (g : E →ᵃ[ℝ] SheetSpace hS t₀) z = vertexMap L (cornerLift hS t₀ t) z :=
    (vertexMap_eq_affine htf hzt hg).symm
  have hproj : sheetProj hS t₀ (vertexMap L (cornerLift hS t₀ t) z) = z := by
    rw [vertexMap_eq_sum htf hzt, map_sum]
    conv_rhs => rw [← (bary_spec htf hzt).2.2.2]
    exact Finset.sum_congr rfl fun v hv ↦ by rw [map_smul, sheetProj_cornerLift ht hv]
  rw [hval, hproj]
  exact ⟨hz, rfl⟩

/-- The copy of a point of a face of a triangle. -/
theorem vertexMap_mem (ht : t ∈ sheet hS t₀) (hu : u ⊆ t) (hne : u.Nonempty) {z : E}
    (hz : z ∈ convexHull ℝ (u : Set E)) :
    vertexMap L (cornerLift hS t₀ t) z ∈
        convexHull ℝ (↑(u.image (cornerLift hS t₀ t)) : Set (SheetSpace hS t₀)) ∧
      sheetProj hS t₀ (vertexMap L (cornerLift hS t₀ t) z) = z := by
  have huf := L.down_closed (mem_sheet.1 ht).1.1 hu hne
  obtain ⟨h0, -, h1, hs⟩ := bary_spec huf hz
  rw [vertexMap_eq_sum huf hz]
  refine ⟨(convex_convexHull ℝ _).sum_mem (fun v _ ↦ h0 v) h1 fun v hv ↦
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv)), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← hs]
  exact Finset.sum_congr rfl fun v hv ↦ by rw [map_smul, sheetProj_cornerLift ht (hu hv)]

/-- Copies that agree on the common face of two triangles have equal points over each point. -/
theorem eq_of_sheetProj_eq [FiniteDimensional ℝ E] (ht : t ∈ sheet hS t₀)
    (ht' : t' ∈ sheet hS t₀) {s s' : Finset E} (hs : s ⊆ t) (hs' : s' ⊆ t')
    (h : ∀ x ∈ s ∩ s', cornerLift hS t₀ t x = cornerLift hS t₀ t' x) {y y' : SheetSpace hS t₀}
    (hy : y ∈ convexHull ℝ (↑(s.image (cornerLift hS t₀ t)) : Set (SheetSpace hS t₀)))
    (hy' : y' ∈ convexHull ℝ (↑(s'.image (cornerLift hS t₀ t')) : Set (SheetSpace hS t₀)))
    (he : sheetProj hS t₀ y = sheetProj hS t₀ y') : y = y' := by
  obtain ⟨hz, ey⟩ := eq_vertexMap_of_mem ht hs hy
  obtain ⟨hz', ey'⟩ := eq_vertexMap_of_mem ht' hs' hy'
  rw [← he] at hz' ey'
  have hne : s.Nonempty := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, hz⟩)
  have hne' : s'.Nonempty := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, hz'⟩)
  have hzi := L.inter_subset_convexHull (L.down_closed (mem_sheet.1 ht).1.1 hs hne)
    (L.down_closed (mem_sheet.1 ht').1.1 hs' hne') ⟨hz, hz'⟩
  rw [← Finset.coe_inter] at hzi
  have huf : s ∩ s' ∈ L.faces := L.down_closed (mem_sheet.1 ht).1.1
    (Finset.inter_subset_left.trans hs)
    (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, hzi⟩))
  rw [ey, ey', vertexMap_eq_sum huf hzi, vertexMap_eq_sum huf hzi]
  exact Finset.sum_congr rfl fun x hx ↦ by rw [h x hx]

end HandleCalculus.LineField

end
