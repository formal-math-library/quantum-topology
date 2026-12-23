/-
Cones over closed surfaces: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SurfaceStar
import Canon.Lemmas.Links2.Proofs.PiecewiseLinear.ClosedSurface
import Canon.Lemmas.Links2.Proofs.TriangleSurface.DualGraph
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.LinkChart
import Canon.Published2.ConeOverSurface
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Cones over closed surfaces

The proofs describe a cone over a closed surface by its base triangles, and they also list the
consequence that the cone is a three-manifold off its apex. The official notion asks that the
deletion of the apex is a connected closed combinatorial surface. The two notions agree.

## Main results

* `Published2.Links.PiecewiseLinear.baseSet_eq_space_deletion`: the base.
* `Published2.Links.PiecewiseLinear.isConeOnSurface_iff`: the cones.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.TriangleSurface Topology

namespace Published2.Links.PiecewiseLinear

section Charts

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A complex of tetrahedra has a chart at the points of the open star of a vertex whose link is a
disc. -/
theorem exists_isPLChartOn_of_isDisc [FiniteDimensional ℝ E] [DecidableEq E]
    {K : SimplicialComplex ℝ E} {v : E} (hK : K.faces.Finite)
    (htop : ∀ s ∈ K.faces, ∃ q ∈ topFaces hK 3, s ⊆ q) (hD : IsDisc (linkTriangles hK v)) :
    ∃ U f, IsPLChartOn 3 K.space U f ∧ ∀ s ∈ K.faces, v ∈ s → openFace s ⊆ U := by
  have hfaces : ∀ q ∈ linkTriangles hK v, q ∈ K.faces := fun q hq => by
    obtain ⟨-, h, h3⟩ := (mem_linkTriangles hK).1 hq
    exact K.down_closed h (Finset.subset_insert v q) (Finset.card_pos.1 (by omega))
  obtain ⟨φ, hφ, -⟩ := exists_bijOn_hemisphere hD hfaces
  obtain ⟨q, hq⟩ := hD.connected.1
  obtain ⟨p, hp⟩ := K.nonempty_of_mem_faces (hfaces q hq)
  exact exists_isPLChartOn_star hK htop (P := fun y => 0 ≤ y 0) 0 le_rfl
    (fun _ _ hs => mul_nonneg_iff_of_pos_left hs) (fun y _ => by rw [add_zero]) hφ
    ⟨p, mem_biUnion hq (subset_convexHull ℝ _ hp)⟩

/-- The triangles opposite a vertex of an image are the images of those of the complex. -/
theorem linkTriangles_imageOfInjOn [DecidableEq E] [DecidableEq F] {L : SimplicialComplex ℝ E}
    (hL : L.faces.Finite) (J : E →ₗ[ℝ] F) (hJ : Function.Injective J) (w : E) :
    linkTriangles (finite_faces_imageOfInjOn L J hJ.injOn hL) (J w) =
      (linkTriangles hL w).image (Finset.image J) := by
  ext q
  simp only [linkTriangles, topFaces_imageOfInjOn hL J hJ, Finset.mem_image, Finset.mem_filter,
    exists_exists_and_eq_and]
  constructor
  · rintro ⟨_, ⟨⟨t, ht, rfl⟩, hw⟩, rfl⟩
    exact ⟨t, ⟨ht, hJ.mem_finset_image.1 hw⟩, Finset.image_erase hJ t w⟩
  · rintro ⟨t, ⟨ht, hw⟩, rfl⟩
    exact ⟨_, ⟨⟨t, ht, rfl⟩, Finset.mem_image_of_mem J hw⟩, (Finset.image_erase hJ t w).symm⟩

/-- A chart of a subset of a subspace of finite dimension gives one in the whole space. -/
theorem exists_isPLChartOn_image {n : ℕ} [NeZero n] {S : Submodule ℝ E} [FiniteDimensional ℝ S]
    {X U : Set S} {f : S → Fin n → ℝ} (hf : IsPLChartOn n X U f) :
    ∃ U' f', IsPLChartOn n (Subtype.val '' X : Set E) U' f' ∧ ∀ x ∈ U, (x : E) ∈ U' := by
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  have hX : Subtype.val '' X ∩ π ⁻¹' U = Subtype.val '' (X ∩ U) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hU⟩
      exact ⟨y, ⟨hy, hπ y ▸ hU⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hU⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, (mem_of_eq_of_mem (hπ y) hU : π y ∈ U)⟩
  refine ⟨π ⁻¹' U, f ∘ π, ⟨hf.isOpen.preimage π.continuous, ?_, ?_, ?_⟩, fun x hx => ?_⟩
  · rw [hX]
    refine hf.isPiecewiseAffineOn.comp
      (isPiecewiseAffineOn_continuousAffineMap π.toContinuousAffineMap _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact mem_of_eq_of_mem (hπ y) hy
  · let g : ↥(Subtype.val '' X ∩ π ⁻¹' U) → ↥(X ∩ U) := fun x => ⟨π x, by
      obtain ⟨y, hy, h⟩ := hX.subset x.2
      rw [← h, hπ]
      exact hy⟩
    have hg : (fun y : ↥(X ∩ U) => ((y : S) : E)) ∘ g = Subtype.val := funext fun x => by
      obtain ⟨y, -, h⟩ := hX.subset x.2
      change ((π x : S) : E) = x
      rw [← h, hπ]
    exact hf.isEmbedding.comp (IsEmbedding.of_comp
      ((π.continuous.comp continuous_subtype_val).subtype_mk _)
      (continuous_subtype_val.comp continuous_subtype_val) (hg ▸ IsEmbedding.subtypeVal))
  · obtain ⟨W, hW, h⟩ := hf.exists_isOpen
    refine ⟨W, hW, ?_⟩
    rw [hX, ← h, image_image]
    exact image_congr fun y _ => congrArg f (hπ y)
  · exact (mem_of_eq_of_mem (hπ x) hx : π x ∈ U)

end Charts

section Cone

open SimplicialDeletion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E} {v w : E}

/-- **The base of a cone.** For every complex `K` in a normed space and every point `v`, the set
that the proofs call the base opposite `v` is the polyhedron of the deletion of `v`. -/
theorem baseSet_eq_space_deletion (K : SimplicialComplex ℝ E) (v : E) :
    Canon.Ends.baseSet K v = (deletion K v).space :=
  rfl

variable [DecidableEq E]

omit [DecidableEq E] in
/-- The base triangles of the proofs are the triangles of the deletion of the apex. -/
theorem mem_baseTriangles (hK : K.faces.Finite) {t : Finset E} :
    t ∈ baseTriangles K v hK ↔ t ∈ (deletion K v).faces ∧ t.card = 3 := by
  simp [baseTriangles, deletion, Published3.SimplicialComplex.deletion, and_assoc]

omit [DecidableEq E] in
/-- The simplices of dimension two of the deletion of the apex are the base triangles. -/
theorem topFaces_deletion (hK : K.faces.Finite) (hB : (deletion K v).faces.Finite) :
    topFaces hB 2 = baseTriangles K v hK :=
  Finset.ext fun _ => (mem_topFaces hB).trans (mem_baseTriangles hK).symm

/-- In the cone over a surface the link of a vertex of the surface is a disc. -/
theorem isDisc_linkTriangles (hK : K.faces.Finite) (hins : ∀ s ∈ K.faces, insert v s ∈ K.faces)
    (hcard : ∀ s ∈ (deletion K v).faces, s.card ≤ 3) (hS : IsSurface (baseTriangles K v hK))
    (hwv : w ≠ v) (hw : w ∈ vertices (baseTriangles K v hK)) : IsDisc (linkTriangles hK w) := by
  let σ := Equiv.swap v w
  have key {t : Finset E} (hv : v ∉ t) (hw : w ∈ t) : t.image σ = insert v (t.erase w) := by
    conv_lhs => rw [← Finset.insert_erase hw]
    rw [Finset.image_insert, Equiv.swap_apply_right]
    refine congrArg _ ((Finset.image_congr fun x hx => ?_).trans Finset.image_id)
    obtain ⟨hxw, hx⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hx)
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hv (h ▸ hx)) hxw
  have hσ : linkTriangles hK w =
      ((baseTriangles K v hK).filter (w ∈ ·)).image (Finset.image σ) := by
    ext q
    rw [mem_linkTriangles, Finset.mem_image]
    simp only [Finset.mem_filter, mem_baseTriangles]
    constructor
    · rintro ⟨hwq, hq, h3⟩
      have hvq : v ∈ q := by
        by_contra hvq
        have := hcard (insert w q) ⟨hq, by simp [hwv.symm, hvq]⟩
        rw [Finset.card_insert_of_notMem hwq] at this
        omega
      have hwq' : w ∉ q.erase v := fun h => hwq (Finset.mem_of_mem_erase h)
      have hvt : v ∉ insert w (q.erase v) := by simp [hwv.symm]
      refine ⟨insert w (q.erase v), ⟨⟨⟨K.down_closed hq (Finset.insert_subset_insert w
        (Finset.erase_subset v q)) (Finset.insert_nonempty _ _), hvt⟩, ?_⟩,
        Finset.mem_insert_self _ _⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hwq', Finset.card_erase_of_mem hvq, h3]
      · rw [key hvt (Finset.mem_insert_self _ _), Finset.erase_insert hwq',
          Finset.insert_erase hvq]
    · rintro ⟨t, ⟨⟨⟨ht, hvt⟩, h3⟩, hwt⟩, rfl⟩
      rw [key hvt hwt]
      refine ⟨by simp [hwv], ?_, ?_⟩
      · rw [Finset.insert_comm, Finset.insert_erase hwt]
        exact hins t ht
      · rw [Finset.card_insert_of_notMem fun h => hvt (Finset.mem_of_mem_erase h),
          Finset.card_erase_of_mem hwt, h3]
  rw [hσ, TriangleSurface.isDisc_image_iff σ.injective.injOn]
  exact hS.isDisc_star hw

/-- The cone over a surface has a chart at every point but its apex. -/
theorem exists_isPLChartOn_cone (hK : K.faces.Finite) (hins : ∀ s ∈ K.faces, insert v s ∈ K.faces)
    (hbase : ∀ s ∈ (deletion K v).faces, ∃ t ∈ baseTriangles K v hK, s ⊆ t)
    (hne : (baseTriangles K v hK).Nonempty) (hS : IsSurface (baseTriangles K v hK)) {x : E}
    (hx : x ∈ K.space) (hxv : x ≠ v) : ∃ U f, IsPLChartOn 3 K.space U f ∧ x ∈ U := by
  have htop : ∀ s ∈ K.faces, ∃ q ∈ topFaces hK 3, s ⊆ q := fun s hs => by
    obtain ⟨t, ht, hst⟩ : ∃ t ∈ baseTriangles K v hK, s.erase v ⊆ t := by
      rcases (s.erase v).eq_empty_or_nonempty with h | h
      · exact hne.imp fun t ht => ⟨ht, h ▸ Finset.empty_subset t⟩
      · exact hbase _ ⟨K.down_closed hs (Finset.erase_subset v s) h, Finset.notMem_erase v s⟩
    obtain ⟨⟨htK, hvt⟩, h3⟩ := (mem_baseTriangles hK).1 ht
    exact ⟨insert v t, (mem_topFaces hK).2 ⟨hins t htK, by
      rw [Finset.card_insert_of_notMem hvt, h3]⟩, Finset.subset_insert_iff.2 hst⟩
  have hcard : ∀ s ∈ (deletion K v).faces, s.card ≤ 3 := fun s hs => by
    obtain ⟨t, ht, hst⟩ := hbase s hs
    exact (Finset.card_le_card hst).trans_eq ((mem_baseTriangles hK).1 ht).2
  have hD {w : E} (hw : {w} ∈ K.faces) (hwv : w ≠ v) : IsDisc (linkTriangles hK w) := by
    obtain ⟨t, ht, hwt⟩ := hbase {w} ⟨hw, by simpa using hwv.symm⟩
    exact isDisc_linkTriangles hK hins hcard hS hwv
      (mem_vertices.2 ⟨t, ht, Finset.singleton_subset_iff.1 hwt⟩)
  clear hbase hS hcard hins hne
  obtain ⟨S, _, L, hL, rfl⟩ := exists_imageOfInjOn_subtype hK
  have hJ := S.subtype_injective
  rw [space_imageOfInjOn] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace L hy
  obtain ⟨w, hws, hwv⟩ : ∃ w ∈ s, S.subtype w ≠ v := by
    by_contra! h
    obtain ⟨a, ha⟩ := L.nonempty_of_mem_faces hs
    have hsa : s = {a} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => hJ ((h b hb).trans (h a ha).symm)⟩
    rw [hsa, openFace_singleton] at hys
    exact hxv (by rw [mem_singleton_iff.1 hys, h a ha])
  have hwL : {w} ∈ L.faces :=
    L.down_closed hs (Finset.singleton_subset_iff.2 hws) (Finset.singleton_nonempty w)
  have hDw := hD ⟨{w}, hwL, Finset.image_singleton _ _⟩ hwv
  rw [linkTriangles_imageOfInjOn hL _ hJ, TriangleSurface.isDisc_image_iff hJ.injOn] at hDw
  obtain ⟨U, f, hf, hU⟩ := exists_isPLChartOn_of_isDisc hL (fun t ht => by
    obtain ⟨_, hq', htq⟩ := htop _ ⟨t, ht, rfl⟩
    rw [topFaces_imageOfInjOn hL _ hJ] at hq'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
    exact ⟨q, hq, (Finset.image_subset_image_iff hJ).1 htq⟩) hDw
  obtain ⟨U', f', hf', hUU⟩ := exists_isPLChartOn_image hf
  exact ⟨U', f', hf', hUU y (hU s hs hws hys)⟩

/-- **Cones over surfaces.** A complex `K` in a normed space is a cone from the vertex `v` over a
surface, in the sense of the proofs, exactly when it is a cone over a closed surface with apex `v`.
The proofs also ask that `K` without `v` is a three-manifold; this holds for every such cone. -/
theorem isConeOnSurface_iff : IsConeOnSurface K v ↔ IsConeOverSurface K v := by
  have hcomplex {hK : K.faces.Finite}
      (hbase : ∀ s ∈ K.faces, v ∉ s → ∃ t ∈ baseTriangles K v hK, s ⊆ t) :
      (deletion K v).toPreAbstractSimplicialComplex =
        TriangleSurface.complex (baseTriangles K v hK) := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨fun hs => ?_, ?_⟩)
    · exact ⟨K.nonempty_of_mem_faces hs.1, hbase s hs.1 hs.2⟩
    · rintro ⟨hs, t, ht, hst⟩
      exact (deletion K v).down_closed ((mem_baseTriangles hK).1 ht).1 hst hs
  constructor
  · intro h
    have hB : (deletion K v).faces.Finite := h.finite.subset fun s hs => hs.1
    have h2 := isCombinatorialManifold_two_iff hB
    rw [topFaces_deletion h.finite hB] at h2
    refine ⟨fun s hs => h.insert_mem s hs.1,
      h2.2 ⟨fun s hs => h.exists_triangle s hs.1 hs.2, h.isSurface, h.boundary_eq⟩, ?_⟩
    rw [hcomplex h.exists_triangle]
    exact (TriangleSurface.isConnected_iff h.isSurface.card_eq).1 h.isConnected
  · intro h
    have hB := h.isCombinatorialManifold.1
    have hne : (deletion K v).faces.Nonempty :=
      let ⟨s⟩ := h.isStronglyConnected.nonempty
      ⟨s, s.2.1⟩
    have hins : ∀ s ∈ K.faces, insert v s ∈ K.faces := fun s hs => by
      by_cases hv : v ∈ s
      · rwa [Finset.insert_eq_of_mem hv]
      · exact h.insert_mem s ⟨hs, hv⟩
    have hK : K.faces.Finite := by
      refine ((hB.insert ∅).image (insert v) |>.union hB).subset fun s hs => ?_
      by_cases hv : v ∈ s
      · refine Or.inl ⟨s.erase v, ?_, Finset.insert_erase hv⟩
        rcases (s.erase v).eq_empty_or_nonempty with h0 | h0
        · exact Or.inl h0
        · exact Or.inr ⟨K.down_closed hs (Finset.erase_subset v s) h0, Finset.notMem_erase v s⟩
      · exact Or.inr ⟨hs, hv⟩
    obtain ⟨hbase, hS, h0⟩ := (isCombinatorialManifold_two_iff hB).1 h.isCombinatorialManifold
    rw [topFaces_deletion hK hB] at hbase hS h0
    have hne' : (baseTriangles K v hK).Nonempty :=
      let ⟨s, hs⟩ := hne
      let ⟨t, ht, _⟩ := hbase s hs
      ⟨t, ht⟩
    have hbase' := fun s hs hv => hbase s ⟨hs, hv⟩
    refine ⟨hK, ?_, hins, fun s hs => ?_, hbase', hS, h0, ?_, fun x hx hxv =>
      exists_isPLChartOn_cone hK hins hbase hne' hS hx hxv⟩
    · obtain ⟨s, hs⟩ := hne
      exact K.down_closed (hins s hs.1) (Finset.singleton_subset_iff.2 (Finset.mem_insert_self v s))
        (Finset.singleton_nonempty v)
    · have hc : (s.erase v).card ≤ 3 := by
        rcases (s.erase v).eq_empty_or_nonempty with he | he
        · simp [he]
        · obtain ⟨t, ht, hst⟩ := hbase _ ⟨K.down_closed hs (Finset.erase_subset v s) he,
            Finset.notMem_erase v s⟩
          exact (Finset.card_le_card hst).trans_eq ((mem_baseTriangles hK).1 ht).2
      have := Finset.pred_card_le_card_erase (s := s) (a := v)
      omega
    · rw [TriangleSurface.isConnected_iff hS.card_eq, ← hcomplex hbase']
      exact h.isStronglyConnected

end Cone

end Published2.Links.PiecewiseLinear
