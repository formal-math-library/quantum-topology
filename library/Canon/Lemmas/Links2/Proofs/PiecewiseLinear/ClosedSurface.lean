/-
Closed combinatorial surfaces and their triangles.
-/
import Canon.Lemmas.Links2.Proofs.TriangleSurface.Manifold
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.SphereLinks
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.FacetConnected

/-!
# Closed combinatorial surfaces and their triangles

A finite complex in a normed space is a closed combinatorial surface when the links of its vertices
are circles. The proofs recognise it by its triangles: every simplex lies in a triangle, an edge
lies in two triangles, and the triangles at a vertex are joined through edges at the vertex.

## Main results

* `Published2.Links.PiecewiseLinear.isCombinatorialManifold_two_iff`: closed surfaces.
* `Published2.Links.PiecewiseLinear.exists_imageOfInjOn_subtype`,
  `Published2.Links.PiecewiseLinear.isCombinatorialManifold_imageOfInjOn_iff`: a finite complex lies
  in a subspace of finite dimension, and whether it is a combinatorial manifold can be seen there.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.TriangleSurface

namespace Published2.Links.PiecewiseLinear

section Image

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [DecidableEq E] [DecidableEq F]

/-- A finite complex lies in a subspace of finite dimension. -/
theorem exists_imageOfInjOn_subtype {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    ∃ (S : Submodule ℝ E) (_ : FiniteDimensional ℝ S) (L : SimplicialComplex ℝ S),
      L.faces.Finite ∧ L.imageOfInjOn S.subtype S.subtype_injective.injOn = K := by
  let S := Submodule.span ℝ (⋃ s ∈ K.faces, (s : Set E))
  have hS {s : Finset E} (hs : s ∈ K.faces) : (s : Set E) ⊆ S :=
    (subset_biUnion_of_mem (u := fun s : Finset E => (s : Set E)) hs).trans Submodule.subset_span
  obtain ⟨π, hπ⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  have hπ' {x : E} (hx : x ∈ S) : (π x : E) = x :=
    congrArg Subtype.val (LinearMap.congr_fun hπ ⟨x, hx⟩)
  have hspace {x : E} (hx : x ∈ K.space) : x ∈ S := by
    obtain ⟨s, hs, hx⟩ := mem_space_iff.1 hx
    exact convexHull_min (hS hs) (Submodule.convex _) hx
  refine ⟨S, .span_of_finite ℝ (hK.biUnion fun s _ => s.finite_toSet),
    K.imageOfInjOn π fun x hx y hy h => ?_, finite_faces_imageOfInjOn _ _ _ hK, ?_⟩
  · rw [← hπ' (hspace hx), h, hπ' (hspace hy)]
  · have key {s : Finset E} (hs : s ∈ K.faces) : (s.image π).image S.subtype = s := by
      rw [Finset.image_image]
      exact (Finset.image_congr fun x hx => hπ' (hS hs hx)).trans Finset.image_id
    refine SimplicialComplex.ext (Set.ext fun t => ⟨?_, fun ht => ⟨_, ⟨t, ht, rfl⟩, key ht⟩⟩)
    rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact mem_of_eq_of_mem (key hs) hs

variable {L : SimplicialComplex ℝ E} (hL : L.faces.Finite) (J : E →ₗ[ℝ] F)
  (hJ : Function.Injective J)
include hL

/-- Whether a finite complex is a combinatorial manifold does not depend on the space around it. -/
theorem isCombinatorialManifold_imageOfInjOn_iff {m : ℕ} :
    (L.imageOfInjOn J hJ.injOn).IsCombinatorialManifold (m + 1) ↔
      L.IsCombinatorialManifold (m + 1) := by
  refine ⟨fun h => ⟨hL, fun v hv => ?_⟩, fun h => h.imageOfInjOn J hJ⟩
  have hlink := link_imageOfInjOn L J hJ v
  obtain ⟨e⟩ : ((L.imageOfInjOn J hJ.injOn).link {J v}).IsCombinatorialSphere m :=
    h.2 (J v) ⟨{v}, hv, Finset.image_singleton _ _⟩
  have hfin : (L.link {v}).faces.Finite := hL.subset fun _ hs => hs.1
  refine ⟨(PLEquiv.ofLinearBijOn hfin (finite_faces_imageOfInjOn _ _ _ hfin) J ?_).trans
    (hlink ▸ e)⟩
  exact space_imageOfInjOn (L.link {v}) J hJ.injOn ▸ hJ.injOn.bijOn_image

end Image

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : SimplicialComplex ℝ E} {m : ℕ} {v : E}

/-- A vertex whose link is a sphere is an interior point. -/
theorem notMem_plBoundary_of_link_sphere (hK : K.faces.Finite) (hv : {v} ∈ K.faces)
    (h : (K.link {v}).IsCombinatorialSphere m) : v ∉ plBoundary (m + 1) K.space := by
  obtain ⟨φ, hφ⟩ := HandleCalculus.exists_bijOn_plSphere (HandleCalculus.finite_link hK _) h
  have hR : IsPLCell m (starComplex K v).space (K.link {v}).space := by
    rw [HandleCalculus.space_starComplex_eq_coneOver ⟨_, hφ.bijOn.mapsTo
      (show (fun _ ↦ (1 : ℝ)) ∈ plSphere m from ⟨fun _ ↦ by simp, 0, by simp⟩)⟩]
    exact isPLCell_coneOver hφ v
      (HandleCalculus.eq_of_radial_eq (HandleCalculus.isRadialBase_space_link hv))
  have hvK : v ∈ K.space := K.convexHull_subset_space hv (by simp)
  have hpos : 0 < bary K v v := by rw [bary_self hv]; exact one_pos
  obtain ⟨U, g, hg, hvU, h0⟩ := hR.exists_interior_chart (mem_starComplex_of_bary_pos hvK hpos)
    (HandleCalculus.isRadialBase_space_link hv).1
  obtain ⟨U', hg', hvU'⟩ := HandleCalculus.exists_chart_of_starComplex hK hvK hpos hg hvU
  rw [hg'.mem_plBoundary_iff ⟨hvK, hvU'⟩]
  exact h0.ne'

omit [FiniteDimensional ℝ E] in
/-- An edge lies in one triangle exactly when it has one further vertex. -/
theorem degree_eq_one_iff (hK : K.faces.Finite) {e : Finset E} (he : e.card = 2) :
    degree (topFaces hK 2) e = 1 ↔
      ∃ w ∉ e, insert w e ∈ K.faces ∧ ∀ v ∉ e, insert v e ∈ K.faces → v = w := by
  have hmem {w : E} (hw : w ∉ e) (h : insert w e ∈ K.faces) :
      insert w e ∈ (topFaces hK 2).filter (e ⊆ ·) :=
    Finset.mem_filter.2 ⟨(mem_topFaces hK).2 ⟨h, by rw [Finset.card_insert_of_notMem hw, he]⟩,
      Finset.subset_insert w e⟩
  rw [degree, Finset.card_eq_one]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨htT, het⟩ := Finset.mem_filter.1 (ht.symm ▸ Finset.mem_singleton_self t)
    obtain ⟨w, hw, rfl⟩ := topFaces_eq_insert hK htT het he
    refine ⟨w, hw, ((mem_topFaces hK).1 htT).1, fun v hv hve => ?_⟩
    have h := Finset.mem_singleton.1 (ht ▸ hmem hv hve)
    exact (Finset.mem_insert.1 (h ▸ Finset.mem_insert_self v e)).resolve_right hv
  · rintro ⟨w, hw, hwe, h⟩
    refine ⟨insert w e, Finset.eq_singleton_iff_unique_mem.2 ⟨hmem hw hwe, fun t ht => ?_⟩⟩
    obtain ⟨htT, het⟩ := Finset.mem_filter.1 ht
    obtain ⟨v, hv, rfl⟩ := topFaces_eq_insert hK htT het he
    rw [h v hv ((mem_topFaces hK).1 htT).1]

/-- A finite complex in a space of finite dimension is a closed combinatorial surface exactly when
each of its simplices lies in a triangle and the triangles form a surface without boundary. -/
theorem isCombinatorialManifold_two_iff' (hK : K.faces.Finite) :
    K.IsCombinatorialManifold 2 ↔ (∀ s ∈ K.faces, ∃ t ∈ topFaces hK 2, s ⊆ t) ∧
      IsSurface (topFaces hK 2) ∧ TriangleSurface.boundary (topFaces hK 2) = ∅ := by
  constructor
  · intro h
    have hb : K.IsCombinatorialManifoldWithBoundary 2 := ⟨hK, fun v hv => .inl (h.2 v hv)⟩
    have hX := HandleCalculus.isPLManifoldSet_space hb
    refine ⟨fun s hs => ?_, isSurface_topFaces hK hX, ?_⟩
    · obtain ⟨t, ht, hst, hc⟩ := HandleCalculus.exists_topFace hb hs
      exact ⟨t, (mem_topFaces hK).2 ⟨ht, hc⟩, hst⟩
    · refine Finset.eq_empty_of_forall_notMem fun e he => ?_
      obtain ⟨he, hd⟩ := Finset.mem_filter.1 he
      obtain ⟨he2, t, ht, het⟩ := mem_edges.1 he
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < e.card by omega)
      have heK := K.down_closed ((mem_topFaces hK).1 ht).1 het ⟨v, hv⟩
      have hvK := K.down_closed heK (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
      obtain ⟨U, f, hf, hvU⟩ := hX v (K.convexHull_subset_space hvK (by simp))
      refine notMem_plBoundary_of_link_sphere hK hvK (h.2 v hvK)
        ((mem_plBoundary_iff_exists_face hK hf hvK (by simp [openFace_singleton]) hvU).2
          ⟨e, heK, Finset.singleton_subset_iff.2 hv, he2, (degree_eq_one_iff hK he2).1 hd⟩)
  · rintro ⟨hp, hS, h0⟩
    have hT : K.toPreAbstractSimplicialComplex = TriangleSurface.complex (topFaces hK 2) := by
      refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨fun hs => ?_, ?_⟩)
      · exact ⟨K.nonempty_of_mem_faces hs, hp s hs⟩
      · rintro ⟨hs, t, ht, hst⟩
        exact K.down_closed ((mem_topFaces hK).1 ht).1 hst hs
    have hb :=
      (TriangleSurface.isCombinatorialManifoldWithBoundary_iff_isSurface hS.card_eq hT).2 hS
    refine ⟨hK, fun v hv => (hb.2 v hv).resolve_right fun h => ?_⟩
    have hvb := HandleCalculus.mem_plBoundary_of_link_ball hK hv h
    obtain ⟨U, f, hf, hvU⟩ := HandleCalculus.isPLManifoldSet_space hb v hvb.1
    obtain ⟨e, he, -, he2, hd⟩ :=
      (mem_plBoundary_iff_exists_face hK hf hv (by simp [openFace_singleton]) hvU).1 hvb
    obtain ⟨t, ht, het⟩ := hp e he
    exact Finset.notMem_empty e (h0 ▸ Finset.mem_filter.2
      ⟨mem_edges.2 ⟨he2, t, ht, het⟩, (degree_eq_one_iff hK he2).2 hd⟩)

end FiniteDimensional

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [DecidableEq E] [DecidableEq F]

omit [DecidableEq E] in
/-- The simplices of largest dimension of an image are the images of those of the complex. -/
theorem topFaces_imageOfInjOn {L : SimplicialComplex ℝ E} (hL : L.faces.Finite) (J : E →ₗ[ℝ] F)
    (hJ : Function.Injective J) (n : ℕ) [NeZero n] :
    topFaces (finite_faces_imageOfInjOn L J hJ.injOn hL) n =
      (topFaces hL n).image (Finset.image J) := by
  ext t
  simp only [mem_topFaces, Finset.mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, h⟩
    exact ⟨s, ⟨hs, (Finset.card_image_of_injective s hJ).symm.trans h⟩, rfl⟩
  · rintro ⟨s, ⟨hs, h⟩, rfl⟩
    exact ⟨⟨s, hs, rfl⟩, (Finset.card_image_of_injective s hJ).trans h⟩

/-- **Closed surfaces.** A finite complex in a normed space is a closed combinatorial surface
exactly when each of its simplices lies in a triangle and the triangles form a surface without
boundary in the sense of the proofs. -/
theorem isCombinatorialManifold_two_iff {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    K.IsCombinatorialManifold 2 ↔ (∀ s ∈ K.faces, ∃ t ∈ topFaces hK 2, s ⊆ t) ∧
      IsSurface (topFaces hK 2) ∧ TriangleSurface.boundary (topFaces hK 2) = ∅ := by
  obtain ⟨S, _, L, hL, rfl⟩ := exists_imageOfInjOn_subtype hK
  have hJ := S.subtype_injective
  rw [isCombinatorialManifold_imageOfInjOn_iff hL _ hJ, isCombinatorialManifold_two_iff' hL,
    topFaces_imageOfInjOn hL _ hJ, boundary_image hJ.injOn, Finset.image_eq_empty,
    TriangleSurface.isSurface_image_iff hJ.injOn]
  refine and_congr_left fun _ => ⟨?_, fun h s hs => ?_⟩
  · rintro h _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hst⟩ := h s hs
    exact ⟨_, Finset.mem_image_of_mem _ ht, Finset.image_subset_image hst⟩
  · obtain ⟨_, ht', hst⟩ := h _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ht'
    exact ⟨t, ht, (Finset.image_subset_image_iff hJ).1 hst⟩

end Normed

end Published2.Links.PiecewiseLinear
