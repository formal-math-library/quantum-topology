import Canon.Lemmas.Links2.Proofs.TriangleSurface.EulerCharacteristic
import Canon.Lemmas.Links2.Proofs.TriangleSurface.Manifold
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Complex
import Canon.Topology.PiecewiseLinear.LocallyFinite
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.EulerChar

/-!
# Refinements of embedded surfaces are subdivisions

In the proofs an embedded surface of triangles refines another one when it covers it, triangle by
triangle and boundary edge by boundary edge, and keeps the vertices, the Euler characteristic,
connectedness and discs. This holds exactly when the complex of the first surface is a subdivision
of that of the second: a subdivision has the same underlying space, and that determines the rest.

## Main results

* `Published2.Links.TriangleSurface.iUnion_boundary`: the boundary edges fill the boundary.
* `Published2.Links.TriangleSurface.isConnected_iff_isConnected_space`
* `Published2.Links.TriangleSurface.isSurfaceRefinement_iff`
-/

noncomputable section

open Set Canon.TriangleSurface Canon.PLDisc

namespace Published2.Links.TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : Finset (Finset E)}

omit [DecidableEq E] in
/-- The vertices of a complex are vertices of each of its subdivisions. -/
theorem singleton_mem_of_isSubdivision {K K' : Geometry.SimplicialComplex ℝ E}
    (h : Canon.IsSubdivision K' K) {v : E} (hv : {v} ∈ K.faces) : {v} ∈ K'.faces := by
  have hvo : v ∈ Canon.openFace ({v} : Finset E) := ⟨fun _ => 1, by simp, by simp, by simp⟩
  obtain ⟨s, hs, hvs⟩ := Canon.exists_face_mem_openFace K'
    (h.space_eq ▸ Canon.openFace_subset_space hv hvo)
  obtain ⟨t, ht, hst⟩ := h.exists_openFace_subset hs
  obtain rfl := Canon.face_eq_of_mem_openFace hv ht hvo (hst hvs)
  have hsub : s ⊆ {v} := fun u hu => by
    have := Canon.convexHull_subset_of_openFace_subset hst (subset_convexHull ℝ _ hu)
    simpa using this
  rwa [Finset.eq_singleton_iff_nonempty_unique_mem.2
    ⟨K'.nonempty_of_mem_faces hs, fun u hu => Finset.mem_singleton.1 (hsub hu)⟩] at hs

/-- The triangles are those of their complex. -/
theorem topFaces_complex (hT : IsEmbedded T id) : Canon.topFaces hT.finite_complex 2 = T := by
  ext t
  rw [Canon.mem_topFaces, IsEmbedded.mem_complex]
  refine ⟨fun ⟨⟨_, s, hs, hts⟩, hc⟩ => ?_, fun ht =>
    ⟨⟨Finset.card_pos.1 (by rw [hT.card_eq t ht]; norm_num), t, ht, subset_rfl⟩, hT.card_eq t ht⟩⟩
  rwa [Finset.eq_of_subset_of_card_le hts (by rw [hc, hT.card_eq s hs])]

/-- Embedded triangles cover a connected set exactly when they are joined through edges, as far as
they form a surface. -/
theorem isConnected_iff_isConnected_space (hT : IsEmbedded T id) (hS : IsSurface T) :
    Canon.TriangleSurface.IsConnected T ↔ _root_.IsConnected hT.complex.space := by
  classical
  have hsp := hT.complex_space
  constructor
  · rintro ⟨hne, h⟩
    rw [hsp]
    refine IsConnected.biUnion_of_reflTransGen hne
      (fun t ht => (convex_convexHull ℝ _).isConnected (convexHull_nonempty_iff.2
        (Finset.card_pos.1 (by rw [hT.card_eq t ht]; norm_num)))) fun s hs t ht => ?_
    refine Relation.ReflTransGen.mono (fun a b ⟨ha, _, e, he, _, hea, heb⟩ => ⟨?_, ha⟩) s t
      (h s hs t ht)
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [(mem_edges.1 he).1]; norm_num : 0 < e.card)
    exact ⟨v, subset_convexHull ℝ _ (hea hv), subset_convexHull ℝ _ (heb hv)⟩
  · intro h
    have hne : T.Nonempty := by
      obtain ⟨x, hx⟩ := h.nonempty
      rw [hsp] at hx
      obtain ⟨t, ht, -⟩ := mem_iUnion₂.1 hx
      exact ⟨t, ht⟩
    refine ⟨hne, fun a ha b hb => ?_⟩
    by_contra hab
    let A := component T a
    have hcl : ∀ B : Finset (Finset E), IsClosed (⋃ t ∈ B, convexHull ℝ (t : Set E)) := fun B =>
      isClosed_biUnion_finset fun t _ => t.finite_toSet.isClosed_convexHull ℝ
    have hcov : hT.complex.space ⊆ (⋃ t ∈ A, convexHull ℝ (t : Set E)) ∪
        ⋃ t ∈ T \ A, convexHull ℝ (t : Set E) := fun x hx => by
      rw [hsp] at hx
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
      by_cases htA : t ∈ A
      · exact .inl (mem_iUnion₂.2 ⟨t, htA, hxt⟩)
      · exact .inr (mem_iUnion₂.2 ⟨t, Finset.mem_sdiff.2 ⟨ht, htA⟩, hxt⟩)
    have hpt : ∀ t ∈ T, ∃ x ∈ hT.complex.space, x ∈ convexHull ℝ (t : Set E) := fun t ht => by
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [hT.card_eq t ht]; norm_num : 0 < t.card)
      have hv' := subset_convexHull ℝ (t : Set E) hv
      exact ⟨v, hsp ▸ mem_iUnion₂.2 ⟨t, ht, hv'⟩, hv'⟩
    obtain ⟨x, -, hx₁, hx₂⟩ := (isPreconnected_closed_iff.1 h.isPreconnected) _ _ (hcl _) (hcl _)
      hcov
      (by
        obtain ⟨x, hxK, hx⟩ := hpt a ha
        exact ⟨x, hxK, mem_iUnion₂.2 ⟨a, mem_component.2 ⟨ha, .refl⟩, hx⟩⟩)
      (by
        obtain ⟨x, hxK, hx⟩ := hpt b hb
        exact ⟨x, hxK, mem_iUnion₂.2 ⟨b,
          Finset.mem_sdiff.2 ⟨hb, fun h => hab (mem_component.1 h).2⟩, hx⟩⟩)
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx₁
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx₂
    obtain ⟨hsT, has⟩ := mem_component.1 hs
    obtain ⟨htT, htA⟩ := Finset.mem_sdiff.1 ht
    have hmem := hT.convexHull_inter s hsT t htT ⟨by simpa using hxs, by simpa using hxt⟩
    rw [image_id] at hmem
    obtain ⟨v, hv⟩ : ((s ∩ t : Finset E) : Set E).Nonempty := convexHull_nonempty_iff.1 ⟨x, hmem⟩
    obtain ⟨hvs, hvt⟩ := Finset.mem_inter.1 hv
    exact htA (mem_component.2
      ⟨htT, has.trans (reflTransGen_adj_true (hS.star_connected v s hsT hvs t htT hvt))⟩)

variable [FiniteDimensional ℝ E]

/-- An embedded surface is a piecewise linear manifold. -/
theorem isPLManifoldSet_space (hT : IsEmbedded T id) (hS : IsSurface T) :
    Canon.IsPLManifoldSet 2 hT.complex.space :=
  HandleCalculus.isPLManifoldSet_space
    ((isCombinatorialManifoldWithBoundary_iff_isSurface hT.card_eq rfl).2 hS)

/-- The boundary edges of an embedded surface fill its boundary. -/
theorem iUnion_boundary (hT : IsEmbedded T id) (hS : IsSurface T) :
    ⋃ e ∈ boundary T, convexHull ℝ (e : Set E) = Canon.plBoundary 2 hT.complex.space := by
  have hX := isPLManifoldSet_space hT hS
  have hK := hT.finite_complex
  have htop : ∀ t, t ∈ T ↔ t ∈ hT.complex.faces ∧ t.card = 3 := fun t => by
    rw [← Canon.mem_topFaces hK, topFaces_complex]
  have hedge : ∀ e, e ∈ boundary T ↔
      e ∈ hT.complex.faces ∧ e.card = 2 ∧ (T.filter (e ⊆ ·)).card = 1 := fun e => by
    rw [mem_boundary, mem_edges, IsEmbedded.mem_complex]
    exact ⟨fun ⟨⟨hc, h⟩, hd⟩ => ⟨⟨Finset.card_pos.1 (by omega), h⟩, hc, hd⟩,
      fun ⟨⟨_, h⟩, hc, hd⟩ => ⟨⟨hc, h⟩, hd⟩⟩
  refine Subset.antisymm (iUnion₂_subset fun e he x hx => ?_) fun x hx => ?_
  · obtain ⟨hef, hec, hd⟩ := (hedge e).1 he
    obtain ⟨r, hre, hrne, hxr⟩ := Canon.exists_mem_openFace hx
    have hrf := hT.complex.down_closed hef hre hrne
    obtain ⟨U, φ, hφ, hxU⟩ := hX x (Canon.openFace_subset_space hrf hxr)
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hd
    obtain ⟨hqT, heq⟩ := Finset.mem_filter.1 (hq.symm ▸ Finset.mem_singleton_self q)
    obtain ⟨w, hw, rfl⟩ :=
      Canon.topFaces_eq_insert hK ((topFaces_complex hT).symm ▸ hqT) heq hec
    refine (Canon.mem_plBoundary_iff_exists_face hK hφ hrf hxr hxU).2
      ⟨e, hef, hre, hec, w, hw, ((htop _).1 hqT).1, fun v hv hvf => ?_⟩
    have hmem : insert v e ∈ T.filter (e ⊆ ·) := Finset.mem_filter.2
      ⟨(htop _).2 ⟨hvf, by rw [Finset.card_insert_of_notMem hv, hec]⟩, Finset.subset_insert v e⟩
    rw [hq, Finset.mem_singleton] at hmem
    exact (Finset.mem_insert.1 (hmem ▸ Finset.mem_insert_self v e)).resolve_right hv
  · obtain ⟨s, hs, hxs⟩ := Canon.exists_face_mem_openFace hT.complex hx.1
    obtain ⟨U, φ, hφ, hxU⟩ := hX x hx.1
    obtain ⟨e, hef, hse, hec, w, hw, hwf, hu⟩ :=
      (Canon.mem_plBoundary_iff_exists_face hK hφ hs hxs hxU).1 hx
    refine mem_iUnion₂.2 ⟨e, (hedge e).2 ⟨hef, hec, Finset.card_eq_one.2 ⟨insert w e, ?_⟩⟩,
      convexHull_mono (Finset.coe_subset.2 hse) (Canon.openFace_subset_convexHull s hxs)⟩
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2
      ⟨(htop _).2 ⟨hwf, by rw [Finset.card_insert_of_notMem hw, hec]⟩, Finset.subset_insert w e⟩,
      fun q hq => ?_⟩
    obtain ⟨hqT, heq⟩ := Finset.mem_filter.1 hq
    obtain ⟨v, hv, rfl⟩ :=
      Canon.topFaces_eq_insert hK ((topFaces_complex hT).symm ▸ hqT) heq hec
    rw [hu v hv ((htop _).1 hqT).1]

/-- **Refinements are subdivisions.** Let `T` be an embedded surface of triangles in space. The
refinements of `T` in the sense of the proofs are the embedded sets of triangles whose complex is a
subdivision of that of `T`. -/
theorem isSurfaceRefinement_iff [DecidableEq (EuclideanSpace ℝ (Fin 3))]
    {S T : Finset (Finset (EuclideanSpace ℝ (Fin 3)))} (hT : IsEmbedded T id)
    (hTs : IsSurface T) : IsSurfaceRefinement S T ↔
      ∃ hS : IsEmbedded S id, hS.complex.IsSubdivisionOf hT.complex := by
  have hT0 : ∀ t ∈ T, t ∈ hT.complex.faces := fun t ht =>
    ⟨Finset.card_pos.1 (by rw [hT.card_eq t ht]; norm_num), t, ht, subset_rfl⟩
  constructor
  · intro h
    refine ⟨h.isEmbedded, h.complex_space hT, fun s ⟨_, u, hu, hsu⟩ => ?_, fun _ _ =>
      h.isEmbedded.finite_complex.subset (sep_subset _ _)⟩
    obtain ⟨t, ht, hut⟩ := h.exists_superset u hu
    exact ⟨t, hT0 t ht, (convexHull_mono (Finset.coe_subset.2 hsu)).trans hut⟩
  · rintro ⟨hS, hsp, hsub, -⟩
    have hdiv : Canon.IsSubdivision hS.complex hT.complex := ⟨hsp, fun s hs =>
      (hsub s hs).imp fun t ht => ⟨ht.1, (subset_convexHull ℝ _).trans ht.2⟩⟩
    have hman := isPLManifoldSet_space hT hTs
    have hSs : IsSurface S := by
      rw [← topFaces_complex hS]
      exact Canon.isSurface_topFaces hS.finite_complex (hsp ▸ hman)
    have hS0 : ∀ s ∈ S, s ∈ hS.complex.faces := fun s hs =>
      ⟨Finset.card_pos.1 (by rw [hS.card_eq s hs]; norm_num), s, hs, subset_rfl⟩
    have hconn : Canon.TriangleSurface.IsConnected T → Canon.TriangleSurface.IsConnected S :=
      fun h => by
        rw [isConnected_iff_isConnected_space hS hSs, hsp]
        exact (isConnected_iff_isConnected_space hT hTs).1 h
    have hχ : eulerChar S = eulerChar T := by
      have h1 := eulerChar_eq hS.complex hS.card_eq rfl
      have h2 := eulerChar_eq hT.complex hT.card_eq rfl
      rw [hS.complex.eulerChar_eq_eulerCharacteristic_space hS.finite_complex, hsp] at h1
      rw [hT.complex.eulerChar_eq_eulerCharacteristic_space hT.finite_complex] at h2
      exact h1.symm.trans h2
    have hbd : ⋃ e ∈ boundary S, convexHull ℝ (e : Set (EuclideanSpace ℝ (Fin 3))) =
        ⋃ e ∈ boundary T, convexHull ℝ (e : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [iUnion_boundary hS hSs, iUnion_boundary hT hTs, hsp]
    have hedge : ∀ {U : Finset (Finset (EuclideanSpace ℝ (Fin 3)))} {e}, e ∈ boundary U →
        e.Nonempty ∧ ∃ t ∈ U, e ⊆ t := fun he => by
      obtain ⟨hc, h⟩ := mem_edges.1 (mem_boundary.1 he).1
      exact ⟨Finset.card_pos.1 (by rw [hc]; norm_num), h⟩
    refine ⟨hS, hSs, hconn, fun h => ⟨hSs, hconn h.connected, ?_, hχ.trans h.eulerChar_eq⟩, hχ,
      fun v hv => ?_, fun s hs => ?_, fun t ht => ?_, fun e he => ?_, fun f hf => ?_⟩
    · obtain ⟨f, hf⟩ := h.boundary_nonempty
      obtain ⟨v, hv⟩ := (hedge hf).1
      obtain ⟨e, he, -⟩ := mem_iUnion₂.1
        (hbd.superset (mem_iUnion₂.2 ⟨f, hf, subset_convexHull ℝ _ hv⟩))
      exact ⟨e, he⟩
    · obtain ⟨t, ht, hvt⟩ := mem_vertices.1 hv
      obtain ⟨-, s, hs, hvs⟩ := singleton_mem_of_isSubdivision hdiv
        (show {v} ∈ hT.complex.faces from
          ⟨Finset.singleton_nonempty v, t, ht, Finset.singleton_subset_iff.2 hvt⟩)
      exact mem_vertices.2 ⟨s, hs, Finset.singleton_subset_iff.1 hvs⟩
    · obtain ⟨u, ⟨-, t, ht, hut⟩, hsu⟩ := hsub s (hS0 s hs)
      exact ⟨t, ht, hsu.trans (convexHull_mono (Finset.coe_subset.2 hut))⟩
    · rw [← hS.complex_space, hsp]
      exact hT.complex.convexHull_subset_space (hT0 t ht)
    · -- the face that carries a boundary edge lies in a boundary edge
      obtain ⟨ρ, hρ, heρ⟩ := hdiv.exists_openFace_subset (hedge he)
      obtain ⟨x, hx⟩ := Canon.openFace_nonempty (hedge he).1
      obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.1
        (hbd.subset (mem_iUnion₂.2 ⟨e, he, Canon.openFace_subset_convexHull e hx⟩))
      exact ⟨f, hf, (Canon.convexHull_subset_of_openFace_subset heρ).trans (convexHull_mono
        (Finset.coe_subset.2 (Canon.face_subset_of_mem hρ (hedge hf) (heρ hx) hxf)))⟩
    · rw [hbd]
      exact subset_biUnion_of_mem (u := fun f : Finset (EuclideanSpace ℝ (Fin 3)) =>
        convexHull ℝ (f : Set (EuclideanSpace ℝ (Fin 3)))) hf

end Published2.Links.TriangleSurface

end
