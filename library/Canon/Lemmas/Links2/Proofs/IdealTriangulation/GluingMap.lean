/-
The map that glues an ideal triangulation of a marked surface from its triangles.
-/
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.Cells
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceGluing
import Canon.Published2.IdealTriangulation.GluingMap

/-!
# The gluing map of an ideal triangulation of a marked surface

The proofs present a triangulated surface as glued from one disc with three marked points for each
face, with `Canon.IdealTriangulation.faceGluing`. The official gluing map has the closed triangles
in the place of the discs. The two maps to the surface agree after homeomorphisms from the discs to
the triangles.

The discs are mapped to the faces in a way that is only known on their interiors and, up to the
order of the points, on their sides. The homeomorphisms come from a general fact: two maps from
compact spaces that agree up to a homeomorphism of dense subsets agree up to a homeomorphism, if
their fibres are finite and if the subsets are connected near every point.

## Main results

* `Published2.Links.IdealTriangulation.exists_homeomorph_of_isThick`: the general fact.
* `Published2.Links.IdealTriangulation.exists_gluingMap_eq`: the two gluing maps.
-/

noncomputable section

open Set Filter Topology

namespace Published2.Links.IdealTriangulation

section General

variable {D Δ S : Type*} [TopologicalSpace D] [TopologicalSpace Δ] [TopologicalSpace S]
  {p : D → S} {q : Δ → S} {U : Set S}

/-- A subset that is connected, and not empty, in arbitrarily small neighbourhoods of all points. -/
def IsThick (A : Set D) : Prop :=
  ∀ z, ∀ V ∈ 𝓝 z, ∃ W ∈ 𝓝 z, W ⊆ V ∧ IsConnected (W ∩ A)

/-- Such a subset is dense. -/
theorem IsThick.dense {A : Set D} (hA : IsThick A) : Dense A := fun z =>
  mem_closure_iff_nhds.2 fun V hV => by
    obtain ⟨W, -, hWV, hW⟩ := hA z V hV
    exact hW.nonempty.mono (inter_subset_inter_left _ hWV)

/-- The interior of a convex set is such a subset. -/
theorem isThick_of_openSegment_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : D → E} (hi : IsInducing i) {A : Set D} (hne : A.Nonempty)
    (h : ∀ x, ∀ a ∈ A, openSegment ℝ (i x) (i a) ⊆ i '' A) : IsThick A := by
  intro z V hV
  obtain ⟨V', hV', hsub⟩ := hi.nhds_eq_comap z ▸ hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV'
  refine ⟨i ⁻¹' Metric.ball (i z) ε, hi.continuous.continuousAt (Metric.ball_mem_nhds _ hε),
    (preimage_mono hball).trans hsub, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hne
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.1
      (segment_subset_closure_openSegment (left_mem_segment ℝ (i z) (i a))) _
      (Metric.ball_mem_nhds _ hε)
    obtain ⟨b, hb, rfl⟩ := h z a ha hw'
    exact ⟨b, hw, hb⟩
  · rw [← hi.isPreconnected_image, image_preimage_inter]
    refine ((convex_ball _ _).inter (convex_iff_openSegment_subset.2 ?_)).isPreconnected
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, hy, rfl⟩
    exact h x y hy

variable [CompactSpace Δ] [T2Space Δ] [T2Space S]

/-- A map lifts to a compact space over `S` if this is so, in one way, on such a subset and if the
fibres of the space are finite. -/
theorem exists_continuous_lift [Nonempty Δ] (hp : Continuous p) (hq : Continuous q)
    (hU : ∀ y ∈ U, ∃! x, q x = y) (hA : IsThick (p ⁻¹' U)) (hfin : ∀ y, (q ⁻¹' {y}).Finite) :
    ∃ Φ : D → Δ, Continuous Φ ∧ ∀ z, q (Φ z) = p z := by
  have hdense := hA.dense
  choose! r hr hr' using hU
  have hlim {l : Filter D} {z : D} (hl : l ≤ 𝓝 z) (hlU : ∀ᶠ w in l, p w ∈ U) {x : Δ}
      (hx : MapClusterPt x l (r ∘ p)) : q x = p z := by
    have h1 : MapClusterPt (q x) l (q ∘ r ∘ p) := hx.continuousAt_comp hq.continuousAt
    have h2 : Tendsto (q ∘ r ∘ p) l (𝓝 (p z)) :=
      ((hp.tendsto z).mono_left hl).congr' (hlU.mono fun w hw => (hr _ hw).symm)
    exact eq_of_nhds_neBot (h1.neBot.mono (inf_le_inf_left _ h2))
  have hcont : ContinuousOn (r ∘ p) (p ⁻¹' U) := fun z hz =>
    isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (.of_forall fun _ => mem_univ _)
      fun x _ hx => hr' _ hz _ (hlim nhdsWithin_le_nhds self_mem_nhdsWithin hx)
  -- the limits at the other points
  have key (z : D) : ∃ x, Tendsto (r ∘ p) (𝓝[p ⁻¹' U] z) (𝓝 x) := by
    have : (𝓝[p ⁻¹' U] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hdense z)
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_mapClusterPt_of_frequently
      (l := 𝓝[p ⁻¹' U] z) (f := r ∘ p) (.of_forall fun _ => mem_univ _)
    refine ⟨x, (nhds_basis_opens x).tendsto_right_iff.2 fun O ⟨hxO, hO⟩ => ?_⟩
    obtain ⟨O', V, hO', hV, hxO', hFV, hd⟩ :=
      SeparatedNhds.of_isCompact_isCompact isCompact_singleton
        ((hfin (p z)).sdiff (t := {x})).isCompact disjoint_sdiff_right
    have hev : ∀ᶠ w in 𝓝[p ⁻¹' U] z, (r ∘ p) w ∈ O ∩ O' ∪ V := by
      by_contra hcon
      obtain ⟨y, hy, hy'⟩ := ((hO.inter hO').union hV).isClosed_compl.isCompact
        |>.exists_mapClusterPt_of_frequently (not_eventually.1 hcon)
      rcases eq_or_ne y x with rfl | hne
      · exact hy (.inl ⟨hxO, hxO' rfl⟩)
      · exact hy (.inr (hFV ⟨hlim nhdsWithin_le_nhds self_mem_nhdsWithin hy', hne⟩))
    obtain ⟨V', hV', hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
    obtain ⟨W, hW, hWV, hconn⟩ := hA z V' hV'
    have h1 : IsPreconnected ((r ∘ p) '' (W ∩ p ⁻¹' U)) :=
      hconn.isPreconnected.image _ (hcont.mono inter_subset_right)
    have h2 : (r ∘ p) '' (W ∩ p ⁻¹' U) ⊆ O ∩ O' := by
      refine h1.subset_left_of_subset_union (hO.inter hO') hV (hd.mono_left inter_subset_right)
        ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩
        exact hsub ⟨hWV hw.1, hw.2⟩
      · obtain ⟨w, hw, hw'⟩ := ((hx.frequently ((hO.inter hO').mem_nhds
          ⟨hxO, hxO' rfl⟩)).and_eventually (inter_mem_nhdsWithin _ hW)).exists
        exact ⟨_, ⟨w, ⟨hw'.2, hw'.1⟩, rfl⟩, hw⟩
    filter_upwards [inter_mem_nhdsWithin (p ⁻¹' U) hW] with w hw
    exact (h2 ⟨w, ⟨hw.2, hw.1⟩, rfl⟩).1
  have hi : IsDenseInducing (Subtype.val : p ⁻¹' U → D) :=
    ⟨.subtypeVal, by rwa [DenseRange, Subtype.range_coe]⟩
  have hc : Continuous (hi.extend fun z => r (p z)) := hi.continuous_extend fun z =>
    (key z).imp fun x hx => hx.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_comap, .of_forall fun w => w.2⟩)
  refine ⟨_, hc, fun z => congrFun ((hq.comp hc).ext_on hdense hp fun w hw => ?_) z⟩
  have h1 := hi.extend_eq_at (f := fun z => r (p z)) (a := ⟨w, hw⟩)
    (continuousOn_iff_continuous_domRestrict.1 hcont).continuousAt
  exact (congrArg q h1).trans (hr _ hw)

/-- **Maps from compact spaces that agree on dense subsets**: if two maps with finite fibres have
every point of `U` as a value exactly once, and the points over `U` form subsets that are connected
near every point, then the maps agree after a homeomorphism. -/
theorem exists_homeomorph_of_isThick [CompactSpace D] [T2Space D] [Nonempty D] [Nonempty Δ]
    (hp : Continuous p) (hq : Continuous q) (hpU : ∀ y ∈ U, ∃! z, p z = y)
    (hqU : ∀ y ∈ U, ∃! x, q x = y) (hA : IsThick (p ⁻¹' U)) (hB : IsThick (q ⁻¹' U))
    (hpf : ∀ y, (p ⁻¹' {y}).Finite) (hqf : ∀ y, (q ⁻¹' {y}).Finite) :
    ∃ Φ : D ≃ₜ Δ, ∀ z, q (Φ z) = p z := by
  obtain ⟨Φ, hΦ, h1⟩ := exists_continuous_lift hp hq hqU hA hqf
  obtain ⟨Ψ, hΨ, h2⟩ := exists_continuous_lift hq hp hpU hB hpf
  refine ⟨⟨⟨Φ, Ψ, fun z => ?_, fun x => ?_⟩, hΦ, hΨ⟩, h1⟩
  · exact congrFun ((hΨ.comp hΦ).ext_on hA.dense continuous_id fun w hw =>
      (hpU _ hw).unique ((h2 _).trans (h1 w)) rfl) z
  · exact congrFun ((hΦ.comp hΨ).ext_on hB.dense continuous_id fun w hw =>
      (hqU _ hw).unique ((h1 _).trans (h2 w)) rfl) x

end General

variable {M : Canon.MarkedSurface} (T : Canon.IdealTriangulation M)

open Canon (discSurface SmoothDisc)
open Canon.SmoothDisc (trianglePoints)

/-- The disc of a face and the closed triangle are mapped to the surface in the same way, up to a
homeomorphism. -/
theorem exists_faceMap_eq_facePiece (f : Fin T.numFaces) :
    ∃ Φ : (discSurface trianglePoints).carrier ≃ₜ stdSimplex ℝ (Fin 3),
      ∀ z, (toClosed T).faceMap f (Φ z) = T.facePiece f z := by
  obtain ⟨hc, -, hmk, -, hin, hed⟩ := T.facePiece_spec f
  obtain ⟨h, -, hb, -, -, hf⟩ := exists_faceMap_toClosed T f
  -- the points over the open face
  have hpU (z : (discSurface trianglePoints).carrier) :
      T.facePiece f z ∈ T.openFace f ↔ z ∈ (discSurface trianglePoints).interior := by
    refine ⟨fun hz => ?_, fun hz => hin.mapsTo hz⟩
    obtain ⟨w, hw, hwz⟩ := hz
    have hm : z ∉ (discSurface trianglePoints).marked := fun hm =>
      T.notMem_marked f w hw (hwz ▸ (hmk z).2 hm)
    refine (Canon.IdealTriangulation.mem_interior_or_mem_triangleEdge hm).resolve_right ?_
    rintro ⟨k, hk⟩
    exact disjoint_left.1 (T.edge_face_disjoint _ f) ((hed k).mapsTo hk) ⟨w, hw, hwz⟩
  have hqU (x : stdSimplex ℝ (Fin 3)) :
      (toClosed T).faceMap f x ∈ T.openFace f ↔ ∀ i, 0 < x i := by
    rw [← openFace_toClosed]
    refine ⟨?_, fun hx => mem_image_of_mem _ hx⟩
    rintro ⟨y, hy, hxy⟩
    exact (Published2.IdealTriangulation.eq_of_faceMap_eq hy hxy).2 ▸ hy
  obtain ⟨y₀, hy₀⟩ := T.openFace_nonempty f
  obtain ⟨z₀, hz₀, -⟩ := hin.surjOn hy₀
  have : Nonempty (discSurface trianglePoints).carrier := ⟨z₀⟩
  refine exists_homeomorph_of_isThick hc ((toClosed T).continuous_faceMap f) (U := T.openFace f)
    (fun y hy => ?_) (fun y hy => ?_) ?_ ?_ (fun y => ?_) (fun y => ?_)
  · obtain ⟨z, hz, rfl⟩ := hin.surjOn hy
    exact ⟨z, rfl, fun w hw => hin.injOn ((hpU w).1 (hw ▸ hy)) hz hw⟩
  · rw [← openFace_toClosed] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, rfl, fun w hw => (Published2.IdealTriangulation.eq_of_faceMap_eq hx hw.symm).2.symm⟩
  · refine isThick_of_openSegment_subset SmoothDisc.isEmbedding_val.isInducing
      ⟨z₀, (hpU _).2 hz₀⟩ ?_
    rintro x a ha _ ⟨s, t, hs, ht, hst, rfl⟩
    have h1 : ‖SmoothDisc.val a‖ < 1 := discSurface.mem_interior_iff.1 ((hpU a).1 ha)
    have h2 : ‖s • SmoothDisc.val x + t • SmoothDisc.val a‖ < 1 := by
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul_of_nonneg hs.le, norm_smul_of_nonneg ht.le]
      nlinarith [SmoothDisc.norm_val_le x]
    refine ⟨SmoothDisc.clamp _, (hpU _).2 (discSurface.mem_interior_iff.2 ?_),
      SmoothDisc.val_clamp h2.le⟩
    rwa [SmoothDisc.val_clamp h2.le]
  · refine isThick_of_openSegment_subset (i := ((↑) : stdSimplex ℝ (Fin 3) → Fin 3 → ℝ))
      .subtypeVal ?_ ?_
    · rw [← openFace_toClosed] at hy₀
      obtain ⟨x, hx, -⟩ := hy₀
      exact ⟨x, (hqU x).2 hx⟩
    · rintro x a ha w hw
      have hw' : w ∈ stdSimplex ℝ (Fin 3) :=
        (convex_stdSimplex ℝ (Fin 3)).openSegment_subset x.2 a.2 hw
      refine ⟨⟨w, hw'⟩, (hqU _).2 fun i => ?_, rfl⟩
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := hw
      exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le (x.2.1 i)) (mul_pos ht ((hqU a).1 ha i))
  · refine Finite.subset (((finite_iUnion fun k : Fin 3 => (?_ : Set.Finite
      ((Canon.triangleEdge k).inner ∩ T.facePiece f ⁻¹' {y}))).union (?_ : Set.Finite
      ((discSurface trianglePoints).interior ∩ T.facePiece f ⁻¹' {y}))).union
        (discSurface trianglePoints).marked.finite_toSet) fun z hz => ?_
    · exact Subsingleton.finite fun z hz w hw => (hed k).injOn hz.1 hw.1 (hz.2.trans hw.2.symm)
    · exact Subsingleton.finite fun z hz w hw => hin.injOn hz.1 hw.1 (hz.2.trans hw.2.symm)
    · by_cases hm : z ∈ (discSurface trianglePoints).marked
      · exact .inr hm
      · rcases Canon.IdealTriangulation.mem_interior_or_mem_triangleEdge hm with hi | ⟨k, hk⟩
        exacts [.inl (.inr ⟨hi, hz⟩), .inl (.inl (mem_iUnion.2 ⟨k, hk, hz⟩))]
  · have hfin : Set.Finite (Canon.stdTriangle ∩ T.face f ⁻¹' {y}) := by
      refine Finite.subset (((finite_iUnion fun k : Fin 3 => (?_ : Set.Finite
        (Canon.stdTriangleSide k ∩ T.face f ⁻¹' {y}))).union (?_ : Set.Finite
        (Canon.stdTriangleInterior ∩ T.face f ⁻¹' {y}))).union
          (finite_range Canon.stdTriangleVertex)) fun z hz => ?_
      · exact Subsingleton.finite fun z hz w hw =>
          (T.face_side f k).injOn hz.1 hw.1 (hz.2.trans hw.2.symm)
      · exact Subsingleton.finite fun z hz w hw => T.face_injOn f hz.1 hw.1 (hz.2.trans hw.2.symm)
      · rcases Canon.mem_stdTriangle_cases hz.1 with hi | ⟨k, hk⟩ | ⟨k, rfl⟩
        exacts [.inl (.inr ⟨hi, hz.2⟩), .inl (.inl (mem_iUnion.2 ⟨k, hk, hz.2⟩)),
          .inr (mem_range_self k)]
    refine (hfin.preimage (f := fun x : stdSimplex ℝ (Fin 3) => h (planePoint x)) fun x _ x' _ hx =>
      ?_).subset fun x hx => ⟨hb.mapsTo (planePoint_mem x.2), (hf x).symm.trans hx⟩
    have h1 := hb.injOn (planePoint_mem x.2) (planePoint_mem x'.2) hx
    rw [Subtype.ext_iff, ← planeToTriangle_planePoint x.2, h1, planeToTriangle_planePoint x'.2]

/-- **The gluing map of an ideal triangulation**: the maps by which the proofs glue a marked surface
from discs with three marked points, one for each face of an ideal triangulation, are the official
gluing map of the triangulation after homeomorphisms from the discs to the closed triangles, which
send the marked points to the corners. -/
theorem exists_gluingMap_eq :
    ∃ Φ : Fin T.numFaces → ((discSurface trianglePoints).carrier ≃ₜ stdSimplex ℝ (Fin 3)),
      (∀ f z, z ∈ (discSurface trianglePoints).marked ↔ ∃ i, Φ f z i = 1) ∧
      ∀ f (z : (discSurface trianglePoints).punctured), (T.faceGluing.proj f z : M.carrier) =
        Published2.IdealTriangulation.gluingMap (toClosed T) ⟨f, Φ f z⟩ := by
  choose Φ hΦ using exists_faceMap_eq_facePiece T
  refine ⟨Φ, fun f z => ?_, fun f z => (hΦ f z).symm⟩
  rw [← (T.facePiece_spec f).2.2.1, ← hΦ]
  exact (toClosed T).faceMap_mem_iff f _

end Published2.Links.IdealTriangulation

end
