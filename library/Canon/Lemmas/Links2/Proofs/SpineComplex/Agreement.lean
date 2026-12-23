/-
Triangulated simple polyhedra of the proofs and the official simple polyhedra.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.LocalKinds
import Canon.Lemmas.Checks.Proofs.SpineGraphNodes
import Canon.Lemmas.Links2.Proofs.SimpleLink.SpineLink

/-!
# Spine complexes and simple polyhedra

The proofs describe a triangulated simple polyhedron by its links: a complex is a
`Canon.GluingSpines.IsSpineComplex` when it is finite, every face is in a triangle, no face is
larger, and the links of the vertices are circles, theta graphs or tetrahedral graphs, up to
subdivision. The official notion `IsSimpleSpine` asks that the space of the complex looks near each
point like one of three models. The two agree for every complex with a face.

## Main results

* `Published2.Links.SpineComplex.isSimpleSpine_of_isSimpleLink`: a finite complex in which the links
  of the vertices are simple has a simple polyhedron as space.
* `Published2.Links.SpineComplex.isSimpleSpine`: so has a spine complex.
* `Published2.Links.SpineComplex.isSpineComplex_iff`: the two notions agree.
-/

noncomputable section

open Set Metric Topology Geometry SpineModel SpinePointKinds TetrahedralCone
open Canon (bary)
open Canon.GluingSpines Canon.Ends Published2.SimpleLink Published2.Links.SimpleLink

namespace Published2.Links.SpineComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {L : SimplicialComplex ℝ E} {q : E}

/-- The link of a vertex of a spine complex consists of the edges opposite it. -/
theorem baseSet_eq_edgeSpace (h : IsSpineComplex L) :
    baseSet (starComplex L q) q = edgeSpace (linkEdges h.finite q) := by
  refine Subset.antisymm (iUnion₂_subset fun s hs x hx ↦ ?_) (iUnion₂_subset fun e he x hx ↦ ?_)
  · obtain ⟨⟨-, hqs⟩, hq⟩ := hs
    obtain ⟨t, ht, hst, htc⟩ := h.exists_triangle _ hqs
    have hqt : q ∈ t := hst (Finset.mem_insert_self q s)
    refine mem_biUnion (x := t.erase q) ?_ (convexHull_mono (Finset.coe_subset.2 fun y hy ↦
      Finset.mem_erase.2 ⟨ne_of_mem_of_not_mem hy hq, hst (Finset.mem_insert_of_mem hy)⟩) hx)
    exact (mem_linkEdges h.finite).2 ⟨Finset.notMem_erase q t, by
      rw [Finset.card_erase_of_mem hqt, htc], by rwa [Finset.insert_erase hqt]⟩
  · obtain ⟨hq, hc, hf⟩ := (mem_linkEdges h.finite).1 he
    refine mem_biUnion (x := e) ⟨⟨L.down_closed hf (Finset.subset_insert q e)
      (Finset.card_pos.1 (by omega)), hf⟩, hq⟩ hx

variable [FiniteDimensional ℝ E]

/-- When the link of a vertex is a drawing of the graph on which a model is a cone, the points of
the open star of the vertex look like points of the cone. -/
theorem exists_chart (hL : L.faces.Finite) {C m : Set (Fin 3 → ℝ)}
    (hm : IsConeModel m) (hmC : m = C ∩ closedBall 0 1) (hCs : ∀ y ∈ C, ∀ s : ℝ, 0 ≤ s → s • y ∈ C)
    {V I : Type*} [Finite I] [Nonempty I] {ends : I → V × V} {p : V → Fin 3 → ℝ}
    {δ : I → ℝ → Fin 3 → ℝ} (hδ : IsDrawing ends p δ)
    (hδC : {y ∈ C | ‖y‖ = 1} = ⋃ i, δ i '' Icc (-1) 1) {p' : V → E} {γ : I → ℝ → E}
    (hγ : IsDrawing ends p' γ) (hγB : baseSet (starComplex L q) q = ⋃ i, γ i '' Icc (-1) 1)
    {x : L.space} (hx : 0 < bary L q x) :
    ∃ (U : Set C) (e : U → L.space) (y : U), IsOpen U ∧ IsOpenEmbedding e ∧ e y = x := by
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  let P := I × (Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1)
  have hδ' : ∀ i, ∀ u ∈ Icc (-1 : ℝ) 1, δ i u ∈ C ∧ ‖δ i u‖ = 1 := fun i u hu ↦
    hδC.superset (mem_iUnion.2 ⟨i, u, hu, rfl⟩)
  have hγ' : ∀ i, ∀ u ∈ Icc (-1 : ℝ) 1, γ i u ∈ baseSet (starComplex L q) q := fun i u hu ↦
    hγB.superset (mem_iUnion.2 ⟨i, u, hu, rfl⟩)
  let F : P → m := fun a ↦ ⟨a.2.2.1 • δ a.1 a.2.1, by
    obtain ⟨h1, h2⟩ := hδ' a.1 a.2.1 a.2.1.2
    refine hmC ▸ ⟨hCs _ h1 _ a.2.2.2.1, ?_⟩
    rw [mem_closedBall_zero_iff, norm_smul, h2, mul_one, Real.norm_of_nonneg a.2.2.2.1]
    exact a.2.2.2.2⟩
  have hG := fun a : P ↦ add_smul_mem_starComplex (hγ' a.1 a.2.1 a.2.1.2) a.2.2.2
  let G : P → L.space := fun a ↦ ⟨q + a.2.2.1 • (γ a.1 a.2.1 - q),
    starComplex_space_subset (hG a).1⟩
  have hFn : ∀ a, ‖(F a).1‖ = a.2.2.1 := fun a ↦ by
    rw [norm_smul, (hδ' a.1 a.2.1 a.2.1.2).2, mul_one, Real.norm_of_nonneg a.2.2.2.1]
  have hGb : ∀ a, bary L q (G a) = 1 - a.2.2.1 := fun a ↦ (hG a).2
  have hFc : Continuous F := continuous_prod_of_discrete_left.2 fun i ↦ by
    have := (hδ.continuousOn i).domRestrict
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_snd).smul (this.comp continuous_fst)
  have hGc : Continuous G := continuous_prod_of_discrete_left.2 fun i ↦ by
    have := (hγ.continuousOn i).domRestrict
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.add ((continuous_subtype_val.comp continuous_snd).smul
      ((this.comp continuous_fst).sub continuous_const))
  have hfib : ∀ a b, F a = F b ↔ G a = G b := fun a b ↦ by
    constructor <;> intro hab
    · have hs : a.2.2.1 = b.2.2.1 := by rw [← hFn, ← hFn, hab]
      refine Subtype.ext ?_
      show q + a.2.2.1 • (γ a.1 a.2.1 - q) = q + b.2.2.1 • (γ b.1 b.2.1 - q)
      rw [← hs]
      rcases eq_or_ne a.2.2.1 0 with h0 | h0
      · rw [h0, zero_smul, zero_smul]
      · have h1 : a.2.2.1 • δ a.1 a.2.1 = a.2.2.1 • δ b.1 b.2.1 :=
          (congrArg Subtype.val hab).trans (by rw [hs])
        rw [(hδ.eq_iff hγ a.2.1.2 b.2.1.2).1 (smul_right_injective _ h0 h1)]
    · have hs : a.2.2.1 = b.2.2.1 := by
        have := hGb a
        rw [hab, hGb] at this
        linarith
      refine Subtype.ext ?_
      show a.2.2.1 • δ a.1 a.2.1 = b.2.2.1 • δ b.1 b.2.1
      rw [← hs]
      rcases eq_or_ne a.2.2.1 0 with h0 | h0
      · rw [h0, zero_smul, zero_smul]
      · have h1 : q + a.2.2.1 • (γ a.1 a.2.1 - q) = q + a.2.2.1 • (γ b.1 b.2.1 - q) :=
          (congrArg Subtype.val hab).trans (by rw [hs])
        rw [(hδ.eq_iff hγ a.2.1.2 b.2.1.2).2
          (sub_left_injective (smul_right_injective _ h0 (add_left_cancel h1)))]
  have hFs : Function.Surjective F := fun y ↦ by
    have hy : y.1 ∈ C ∩ closedBall 0 1 := hmC ▸ y.2
    rcases eq_or_ne y.1 0 with h0 | h0
    · refine ⟨(Classical.arbitrary I, ⟨1, by simp⟩, ⟨0, by simp⟩), Subtype.ext ?_⟩
      exact (zero_smul ℝ _).trans h0.symm
    · have hn : 0 < ‖y.1‖ := norm_pos_iff.2 h0
      obtain ⟨i, u, hu, hiu⟩ := mem_iUnion.1 (hδC.subset
        (show ‖y.1‖⁻¹ • y.1 ∈ {y ∈ C | ‖y‖ = 1} from ⟨hCs _ hy.1 _ (by positivity), by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩))
      refine ⟨(i, ⟨u, hu⟩, ⟨‖y.1‖, hn.le, mem_closedBall_zero_iff.1 hy.2⟩), Subtype.ext ?_⟩
      show ‖y.1‖ • δ i u = y.1
      rw [hiu, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have : CompactSpace m := isCompact_iff_compactSpace.1 hm.isCompact
  have hquot : IsQuotientMap F := hFc.isClosedMap.isQuotientMap hFc hFs
  choose r hr using hFs
  let f : m → L.space := G ∘ r
  have hfF : f ∘ F = G := funext fun a ↦ (hfib _ _).1 (hr (F a))
  have hfc : Continuous f := hquot.continuous_iff.2 (hfF ▸ hGc)
  have hfi : Function.Injective f := fun y z h ↦ by
    rw [← hr y, ← hr z]
    exact (hfib _ _).2 h
  have hfb : ∀ y, bary L q (f y) = 1 - ‖y.1‖ := fun y ↦ by
    rw [show ‖y.1‖ = (r y).2.2.1 by rw [← hFn, hr]]
    exact hGb (r y)
  have hfx : ∀ z : L.space, 0 < bary L q z → ∃ y, f y = z := fun z hz ↦ by
    suffices ∃ a, G a = z from let ⟨a, ha⟩ := this; ⟨F a, (congrFun hfF a).trans ha⟩
    rcases (bary_le_one (v := q) z.2).eq_or_lt with h1 | h1
    · refine ⟨(Classical.arbitrary I, ⟨1, by simp⟩, ⟨0, by simp⟩), Subtype.ext ?_⟩
      show q + (0 : ℝ) • _ = z.1
      rw [zero_smul, add_zero, eq_of_bary_eq_one z.2 h1]
    · obtain ⟨i, u, hu, hiu⟩ := mem_iUnion.1 (hγB.subset
        (exists_base_of_bary (mem_starComplex_of_bary_pos z.2 hz) h1))
      refine ⟨(i, ⟨u, hu⟩, ⟨1 - bary L q z, by linarith, by linarith⟩), Subtype.ext ?_⟩
      show q + (1 - bary L q z) • (γ i u - q) = z.1
      rw [hiu, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (by linarith), one_smul,
        add_sub_cancel]
  let U : Set C := {y | ‖y.1‖ < 1}
  let ι : U → m := fun y ↦ ⟨y.1.1, hmC ▸ ⟨y.1.2, mem_closedBall_zero_iff.2 y.2.le⟩⟩
  have hι : IsEmbedding ι := IsEmbedding.of_comp (g := Subtype.val)
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
    continuous_subtype_val (show IsEmbedding fun y : U ↦ y.1.1 from
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  have hU : ∀ z : L.space, 0 < bary L q z → ∃ y : U, f (ι y) = z := fun z hz ↦ by
    obtain ⟨y, rfl⟩ := hfx z hz
    rw [hfb] at hz
    exact ⟨⟨⟨y.1, (hmC ▸ y.2 : y.1 ∈ C ∩ closedBall 0 1).1⟩, sub_pos.1 hz⟩, rfl⟩
  obtain ⟨y, hy⟩ := hU x hx
  refine ⟨U, f ∘ ι, y, isOpen_lt (by fun_prop) continuous_const,
    ⟨(hfc.isClosedEmbedding hfi).isEmbedding.comp hι, ?_⟩, hy⟩
  rw [show range (f ∘ ι) = {z : L.space | 0 < bary L q z} from Subset.antisymm
    (range_subset_iff.2 fun y ↦ by
      rw [mem_ofPred_eq, Function.comp_apply, hfb]
      exact sub_pos.2 y.2) fun z hz ↦ hU z hz]
  exact isOpen_lt continuous_const (continuousOn_bary hL q).domRestrict

omit [DecidableEq E] [FiniteDimensional ℝ E] in
/-- A point that a chart carries to a point of some kind is of this kind. -/
theorem kind_of_chart {C m : Set (Fin 3 → ℝ)} (hm : IsConeModel m) {U : Set C} {e : U → L.space}
    (hU : IsOpen U) (he : IsOpenEmbedding e) {y : U} (hy : IsSpinePointOfKind C m y.1) :
    IsSpinePointOfKind L.space m (e y) :=
  (kind_openEmbedding_iff he hm y).2
    ((kind_openEmbedding_iff hU.isOpenEmbedding_subtypeVal hm y).1 hy)

/-- The centre of the vertex model is a vertex of the cone. -/
theorem vertexCone_apex {y : space} (hy : y.1 = 0) : IsSpinePointOfKind space vertexCone y := by
  have hsub : vertexCone ⊆ space := vertexCone_eq ▸ inter_subset_left
  refine kind_of_map isConeModel_vertexCone (inclusion hsub) (continuous_inclusion hsub)
    (inclusion_injective hsub) (Subtype.ext hy.symm) ?_
  refine Filter.mem_of_superset (Metric.ball_mem_nhds y one_pos) fun z hz ↦ ?_
  rw [Metric.mem_ball, Subtype.dist_eq, hy, dist_zero_right] at hz
  exact ⟨⟨z.1, vertexCone_eq ▸ ⟨z.2, mem_closedBall_zero_iff.2 hz.le⟩⟩, rfl⟩

/-- When the link of a vertex is a circle, a circle with a diameter or the edges of a tetrahedron,
the points of the open star of the vertex look like points of a simple polyhedron. -/
theorem isSpinePoint_of_isSimpleLink (hL : L.faces.Finite)
    (h : IsSimpleLink (baseSet (starComplex L q) q)) {x : L.space} (hx : 0 < bary L q x) :
    IsSpinePointOfKind L.space disc x ∨ IsSpinePointOfKind L.space tripleLine x ∨
      IsSpinePointOfKind L.space vertexCone x := by
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · obtain ⟨e₀⟩ := nonempty_homeomorph_circle
    obtain ⟨p, γ, hγ, hγB⟩ := exists_drawing_of_homeomorph isDrawing_circle
      (fun a ↦ ⟨0, by fin_cases a <;> simp⟩) (e₀.symm.trans e.symm)
    obtain ⟨U, e, y, hU, he, rfl⟩ := exists_chart hL isConeModel_disc disc_eq_discPlane
      (fun y hy s _ ↦ by simp [discPlane, show y 2 = 0 from hy]) exists_drawing_disc.1
      exists_drawing_disc.2 hγ hγB hx
    exact Or.inl (kind_of_chart isConeModel_disc hU he (disc_of_discPlane _))
  · obtain ⟨p, γ, hγ, hγB⟩ := exists_drawing_of_homeomorph isDrawing_halfCircle
      (fun a ↦ ⟨0, by fin_cases a <;> simp⟩)
      ((Homeomorph.setCongr circleWithDiameter_eq.symm).trans e.symm)
    obtain ⟨U, e, y, hU, he, rfl⟩ := exists_chart hL isConeModel_tripleLine tripleLine_eq
      (fun _ ⟨t, k, s, hs, h⟩ c hc ↦ ⟨c * t, k, c * s, by positivity,
        by rw [h, smul_add, smul_smul, smul_smul]⟩) exists_drawing_tripleLine.1
      exists_drawing_tripleLine.2 hγ hγB hx
    obtain ⟨t, k, s, hs, hy⟩ := y.1.2
    rcases hs.eq_or_lt with rfl | hs
    · refine Or.inr (Or.inl (kind_of_chart isConeModel_tripleLine hU he
        (Checks.SpineVertices.tripleLine_of_axis _ ?_)))
      rw [hy, apply_zero_wing, zero_smul, add_zero]
    · exact Or.inl (kind_of_chart isConeModel_disc hU he (disc_off_axis _ hs hy))
  · obtain ⟨p, γ, hγ, hγB⟩ := exists_drawing_of_homeomorph isDrawing_tetrahedron
      (fun a ↦ by fin_cases a <;> [exact ⟨⟨(0, 1), by decide⟩, by decide⟩;
        exact ⟨⟨(0, 1), by decide⟩, by decide⟩; exact ⟨⟨(0, 2), by decide⟩, by decide⟩;
        exact ⟨⟨(0, 3), by decide⟩, by decide⟩])
      ((Homeomorph.setCongr tetrahedralGraph_eq.symm).trans e.symm)
    have : Nonempty {i : Fin 4 × Fin 4 // i.1 < i.2} := ⟨⟨(0, 1), by decide⟩⟩
    obtain ⟨U, e, y, hU, he, rfl⟩ := exists_chart hL isConeModel_vertexCone vertexCone_eq
      (fun y hy s hs ↦ smul_mem hs hy) exists_drawing_vertexCone.1
      exists_drawing_vertexCone.2 hγ hγB hx
    obtain ⟨i, j, hij, hi, hj, -, hy⟩ := exists_eq_weight y.1.2
    rcases hi.eq_or_lt with hi | hi <;> rcases hj.eq_or_lt with hj | hj
    · refine Or.inr (Or.inr (kind_of_chart isConeModel_vertexCone hU he (vertexCone_apex ?_)))
      rw [hy, ← hi, ← hj, zero_smul, zero_smul, add_zero]
    · refine Or.inr (Or.inl (kind_of_chart isConeModel_tripleLine hU he ?_))
      rw [show y.1 = onRay hj.le j from Subtype.ext (hy.trans (by
        rw [← hi, zero_smul, zero_add]; rfl))]
      exact tripleLine_onRay hj j
    · refine Or.inr (Or.inl (kind_of_chart isConeModel_tripleLine hU he ?_))
      rw [show y.1 = onRay hi.le i from Subtype.ext (hy.trans (by
        rw [← hj, zero_smul, add_zero]; rfl))]
      exact tripleLine_onRay hi i
    · exact Or.inl (kind_of_chart isConeModel_disc hU he (disc_of_pos y.1 hij hi hj))

/-- A finite complex with a face in which the link of every vertex is a circle, a circle with a
diameter or the edges of a tetrahedron has a simple polyhedron as space. -/
theorem isSimpleSpine_of_isSimpleLink (hL : L.faces.Finite) (hne : L.faces.Nonempty)
    (h : ∀ q, {q} ∈ L.faces → IsSimpleLink (baseSet (starComplex L q) q)) :
    IsSimpleSpine L.space := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨q, hq⟩ := L.nonempty_of_mem_faces hs
  refine ⟨⟨⟨q, L.convexHull_subset_space hs (subset_convexHull ℝ _ hq)⟩⟩,
    isCompact_iff_compactSpace.1 (hL.isCompact_biUnion fun s _ ↦
      s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)), inferInstance, fun x ↦ ?_⟩
  obtain ⟨s, hs, hxs⟩ := Canon.exists_face_mem_openFace L x.2
  obtain ⟨q, hq⟩ := L.nonempty_of_mem_faces hs
  exact isSpinePoint_of_isSimpleLink hL
    (h q (L.down_closed hs (Finset.singleton_subset_iff.2 hq) (by simp)))
    ((Canon.bary_pos_iff hs hxs q).2 hq)

omit [FiniteDimensional ℝ E] in
/-- The link of a vertex of a spine complex is a circle, a circle with a diameter or the edges of a
tetrahedron. -/
theorem isSimpleLink (h : IsSpineComplex L) (hq : {q} ∈ L.faces) :
    IsSimpleLink (baseSet (starComplex L q) q) := by
  obtain ⟨n, hn⟩ := h.link q hq
  have hΓ : ∀ e ∈ linkEdges h.finite q, e ∈ L.faces ∧ e.card = 2 := fun e he ↦ by
    obtain ⟨-, hc, hf⟩ := (mem_linkEdges h.finite).1 he
    exact ⟨L.down_closed hf (Finset.subset_insert q e) (Finset.card_pos.1 (by omega)), hc⟩
  rw [baseSet_eq_edgeSpace h]
  rcases hn.count with rfl | rfl | rfl
  exacts [.inl ((isSpineLink_zero_iff_edgeSpace hΓ).1 hn),
    .inr (.inl ((isSpineLink_two_iff_edgeSpace hΓ).1 hn)),
    .inr (.inr ((isSpineLink_four_iff_edgeSpace hΓ).1 hn))]

/-- The space of a spine complex with a face is a simple polyhedron in the official sense. -/
theorem isSimpleSpine (h : IsSpineComplex L) (hne : L.faces.Nonempty) : IsSimpleSpine L.space :=
  isSimpleSpine_of_isSimpleLink h.finite hne fun _ ↦ isSimpleLink h

/-- **Spine complexes are the triangulations of simple polyhedra**: a complex with a face in a
finite-dimensional space is a spine complex in the sense of the proofs exactly when it is finite and
its space is a simple polyhedron in the official sense. -/
theorem isSpineComplex_iff :
    IsSpineComplex L ∧ L.faces.Nonempty ↔ L.faces.Finite ∧ IsSimpleSpine L.space := by
  refine ⟨fun h ↦ ⟨h.1.finite, isSimpleSpine h.1 h.2⟩,
    fun h ↦ ⟨isSpineComplex_of_isSimpleSpine h.1 h.2, ?_⟩⟩
  obtain ⟨x⟩ := h.2.1
  obtain ⟨s, hs, -⟩ := SimplicialComplex.mem_space_iff.1 x.2
  exact ⟨s, hs⟩

end Published2.Links.SpineComplex

end
