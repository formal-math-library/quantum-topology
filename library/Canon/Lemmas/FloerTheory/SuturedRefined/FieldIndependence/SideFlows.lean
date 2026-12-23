/-
The flows of two aligned diagrams on the lower side and the compact part where they may differ.
-/
import Canon.Lemmas.Surface.CircleBands
import Canon.Lemmas.Surface.OpenTrivialisation
import Canon.Lemmas.Sutured.CappedDiagram.Basic
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.AlignedFlows
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Holonomy
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.SideLift
import Canon.Lemmas.Sutured.GeneratorSpinc.LowerSpinor
import Canon.Lemmas.Sutured.GeneratorSpinc.SameHeight
import Canon.Lemmas.Sutured.Spinc.RelBoundary

/-!
# The lower sides of two aligned diagrams

Two aligned diagrams have flows on the lower side that are their fields above a low level.  The
orbits between this level and the surface are the same over the outside of a compact part of the
surface, which holds bands about the lower circles and whose complement has no component with
compact closure.  Along the segment the two fields do not cancel below the level, at the boundary,
on the surface and on these orbits.

## Main definitions

* `FarFloer.Sutured.SideData D D'`: the flows, the level, the bands and the compact part.

## Main results

* `FarFloer.Sutured.exists_isDiagramFlow_ge`: flows that are the field up to a given level.
* `FarFloer.Sutured.exists_sideData`: aligned diagrams have such data.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology Sutured

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ}

/-- A diagram has a flow that is its field up to any level below the top. -/
theorem exists_isDiagramFlow_ge (D : BalancedDiagram γ) {s₀ : ℝ} (hs₀ : s₀ < 1) :
    ∃ v Θ s, s₀ ≤ s ∧ CountedSpinc.IsDiagramFlow D v Θ s := by
  have hgl := D.isGradientLike
  have hT : (range D.lowerZero ∪ range D.upperZero).Finite :=
    (finite_range _).union (finite_range _)
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s ∧ s₀ ≤ s ∧
      ∀ q ∈ range D.lowerZero ∪ range D.upperZero, |D.height q| < s :=
    Filter.Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)) <|
      Filter.Eventually.and (nhdsWithin_le_nhds (Ici_mem_nhds hs₀))
        (hT.eventually_all.2 fun q hq => nhdsWithin_le_nhds
          (eventually_gt_nhds (hgl.abs_lt_one_of_zero ((hgl.2.2.2.1 q).2 hq))))
  obtain ⟨s, ⟨h0, hs0, hs⟩, h1⟩ := (hev.and eventually_mem_nhdsWithin).exists
  obtain ⟨v, Θ, h, hvw, hv0⟩ :=
    hgl.exists_heightFlow D.tori_eq_empty h0.le h1 fun q => hgl.abs_lt_one_of_zero
  exact ⟨v, Θ, s, hs0, h, h0, hvw, fun q hq => hs q ((hgl.2.2.2.1 q).1 hq), hv0⟩

/-- The flow of a diagram is a side flow of its lower side. -/
theorem isSideFlow_of_isDiagramFlow {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {Θ : ℝ → M → M} {s : ℝ}
    (h : CountedSpinc.IsDiagramFlow D v Θ s) :
    Slides.IsSideFlow D.inclusion D.lower D.lowerZero v D.height Θ := by
  obtain ⟨-, hz⟩ := D.saddles_of_isDiagramFlow h
  have hlz := D.isGradientLike.2.2.2.2.1
  refine ⟨h.flow, D.isEmbedding, D.range_inclusion, hz, fun i => (hlz i).1.1, fun i => (hlz i).2,
    D.frequently_height_lt_lowerZero, fun i => (D.lower_isSmoothEmbedding i).isEmbedding,
    D.lower_pairwise_disjoint, fun i => ?_⟩
  rw [D.range_lower i, D.range_inclusion, ← h.flow.ascendingTrace_eq h.pos.le h.eq_field
    (fun c t hc => D.isGradientLike.mfderiv_nonneg_of_curve hc)
    (h.abs_height_lt _ ((D.isGradientLike.2.2.2.1 _).2 (Or.inl (mem_range_self i)))).le]
  exact Set.ext fun q => and_assoc

/-- The surface lies in the interior at height zero. -/
theorem inclusion_mem (D : BalancedDiagram γ) (z : D.Surface) :
    D.inclusion z ∈ (𝓡∂ 3).interior M ∧ D.height (D.inclusion z) = 0 :=
  D.range_inclusion.subset (mem_range_self z)

/-- A compact set lies inside another whose complement has no component with compact closure. -/
theorem exists_filled {S : Type*} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [LocallyConnectedSpace S] (hS : ∀ x : S, ¬ IsCompact (connectedComponent x)) {K : Set S}
    (hK : IsCompact K) : ∃ L : Set S, IsCompact L ∧ K ⊆ interior L ∧
      ∀ x ∉ L, ¬ IsCompact (closure (connectedComponentIn Lᶜ x)) := by
  obtain ⟨K₁, hK₁, hKK₁⟩ := exists_compact_superset hK
  obtain ⟨L₀, hL₀, hK₁L₀, hL₀c⟩ := Surface.exists_compact_forall_not_isCompact_component hS hK₁
  have hKo : IsOpen K₁ᶜ := hK₁.isClosed.isOpen_compl
  set B : Set S := {x | x ∈ K₁ᶜ ∧ ¬ IsCompact (closure (connectedComponentIn K₁ᶜ x))}
  have hBc : ∀ x ∈ B, connectedComponentIn K₁ᶜ x ⊆ B := fun x hx y hy =>
    ⟨connectedComponentIn_subset _ _ hy, by rw [← connectedComponentIn_eq hy]; exact hx.2⟩
  have hB : IsOpen B := isOpen_iff_forall_mem_open.2 fun x hx =>
    ⟨_, hBc x hx, hKo.connectedComponentIn, mem_connectedComponentIn hx.1⟩
  refine ⟨Bᶜ, hL₀.of_isClosed_subset hB.isClosed_compl fun x hx => by_contra fun h =>
    hx ⟨fun h' => h (hK₁L₀ h'), hL₀c x h⟩,
    hKK₁.trans (interior_mono fun x hx h => h.1 hx), fun x hx => ?_⟩
  rw [notMem_compl_iff] at hx
  rw [compl_compl]
  intro hc
  refine hx.2 (hc.of_isClosed_subset isClosed_closure (closure_mono ?_))
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hx.1) (hBc x hx)

/-- The flows of two diagrams with one lower side, a low level, bands about the lower circles and
a compact part of the surface over whose outside the orbits above the level agree. -/
structure SideData (D D' : BalancedDiagram γ) where
  /-- The field of the flow of the first diagram. -/
  v : ∀ q : M, TangentSpace (𝓡∂ 3) q
  /-- The field of the flow of the second diagram. -/
  v' : ∀ q : M, TangentSpace (𝓡∂ 3) q
  /-- The flow of the first diagram. -/
  Θ : ℝ → M → M
  /-- The flow of the second diagram. -/
  Θ' : ℝ → M → M
  /-- The zeros of the second diagram, numbered by the circles of the first. -/
  a' : Fin D.size → M
  /-- The low level. -/
  c : ℝ
  /-- The level below which the heights agree. -/
  b : ℝ
  /-- The bands. -/
  band : Fin D.size → Circle × ℝ → D.Surface
  /-- An open set meeting the surface in the middle parts of the bands. -/
  nearCircles : Set M
  /-- The compact part of the surface. -/
  core : Set D.Surface
  /-- An open set meeting the surface in the interior of the compact part. -/
  nearCore : Set M
  /-- The flow of the first diagram is a side flow. -/
  side : Slides.IsSideFlow D.inclusion D.lower D.lowerZero v D.height Θ
  /-- So is that of the second, over the same surface and circles. -/
  side' : Slides.IsSideFlow D.inclusion D.lower a' v' D'.height Θ'
  /-- The zeros of the second flow are those of the diagram. -/
  range_zero : range a' = range D'.lowerZero
  /-- The zeros of the first flow are saddles. -/
  saddle : ∀ i, ∃ k Φ, IsSaddleChart v (D.lowerZero i) k Φ
  /-- So are those of the second. -/
  saddle' : ∀ i, ∃ k Φ, IsSaddleChart v' (a' i) k Φ
  /-- The level is above the bottom. -/
  neg_one_lt : -1 < c
  /-- The level is below the other level. -/
  lt_b : c < b
  /-- The other level is below the middle. -/
  b_neg : b < 0
  /-- The zeros of the first lie above. -/
  b_lt : ∀ i, b < D.height (D.lowerZero i)
  /-- So do those of the second. -/
  b_lt' : ∀ i, b < D'.height (a' i)
  /-- The heights agree at the bottom. -/
  bottom : ∀ q, D.height q ≤ b ∨ D'.height q ≤ b → D'.height q = D.height q
  /-- Above the level the first flow follows the field. -/
  eq_field : ∀ q, c ≤ D.height q → D.height q ≤ 0 → v q = D.field q
  /-- So does the second. -/
  eq_field' : ∀ q, c ≤ D.height q → D.height q ≤ 0 → v' q = D'.field q
  /-- One lower side. -/
  height_nonpos : ∀ q, D'.height q ≤ 0 ↔ D.height q ≤ 0
  /-- The bands are open embedded. -/
  band_isOpenEmbedding : ∀ k, IsOpenEmbedding (band k)
  /-- The bands are disjoint. -/
  band_disjoint : Pairwise fun i j => Disjoint (range (band i)) (range (band j))
  /-- Their cores are the circles. -/
  band_core : ∀ k z, band k (z, 0) = D.lower k z
  /-- The set near the circles is open. -/
  isOpen_nearCircles : IsOpen nearCircles
  /-- It meets the surface in the middle parts of the bands. -/
  preimage_nearCircles :
    D.inclusion ⁻¹' nearCircles = ⋃ k, band k '' univ ×ˢ Ioo (-1 : ℝ) 1
  /-- The part is compact. -/
  isCompact_core : IsCompact core
  /-- It holds the bands. -/
  band_subset : ∀ k, band k '' univ ×ˢ Icc (-2 : ℝ) 2 ⊆ core
  /-- Its complement has no component with compact closure. -/
  filled : ∀ z ∉ core, ¬ IsCompact (closure (connectedComponentIn coreᶜ z))
  /-- The set near the part is open. -/
  isOpen_nearCore : IsOpen nearCore
  /-- It meets the surface in the interior of the part. -/
  preimage_nearCore : D.inclusion ⁻¹' nearCore = interior core
  /-- Over the outside the orbits above the level agree. -/
  agree : ∀ z ∉ interior core, ∀ t, c ≤ D.height (Θ t (D.inclusion z)) →
    D.height (Θ t (D.inclusion z)) ≤ 0 → Θ' t (D.inclusion z) = Θ t (D.inclusion z) ∧
      D'.field (Θ t (D.inclusion z)) = D.field (Θ t (D.inclusion z))

/-- **The data.**  Two aligned diagrams have such data. -/
theorem exists_sideData {c : ℝ} (h : D.IsAligned D' c) : Nonempty (SideData D D') := by
  classical
  have hgc := D.isGradientLike.2.1.continuous
  obtain ⟨W, hW, hbW, hWe⟩ := h.boundary
  have hc0 := h.neg
  -- a lower level, where the boundary is still in the open set
  obtain ⟨c₁, hc₁, hc₁c, hc₁W⟩ : ∃ c₁, -1 < c₁ ∧ c₁ < c ∧
      ∀ q ∈ (𝓡∂ 3).boundary M, c₁ ≤ D.height q → D.height q ≤ 0 → q ∈ W := by
    have hC : IsCompact (((𝓡∂ 3).boundary M ∩ {q | D.height q ≤ c}) \ W) :=
      ((Brouwer.isClosed_manifoldBoundary (𝓡∂ 3)).inter
        (isClosed_le hgc continuous_const)).isCompact.diff hW
    have hlt : ∀ q ∈ ((𝓡∂ 3).boundary M ∩ {q | D.height q ≤ c}) \ W, D.height q < c := fun q hq =>
      lt_of_le_of_ne hq.1.2 fun e => hq.2 (hbW ⟨hq.1.1, e.ge, e.le.trans (by linarith)⟩)
    have hev : ∀ᶠ c₁ in 𝓝[<] c, -1 < c₁ ∧
        ∀ q ∈ ((𝓡∂ 3).boundary M ∩ {q | D.height q ≤ c}) \ W, D.height q < c₁ := by
      refine Filter.Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds h.neg_one_lt)) ?_
      rcases (((𝓡∂ 3).boundary M ∩ {q | D.height q ≤ c}) \ W).eq_empty_or_nonempty with e | hne
      · simp [e]
      · obtain ⟨m, hm, hmax⟩ := hC.exists_isMaxOn hne hgc.continuousOn
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (hlt m hm))] with x hx q hq
        exact (hmax hq).trans_lt hx
    obtain ⟨c₁, ⟨h1, h2⟩, h3⟩ := (hev.and eventually_mem_nhdsWithin).exists
    refine ⟨c₁, h1, h3, fun q hq hq1 hq0 => ?_⟩
    rcases le_total c (D.height q) with hc' | hc'
    · exact hbW ⟨hq, hc', hq0.trans (by linarith)⟩
    · exact by_contra fun hqW => (h2 q ⟨⟨hq, hc'⟩, hqW⟩).not_ge hq1
  -- the flows
  obtain ⟨v, Θ, s, hs, hF⟩ := exists_isDiagramFlow_ge D (s₀ := -c₁) (by linarith)
  obtain ⟨v', Θ', s', hs', hF'⟩ := exists_isDiagramFlow_ge D' (s₀ := -c₁) (by linarith)
  have H := isSideFlow_of_isDiagramFlow hF
  obtain ⟨e, H'⟩ := h.exists_sideFlow (isSideFlow_of_isDiagramFlow hF')
  have hsad := (D.saddles_of_isDiagramFlow hF).1
  have hsad' := (D'.saddles_of_isDiagramFlow hF').1
  have hv : ∀ q, c₁ ≤ D.height q → D.height q ≤ 0 → v q = D.field q := fun q h1 h0 =>
    hF.eq_field q (abs_le.2 ⟨by linarith, by linarith⟩)
  have hnp := h.height_nonpos_iff
  have hv' : ∀ q, c₁ ≤ D.height q → D.height q ≤ 0 → v' q = D'.field q := fun q h1 h0 => by
    refine hF'.eq_field q (abs_le.2 ⟨?_, by linarith [(hnp q).2 h0]⟩)
    by_contra hlt
    linarith [h.bottom q (Or.inr (by linarith))]
  -- the bands and the part where the orbits may differ
  obtain ⟨G, hG, hGd, hG0⟩ :=
    Surface.exists_bands D.lower_isSmoothEmbedding D.lower_pairwise_disjoint
  obtain ⟨O, hO, hOe⟩ := D.isEmbedding.isInducing.isOpen_iff.1
    (isOpen_iUnion fun k => (hG k).isOpenMap _
      ((isOpen_univ (X := Circle)).prod (isOpen_Ioo (a := (-1 : ℝ)) (b := 1))))
  have hCO : ∀ i, D.inclusion '' range (D.lower i) ⊆ O := fun i => by
    rw [image_subset_iff, hOe]
    rintro _ ⟨z, rfl⟩
    exact mem_iUnion.2 ⟨i, (z, 0), ⟨mem_univ _, by norm_num⟩, hG0 i z⟩
  set Bad : Set M := {q | c₁ ≤ D.height q ∧ D.height q ≤ 0 ∧ q ∉ W} ∩
    {q | D.height q ≤ 0 ∧
      (D.height q ≤ -1 ∨ q ∈ (𝓡∂ 3).boundary M ∨ ∃ t, D.height (Θ t q) = 0 ∧ Θ t q ∉ O)}
  have hBad : IsCompact Bad :=
    (((isClosed_le continuous_const hgc).inter ((isClosed_le hgc continuous_const).inter
      hW.isClosed_compl)).inter (H.isClosed_outside hO hCO)).isCompact
  have hcr : ∀ q ∈ Bad, q ∈ (𝓡∂ 3).interior M ∧ v q ≠ 0 ∧ ∃ t, D.height (Θ t q) = 0 := by
    rintro q ⟨⟨h1, h0, hqW⟩, hq⟩
    have hqi : q ∈ (𝓡∂ 3).interior M := by
      rw [← ModelWithCorners.compl_boundary]
      exact fun hb => hqW (hc₁W q hb h1 h0)
    refine ⟨hqi, (H.notMem_range_outside (fun i => (abs_lt.1
      (hF.flow.abs_lt_one _ (H.mem_interior i))).1) hq hqi).1, ?_⟩
    rcases hq.2 with h' | h' | ⟨t, ht, -⟩
    · linarith
    · exact absurd h' (by rwa [← ModelWithCorners.compl_interior, notMem_compl_iff])
    · exact ⟨t, ht⟩
  have hcont : ContinuousOn (levelPoint D.height Θ 0) Bad := fun q hq =>
    (hF.flow.continuousAt_flow_levelTime (hcr q hq).2.1 (hcr q hq).2.2).continuousWithinAt
  have hpre : IsCompact (D.inclusion ⁻¹' (levelPoint D.height Θ 0 '' Bad)) := by
    rw [D.isEmbedding.isInducing.isCompact_iff, image_preimage_eq_of_subset]
    · exact hBad.image_of_continuousOn hcont
    · rintro _ ⟨q, hq, rfl⟩
      exact D.range_inclusion.symm.subset ⟨hF.flow.levelPoint_mem_interior (hcr q hq).1,
        IsHeightFlow.height_levelPoint (hcr q hq).2.2⟩
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have := D.isEmbedding.t2Space
  obtain ⟨L, hL, hKL, hfill⟩ := exists_filled D.not_isCompact_connectedComponent
    ((isCompact_iUnion fun k => (isCompact_univ.prod (isCompact_Icc (a := (-2 : ℝ))
      (b := 2))).image (hG k).continuous).union hpre)
  obtain ⟨O₁, hO₁, hO₁e⟩ := D.isEmbedding.isInducing.isOpen_iff.1 (isOpen_interior (s := L))
  refine ⟨⟨v, v', Θ, Θ', fun i => D'.lowerZero (e i), c₁, c, G, O, L, O₁, H, H',
    e.surjective.range_comp D'.lowerZero, fun i => (hsad i).2.2, fun i => (hsad' (e i)).2.2, hc₁,
      hc₁c, hc0,
    h.lt_lowerZero.1, fun i => h.lt_lowerZero.2 _, h.bottom, hv, hv', hnp, hG, hGd, hG0, hO, hOe,
    hL, fun k => ((subset_iUnion (fun k => G k '' univ ×ˢ Icc (-2 : ℝ) 2) k).trans
      subset_union_left).trans (hKL.trans interior_subset), hfill, hO₁, hO₁e, ?_⟩⟩
  intro z hz t ht1 ht0
  have hzK : z ∉ (⋃ k, G k '' univ ×ˢ Icc (-2 : ℝ) 2) ∪
      D.inclusion ⁻¹' (levelPoint D.height Θ 0 '' Bad) := fun hh => hz (hKL hh)
  obtain ⟨hzi, hz0⟩ := inclusion_mem D z
  have hvz := hF.field_inclusion_ne_zero z
  have hzO : D.inclusion z ∉ O := fun hh => hzK (Or.inl (by
    obtain ⟨k, p, hp, he'⟩ := mem_iUnion.1 (hOe.subset hh)
    exact mem_iUnion.2 ⟨k, p, ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩, he'⟩))
  -- the orbit above the level is in the open set
  have horb : ∀ u, c₁ ≤ D.height (Θ u (D.inclusion z)) → D.height (Θ u (D.inclusion z)) ≤ 0 →
      Θ u (D.inclusion z) ∈ W := fun u h1 h0 => by
    by_contra hu
    have hback : Θ (-u) (Θ u (D.inclusion z)) = D.inclusion z := hF.flow.flow_neg_flow _ _
    have hmem : Θ u (D.inclusion z) ∈ Bad := ⟨⟨h1, h0, hu⟩, h0,
      Or.inr (Or.inr ⟨-u, by rw [hback, hz0], by rw [hback]; exact hzO⟩)⟩
    refine hzK (Or.inr ⟨_, hmem, ?_⟩)
    rw [hF.flow.levelPoint_flow hvz ⟨0, by rw [hF.flow.map_zero, hz0]⟩,
      hF.flow.levelPoint_self hvz hz0]
  refine ⟨?_, hWe _ (horb t ht1 ht0)⟩
  have hmono := hF.flow.strictMono_height hvz
  have ht : t ≤ 0 := hmono.le_iff_le.1 (by simpa [hF.flow.map_zero, hz0] using ht0)
  have hseg : ∀ u ∈ Icc t 0, c₁ ≤ D.height (Θ u (D.inclusion z)) ∧
      D.height (Θ u (D.inclusion z)) ≤ 0 := fun u hu =>
    ⟨ht1.trans (hmono.monotone hu.1), by simpa [hF.flow.map_zero, hz0] using hmono.monotone hu.2⟩
  have hcurve : IsMIntegralCurveOn (fun u => Θ u (D.inclusion z)) v' (Icc t 0) := fun u hu => by
    have he' : v' (Θ u (D.inclusion z)) = v (Θ u (D.inclusion z)) := by
      rw [hv' _ (hseg u hu).1 (hseg u hu).2, hv _ (hseg u hu).1 (hseg u hu).2,
        hWe _ (horb u (hseg u hu).1 (hseg u hu).2)]
    rw [he']
    exact (hF.flow.isMIntegralCurve (D.inclusion z) u).hasMFDerivWithinAt
  have h0 := H'.flow.eq_flow_of_Icc hcurve (right_mem_Icc.2 ht)
  simp only [hF.flow.map_zero, zero_sub] at h0
  have h1 := congrArg (Θ' t) h0
  rwa [H'.flow.flow_flow_neg] at h1

namespace SideData

variable (P : SideData D D') {q : M}

/-- The heights agree at and below the level. -/
theorem height_eq (hq : D.height q ≤ P.b) : D'.height q = D.height q :=
  P.bottom q (Or.inl hq)

/-- The level is below the middle. -/
theorem c_neg : P.c < 0 := P.lt_b.trans P.b_neg

/-- The zeros of the first flow lie above the level. -/
theorem c_lt (i : Fin D.size) : P.c < D.height (D.lowerZero i) := P.lt_b.trans (P.b_lt i)

/-- So do those of the second. -/
theorem c_lt' (i : Fin D.size) : P.c < D'.height (P.a' i) := P.lt_b.trans (P.b_lt' i)

/-- The level sets agree. -/
theorem height_eq_c_iff : D'.height q = P.c ↔ D.height q = P.c :=
  ⟨fun e => (P.bottom q (Or.inr (e.trans_le P.lt_b.le))).symm.trans e,
    fun e => (P.height_eq (e.trans_le P.lt_b.le)).trans e⟩

/-- The circles lie in the set near them. -/
theorem circle_subset (i : Fin D.size) : D.inclusion '' range (D.lower i) ⊆ P.nearCircles := by
  rw [image_subset_iff, P.preimage_nearCircles]
  rintro _ ⟨z, rfl⟩
  exact mem_iUnion.2 ⟨i, (z, 0), ⟨mem_univ _, by norm_num⟩, P.band_core i z⟩

/-- The middle parts of the bands lie in the interior of the part. -/
theorem nearCircles_subset : D.inclusion ⁻¹' P.nearCircles ⊆ interior P.core := by
  rw [P.preimage_nearCircles, iUnion_subset_iff]
  intro k
  refine interior_maximal ((image_mono (prod_mono_right fun t ht => ?_)).trans (P.band_subset k))
    ((P.band_isOpenEmbedding k).isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The circles lie in the set near the part. -/
theorem circle_subset_nearCore (i : Fin D.size) :
    D.inclusion '' range (D.lower i) ⊆ P.nearCore := by
  rw [image_subset_iff, P.preimage_nearCore]
  exact (image_subset_iff.1 (P.circle_subset i)).trans P.nearCircles_subset

/-- Off the set near the circles the points of the surface are off the circles. -/
theorem notMem_circle {z : D.Surface} (hz : D.inclusion z ∉ P.nearCircles) (i : Fin D.size) :
    z ∉ range (D.lower i) := fun h => hz (P.circle_subset i ⟨z, h, rfl⟩)

include P in
/-- On the surface the second field crosses upwards for the first height. -/
theorem height_deriv_pos' (z : D.Surface) :
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (D.inclusion z)
      (D'.field (D.inclusion z))) := by
  obtain ⟨hzi, hz0⟩ := inclusion_mem D z
  set q := D.inclusion z
  have hv' : P.v' q = D'.field q := P.eq_field' q (hz0.ge.trans' P.c_neg.le) hz0.le
  have hv : P.v q = D.field q := P.eq_field q (hz0.ge.trans' P.c_neg.le) hz0.le
  have hvq : P.v q ≠ 0 := P.side.field_ne_zero_of_eq_zero hz0
  have hd : D'.height q = 0 := (P.side'.range_eq.subset (mem_range_self z)).2
  set l := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q
  set l' := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D'.height q
  have h2 : 0 < (show ℝ from l' (P.v' q)) :=
    P.side'.flow.mfderiv_pos q (P.side'.field_ne_zero_of_eq_zero hd)
  have h1 : 0 < (show ℝ from l (P.v q)) := P.side.flow.mfderiv_pos q hvq
  have hkill : ∀ {g : M → ℝ}, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g →
      (∀ x, g (D.inclusion x) = 0) → ∀ V, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion z V)) = 0 := fun {g} hg hg0 V => by
    have h := mfderiv_comp z ((hg q).mdifferentiableAt (by simp))
      ((D.contMDiff z).mdifferentiableAt (by simp))
    rw [show g ∘ D.inclusion = fun _ => (0 : ℝ) from funext hg0, mfderiv_const] at h
    exact (DFunLike.congr_fun h V).symm
  have hk := hkill P.side.flow.contMDiff_height fun x => (inclusion_mem D x).2
  have hk' := hkill P.side'.flow.contMDiff_height fun x =>
    (P.side'.range_eq.subset (mem_range_self x)).2
  have h3 : 0 < (show ℝ from l' (P.v q)) := by
    have hder := P.side.flow.hasDerivAt_height q 0
    have hd' : HasDerivAt (fun t => D'.height (P.Θ t q)) (show ℝ from l' (P.v q)) 0 := by
      have h := Manifold.hasDerivAt_comp_of_hasMFDerivAt (f := D'.height)
        ((P.side'.flow.contMDiff_height (P.Θ 0 q)).mdifferentiableAt (by simp))
        (P.side.flow.isMIntegralCurve q 0)
      have e : ∀ x, x = q → (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D'.height x (P.v x)) =
          (show ℝ from l' (P.v q)) := by
        rintro x rfl
        rfl
      rw [← e _ (P.side.flow.map_zero q)]
      exact h
    have hge : 0 ≤ (show ℝ from l' (P.v q)) := by
      have hlim := hd'.tendsto_slope_zero_left
      refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun t (ht : t < 0) => ?_)
      have hlt : D.height (P.Θ t q) < 0 := by
        have := P.side.flow.strictMono_height hvq ht
        simpa [P.side.flow.map_zero, hz0] using this
      simp only [zero_add, P.side.flow.map_zero, hd, sub_zero, smul_eq_mul]
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 ht.le) ((P.height_nonpos _).2 hlt.le)
    refine hge.lt_of_ne fun e => ?_
    have hp := D.positive z
    rw [← hv, isPositiveFrame_iff_det] at hp
    have hdet := spaceDet_mul_apply l' (P.v q) (P.v' q) _ _ (hk' (1 : ℂ)) (hk' Complex.I)
    have hdet' : frameDet ![P.v q, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion z Complex.I] * (show ℝ from l' (P.v' q)) = 0 := by
      refine hdet.trans ?_
      show _ * (show ℝ from l' (P.v q)) = 0
      rw [← e, mul_zero]
    clear hdet
    rename' hdet' => hdet
    rcases mul_eq_zero.1 hdet with h0 | h0
    · refine hp.ne' ?_
      rw [h0, mul_zero]
    · exact h2.ne' h0
  rw [← hv']
  have hp := D.positive z
  rw [← hv] at hp
  have hp' : IsPositiveFrame o q ![P.v' q, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion z Complex.I] :=
    isPositiveFrame_congr_kernel l' h3 h2 (hk' _) (hk' _) hp
  exact apply_pos_of_isPositiveFrame l h1 (hk _) (hk _) hp hp'

/-- The second field is the positive normal of the surface. -/
theorem positive' (z : D.Surface) : IsPositiveFrame o (D.inclusion z)
    ![P.v' (D.inclusion z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion z Complex.I] := by
  obtain ⟨hzi, hz0⟩ := inclusion_mem D z
  have hv := P.eq_field _ (hz0.ge.trans' P.c_neg.le) hz0.le
  rw [P.eq_field' _ (hz0.ge.trans' P.c_neg.le) hz0.le]
  have hk : ∀ V, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (D.inclusion z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion z V) = 0 := fun V => by
    have h := mfderiv_comp z ((P.side.flow.contMDiff_height _).mdifferentiableAt (by simp))
      ((D.contMDiff z).mdifferentiableAt (by simp))
    rw [show D.height ∘ D.inclusion = fun _ => (0 : ℝ) from
      funext fun x => (inclusion_mem D x).2, mfderiv_const] at h
    exact (DFunLike.congr_fun h V).symm
  refine isPositiveFrame_congr_kernel (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (D.inclusion z)) ?_
    (P.height_deriv_pos' z) (hk _) (hk _) (D.positive z)
  rw [← hv]
  exact P.side.flow.mfderiv_pos _ (P.side.field_ne_zero_of_eq_zero hz0)

include P in
/-- Where neither field vanishes their segment does not, below the level. -/
theorem segment_ne_zero_bottom (hq : D.height q ≤ P.c) (h0 : D.field q ≠ 0) (h0' : D'.field q ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) • D.field q + t • D'.field q ≠ 0 := by
  by_cases hqb : q ∈ (𝓡∂ 3).boundary M
  · exact SuturedManifold.IsBoundaryVector.segment_ne_zero ⟨hqb, by simp [D.tori_eq_empty]⟩
      (D.isGradientLike.2.2.2.2.2.2.2.2 q) h0 (D'.isGradientLike.2.2.2.2.2.2.2.2 q) ht
  have hqi : q ∈ (𝓡∂ 3).interior M := by rwa [← ModelWithCorners.compl_boundary]
  have hev : D'.height =ᶠ[𝓝 q] D.height :=
    ((D.isGradientLike.2.1.continuous.tendsto q).eventually
      (eventually_lt_nhds (hq.trans_lt P.lt_b))).mono fun x hx => P.height_eq hx.le
  have h₁ := D.height_deriv_pos hqi h0
  have h₂ := D'.height_deriv_pos hqi h0'
  rw [hev.mfderiv_eq] at h₂
  intro h
  have h' := congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q) h
  rw [map_add, map_smul, map_smul, map_zero] at h'
  have h'' : (1 - t) * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q (D.field q)) +
      t * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q (D'.field q)) = 0 := h'
  revert h₁ h₂ h''
  generalize (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q (D.field q)) = A
  generalize (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q (D'.field q)) = B
  intro h₁ h₂ h''
  rcases ht.2.lt_or_eq with h1 | h1
  · nlinarith [mul_pos (sub_pos.2 h1) h₁, mul_nonneg ht.1 h₂.le]
  · subst h1
    linarith

end SideData

end FarFloer.Sutured

end
