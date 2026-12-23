/-
The equation of the map on the glued surface of two merging sheets of a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueEquation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleGlueFacts
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleZeroDisc

/-!
# The equation on the glued surface of two merging sheets of a twisted curve

At a matched zero near no merging what the twist makes of the map of the glued surface solves the
equation of a curve along every section of its projection off finitely many values: off the rims of
the two discs it is what the twist makes of the map of the model over the deformed projection, and
on the discs and on the piece, where nothing moves, the map is holomorphic in the chart at the
puncture.

## Main results

* `BorderedFloer.Isotopy.East.DoublePair.eventually_isSurfaceCurveOn_gluedCurve`: the equation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis EuclideanHalfSpace
open StableMappingClass.Moduli BorderedRiemannSurface DiscBranchedCover CauchyTransform

open private isSurfaceCurveOn_of_local exists_isSurfaceCurveOn_section sheetParts
  isClosed_sheetParts lt_norm_coordOf sheet_notMem_sheetParts target_of_lt exists_curve_piece
  exists_lift exists_curve_disc from Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueEquation

noncomputable section

namespace BorderedFloer.Isotopy.East.DoublePair

open Strips Strips.East Linear
open Strips.East.DoublePair (gluedProj)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}

/-- Where a curve has its value in the chart at the puncture the twist does nothing to it. -/
private theorem exists_twisted {Q : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {c : ℂ → H.Surface} {z₀ : ℂ}
    (h : ∃ T gg, IsSurfaceCurveOn Q gg id T ∧ z₀ ∈ T ∧ c =ᶠ[𝓝 z₀] gg)
    (hc : c z₀ ∈ H.endChart.source) :
    ∃ T gg, IsSurfaceCurveOn Q gg id T ∧ z₀ ∈ T ∧ (fun z => H.twist z (c z)) =ᶠ[𝓝 z₀] gg := by
  obtain ⟨T, gg, hgg, hz, heq⟩ := h
  refine ⟨T, gg, hgg, hz, ?_⟩
  have hcont : ContinuousAt gg z₀ :=
    ((hgg.smooth z₀ hz).contMDiffAt (hgg.isOpen.mem_nhds hz)).continuousAt
  filter_upwards [heq, hcont.eventually_mem
    (H.endChart.open_source.mem_nhds (heq.self_of_nhds ▸ hc))] with z h1 h2
  rw [h1]
  exact H.twist.toFun_of_notMem _ _ fun h' => disjoint_left.1 H.twist.disjoint_support h' h2

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)
  [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

include hv hbd in
/-- **Off the rims a matched zero solves the equation of a twisted curve** on the deformed
source. -/
private theorem solvesAt_outerCurve (hp : 2 < p) (hp' : p ≠ ⊤) (hEb : E ⊆ (𝓡∂ 2).boundary X)
    {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ) {s : ℝ × ℝ}
    {z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}
    (hz : D.IsMatchedZero hv hbd s z)
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x‖ ≤ c)
    {q : X} (hq : q ∉ sheetParts D D.cut.rOut) :
    SolvesAt H M.data (J z.1.1) z.1.2 (D.outerCurve s z.2) q := by
  have hR := isClosed_sheetParts D D.cut_lt
  have hcurve : D.outerCurve s z.2 =ᶠ[𝓝 q] M.curve z.2 := by
    filter_upwards [hR.isOpen_compl.mem_nhds hq] with r hr
    exact D.outerCurve_of_far s z.2 fun l hl => (lt_norm_coordOf D hl hr).le
  refine SolvesAt.congr_of_eventuallyEq ?_ hcurve
  by_cases hint : q ∈ (𝓡∂ 2).boundary X
  · intro e he a ha ht hpe
    refine absurd ((coord_im_eq_zero_iff he (param_mem_source e ⟨ha.le, ht⟩)).2 (hpe ▸ hint)) ?_
    rw [coord_param e ⟨ha.le, ht⟩]
    exact ha.ne'
  obtain ⟨j, hjs, hjψ⟩ := M.exists_psi_ne_zero fun h => hint (hv.subset_boundary h)
  set C := M.cover.chart j
  set O : Set (ℝ × ℝ) := M.weightPart j ∩ chartPoint C ⁻¹' (sheetParts D D.cut.rOut)ᶜ
  have hO : IsOpen O := (C.continuousOn_invFun.comp
    Complex.equivRealProdCLM.symm.continuous.continuousOn fun x hx =>
      M.mem_target (M.of_mem_offEast hx.1).1).isOpen_inter_preimage (M.isOpen_weightPart j)
        hR.isOpen_compl
  refine M.solvesAt_curve hv hbd hp hp' hδ hc hz.regular.1 hz.regular.2 hz.re_mem hη hO
    inter_subset_left ?_ hjs ⟨M.mem_weightPart_coord hjs hint (fun h => hint (hEb h)) hjψ, ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (fun x hx => (M.of_mem_offEast hx.1.1).1.1) (hz.solves j),
      ae_restrict_mem hO.measurableSet] with x h hx
    have hterm : D.chartTerm s z.2 j x = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      split_ifs with hl
      · rcases lt_or_ge D.cut.rOut ‖edgeCoord t₀ x‖ with hw | hw
        · simp [Strips.East.DoublePair.sheetTerm, D.cutDerivative_bump_eq_zero hw]
        · refine absurd ?_ (show chartPoint C x ∉ sheetParts D D.cut.rOut from hx.2)
          refine mem_iUnion.2 ⟨l, edgeCoord t₀ x, ⟨mem_closedBall_zero_iff.2 hw,
            edgeCoord_im_nonneg (M.of_mem_offEast hx.1.1).1.1.1.2⟩, ?_⟩
          rw [Strips.East.DoublePair.sheet, planePoint_edgeCoord, hl]
      · rfl
    have h' := h (M.mem_target (M.of_mem_offEast hx.1.1).1) hx.1.2
    rwa [hterm, map_zero, add_zero] at h'
  · show chartPoint C _ ∈ (sheetParts D D.cut.rOut)ᶜ
    rwa [M.chartPoint_coord hjs]

include hv hbd in
/-- **The equation on the glued surface.**  Near a family of a curve that misses the middle of the
ray of the basepoint and no merging, what the twist makes of the map of a matched zero on the glued
surface solves the equation of a curve along the sections of the projection off finitely many
values. -/
theorem eventually_isSurfaceCurveOn_gluedCurve (hp : 2 < p) (hp' : p ≠ ⊤)
    (hEb : E ⊆ (𝓡∂ 2).boundary X) (hne : ∀ q, u q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ)) {δ c : ℝ}
    (hδ : M.IsChangeRadius δ) (hc : c < δ) {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
    ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), (M.base, η₀)), D.IsMatchedZero hv hbd a.1 a.2 →
      ∀ (β : ℝ) (X' : Type) [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
        (f : X' → ℂ) (i : X → X') (j : ℂ → X'), D.IsGlued a.2.1.2 β a.1 f i j →
        ∃ B : Set ℂ, B.Finite ∧
          ∀ O : Set ℂ, IsOpen O → (∀ z ∈ O, z.re ∈ Ioo (0 : ℝ) 1 ∧ z ∉ B) → ∀ sec : ℂ → X',
            ContinuousOn sec O →
            (∀ z ∈ O, sec z ∉ i '' Pm ∪ i '' Pp ∧ gluedProj f (sec z) = z) →
            IsSurfaceCurveOn (J a.2.1.1)
              (fun z => H.twist z (D.gluedCurve a.1 a.2.2 i j (sec z))) id O := by
  obtain ⟨c', hc', hc'δ⟩ := exists_between (max_lt hc hδ.pos)
  have hproj : Tendsto (fun a : (ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p) => (a.1, a.2.2))
      (𝓝 ((0 : ℝ × ℝ), (M.base, η₀))) (𝓝 ((0 : ℝ × ℝ), η₀)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto _
  have hpar : Tendsto (fun a : (ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p) => a.2.1.2)
      (𝓝 ((0 : ℝ × ℝ), (M.base, η₀))) (𝓝 0) :=
    (continuous_snd.comp (continuous_fst.comp continuous_snd)).tendsto _
  filter_upwards [D.eventually_innerValue hv hbd hp hp' hne hδ hc hη₀ hu,
    hproj.eventually ((D.eventually_discValue hv hbd hp hp' hne hδ hc hη₀ hu
      D.gluingRadius_spec.1).and ((continuous_snd.tendsto _).eventually
        (M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hc'
          fun i x => (hη₀ i x).trans (le_max_left c 0)))),
    hpar.eventually (M.data.eventually_exists_adapted hv)]
    with a hpiece ⟨⟨_, hdisc⟩, hrep⟩ hadapt hz β X' tX' cX' f i j h
  set s := a.1
  set η := a.2.2
  have hQ := M.split _ hz.regular.1.1
  obtain ⟨hr, hr3, hlt⟩ := D.gluingRadius_spec
  obtain ⟨hs1, hs2, hs1r, hs2r⟩ := h.small
  obtain ⟨B₁, hB₁, hfar⟩ := exists_isSurfaceCurveOn_section (C := hadapt.choose) hv
    hz.regular.2 hadapt.choose_spec.1 hadapt.choose_spec.2 hQ
    (isClosed_sheetParts D D.cut_lt).isOpen_compl
    fun q hq => D.solvesAt_outerCurve hv hbd hp hp' hEb hδ hc'δ hz hrep hq
  set crit : Set ℂ := {ζ | ζ ^ 2 = -((s.1 * s.2 : ℝ) : ℂ)}
  have hcrit : crit.Finite := by
    refine (toFinite {Complex.I * (√(s.1 * s.2) : ℝ), -(Complex.I * (√(s.1 * s.2) : ℝ))}).subset
      fun ζ hζ => sq_eq_sq_iff_eq_or_eq_neg.1 (hζ.trans ?_)
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (mul_pos hs1 hs2).le]
    ring
  refine ⟨B₁ ∪ (fun ζ => eastPoint (t₀ + β) (doubleCover s.1 s.2 ζ)) '' crit,
    hB₁.union (hcrit.image _), fun O hO hOs sec hsc hsec => ?_⟩
  have hre := fun z (hz : z ∈ O) => (hOs z hz).1
  refine isSurfaceCurveOn_of_local hQ hO hre fun z₀ hz₀ => ?_
  have hdisc' := fun k w hw hwr => (hdisc k w hw hwr).1
  have hA : ∀ ζ ∈ D.piece s, j ζ = sec z₀ → ‖doubleCover s.1 s.2 ζ‖ < 2 * D.gluingRadius →
      ∃ T gg, IsSurfaceCurveOn (J a.2.1.1) gg id T ∧ z₀ ∈ T ∧
        (fun z => H.twist z (D.gluedCurve s η i j (sec z))) =ᶠ[𝓝 z₀] gg := fun ζ hζ hjζ hζr => by
    refine exists_twisted (exists_curve_piece D h hO hre hsc hsec hz₀ hQ
      (hz.differentiableOn_reading hp hp') hz.matched (fun y hy => (hpiece hz y hy).1) hζ hjζ hζr
      fun hc₂ => (hOs z₀ hz₀).2 (.inr ⟨ζ, hc₂, (h.gluedProj_right hζ).symm.trans
        (by rw [hjζ]; exact (hsec z₀ hz₀).2)⟩)) ?_
    rw [← hjζ, h.gluedCurve_right hz.matched hζ]
    exact (D.innerCurve_spec hζ.2.1 (hpiece hz ζ hζ).1).1.1
  have hB : ∀ q, q ∉ sheetParts D D.gluingRadius → i q = sec z₀ →
      ∃ T gg, IsSurfaceCurveOn (J a.2.1.1) gg id T ∧ z₀ ∈ T ∧
        (fun z => H.twist z (D.gluedCurve s η i j (sec z))) =ᶠ[𝓝 z₀] gg := by
    intro q hq hiq
    by_cases hd : ∃ k, q ∈ D.disc k
    · obtain ⟨k, hk⟩ := hd
      refine exists_twisted (exists_curve_disc D h hO hre hsc hsec hz₀ hz.regular.1
        (hz.solves.hasDiscEquations hp') hp hp' hdisc' hq hiq hk) ?_
      obtain ⟨hw, he⟩ := D.exists_sheet_eq k hk
      have hout : q ∈ D.outer := fun k' ⟨w, hw', he'⟩ =>
        hq (mem_iUnion.2 ⟨k', w, ⟨ball_subset_closedBall hw'.1, hw'.2⟩, he'⟩)
      rw [← hiq, h.gluedCurve_left η hout, ← he, D.outerCurve_eq_symm s η k hw]
      exact H.endChart.map_target (target_of_lt (hdisc' k _ hw (lt_norm_coordOf D hk hq).le)).1
    push Not at hd
    obtain ⟨pick, hq₀, hcont, hlift⟩ := exists_lift D h hO hsc hsec hz₀ η hq hiq
    have hqR : q ∉ sheetParts D D.cut.rOut := fun hm => by
      obtain ⟨k, w, hw, rfl⟩ := mem_iUnion.1 hm
      exact hd k (D.sheet_spec k ⟨closedBall_subset_ball D.cut_lt hw.1, hw.2⟩).1
    obtain ⟨T, gg, hgg, hzT, heq⟩ := hfar z₀ (hre z₀ hz₀) (fun h' => (hOs z₀ hz₀).2 (.inl h'))
      pick hcont (hq₀.symm ▸ hqR) (hlift.mono fun z hz => hz.1)
    refine ⟨T, gg, hgg, hzT, EventuallyEq.trans (hlift.mono fun z hz => ?_) heq⟩
    simp only [Function.comp_apply, TwistedDiagram.over, hz.1.2, hz.2, η]
  rcases h.covers (sec z₀) with ⟨q, hq, hiq⟩ | ⟨ζ, hζ, hjζ⟩
  · by_cases hqP : q ∈ sheetParts D D.gluingRadius
    · obtain ⟨k, w, hw, rfl⟩ := mem_iUnion.1 hqP
      have hwr : D.gluingRadius ≤ ‖w‖ := not_lt.1 fun hlt' =>
        hq k ⟨w, ⟨mem_ball_zero_iff.2 hlt', hw.2⟩, rfl⟩
      have hwle := mem_closedBall_zero_iff.1 hw.1
      obtain ⟨h1, h2, h3, h4⟩ := sheetRoot_spec hs1 hs2 (w := w) (by linarith) (by linarith) hw.2 k
      have hmem : sheetRoot s.1 s.2 k w ∈ D.piece s := ⟨h1, h2, by rw [h3]; linarith⟩
      refine hA _ hmem ?_ (by rw [h3]; linarith)
      rw [← hiq]
      exact ((h.eq_iff _ hq _ hmem).2 ⟨by rw [h3]; exact hwr, by rw [h3, h4]⟩).symm
    · exact hB q hqP hiq
  · rcases lt_or_ge ‖doubleCover s.1 s.2 ζ‖ (2 * D.gluingRadius) with hζr | hζr
    · exact hA ζ hζ hjζ hζr
    · have hwD := h.doubleCover_mem hζ
      have hnot : D.sheet (sheetIndex s.1 s.2 ζ) (doubleCover s.1 s.2 ζ) ∉
          sheetParts D D.gluingRadius :=
        sheet_notMem_sheetParts D (by linarith) hwD (by linarith)
      refine hB _ hnot ?_
      rw [← hjζ]
      refine (h.eq_iff _ (fun k' ⟨w', hw', he⟩ =>
        hnot (mem_iUnion.2 ⟨k', w', ⟨ball_subset_closedBall hw'.1, hw'.2⟩, he⟩)) ζ hζ).2
          ⟨by linarith, rfl⟩

end BorderedFloer.Isotopy.East.DoublePair

end
