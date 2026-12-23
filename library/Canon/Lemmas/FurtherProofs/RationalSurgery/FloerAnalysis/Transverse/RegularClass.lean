/-
A regular disc is cut out transversally on exponentially decaying sections.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramEnergy
import Canon.Lemmas.FloerAnalysis.TR.LinearisationOperator
import Canon.Lemmas.FloerAnalysis.Transverse.DecayingPreimage
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Transverse.ChartEnds

/-!
# Regular discs and the linearised equation on decaying sections

A disc is regular when, in a chart family in which it is a section, the linearised equation is
onto `L^p` from the sections of class `W^{1,p}`.  The representative of this section is then the
linearisation along the disc, with its ends at the two generators, and its operator maps the
decaying sections onto the decaying right-hand sides.

## Main results

* `FloerAnalysis.Transverse.exists_edge_bound`: uniform injectivity along the edges.
* `FloerAnalysis.Transverse.isOver_chartRep`: the representative of a section.
* `FloerAnalysis.Transverse.exists_transverse_stripRep`: the representative of a regular disc.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory ContinuousLinearMap HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Transverse

open _root_.FloerAnalysis _root_.FloerAnalysis.Transverse
open TorusChart

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {ρ r R : ℝ}

omit [ChartedSpace (Fin d → ℂ) X] in
/-- The point of the disc with strip coordinates `(s, t)` is the image of `s + i t`. -/
theorem diskExtension_stripPoint (u : C(closedBall (0 : ℂ) 1, X))
    (q : ℝ × ℝ) : diskExtension u (stripPoint q) = stripForm u q := by
  rw [stripForm, HeegaardFloer.stripPoint, HeegaardFloer.stripMap]
  ring_nf

/-- The leading coefficient read in a chart at a section that is real on an edge leaves no real
vector real there, uniformly along the edge. -/
theorem exists_edge_bound
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R
      (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J))
    (hR : 0 ≤ R) (hr : r < ρ) {f : ℝ × ℝ → Fin d → ℂ} (hfr : ∀ x ∈ strip, ‖f x‖ ≤ r)
    (hreal : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → f x ∈ realVectors d) :
    ∃ k : ℝ, ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖coordIm d v‖ + ‖coordIm d (GLUB.chartA Φ J (x, f x) v)‖) := by
  set D : Set ((ℝ × ℝ) × (Fin d → ℂ)) := strip ×ˢ ball 0 ρ with hD
  have hAc : ContinuousOn (fun q => GLUB.chartA Φ J q) D := by
    have h := hab.continuousOn_lead.comp
      (f := fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, ((0 : EuclideanSpace ℝ (Fin 0)), q.2)))
      (s := D) (by fun_prop) fun q hq => ⟨hq.1, mem_univ _, hq.2⟩
    exact h
  have hre : IsClosed (realVectors d) := by
    simp only [realVectors, Set.ofPred_forall]
    exact isClosed_iInter fun k =>
      isClosed_eq (Complex.continuous_im.comp (continuous_apply k)) continuous_const
  set K : Set ((ℝ × ℝ) × (Fin d → ℂ)) :=
    (({0, 1} : Set ℝ) ×ˢ Icc (-R) R) ×ˢ (closedBall 0 r ∩ realVectors d) with hK
  have hKc : IsCompact K := (((Set.toFinite ({0, 1} : Set ℝ)).isCompact).prod isCompact_Icc).prod
    ((isCompact_closedBall 0 r).inter_right hre)
  have hmem : ∀ s : ℝ, s = 0 ∨ s = 1 → s ∈ Icc (0 : ℝ) 1 := by
    rintro s (rfl | rfl) <;> simp
  have hKD : K ⊆ D := fun q hq =>
    ⟨⟨hmem _ (by simpa using hq.1.1), mem_univ _⟩, closedBall_subset_ball hr hq.2.1⟩
  obtain ⟨U, -, hKU, c, -, hc⟩ := exists_isOpen_injective_bound (coordIm d) hAc hKc hKD
    (fun q hq v hv hAv => hab.totallyReal q.1 (hKD hq).1 (by simpa using hq.1.1)
      ((0 : EuclideanSpace ℝ (Fin 0)), q.2) ⟨mem_univ _, (hKD hq).2⟩ hq.2.2 v
      (fun k => congrFun hv k) (fun k => congrFun hAv k))
  refine ⟨c, fun x hx hxe v => ?_⟩
  obtain ⟨s, t⟩ := x
  have hfb : f (s, t) ∈ closedBall (0 : Fin d → ℂ) r ∩ realVectors d :=
    ⟨mem_closedBall_zero_iff.2 (hfr _ hx), hreal _ hx hxe⟩
  have hz : ((0 : EuclideanSpace ℝ (Fin 0)), f (s, t)) ∈
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ ball (0 : Fin d → ℂ) ρ :=
    ⟨mem_univ _, closedBall_subset_ball hr hfb.1⟩
  have key : ∀ t' ∈ Icc (-R) R,
      GLUB.chartA Φ J ((s, t), f (s, t)) = GLUB.chartA Φ J ((s, t'), f (s, t)) →
      ‖v‖ ≤ c * (‖coordIm d v‖ + ‖coordIm d (GLUB.chartA Φ J ((s, t), f (s, t)) v)‖) := by
    intro t' ht' he
    have hq : ((s, t'), f (s, t)) ∈ K :=
      ⟨⟨by simpa using hxe, ht'⟩, hfb⟩
    rw [he]
    exact hc _ ⟨hKU hq, hKD hq⟩ v
  rcases le_or_gt R t with ht | ht
  · exact key R ⟨by linarith, le_rfl⟩ (hab.static_pos s (hmem s hxe) t ht _ hz).1
  rcases le_or_gt t (-R) with ht' | ht'
  · exact key (-R) ⟨le_rfl, by linarith⟩ (hab.static_neg s (hmem s hxe) t ht' _ hz).1
  · exact key t ⟨ht'.le, ht.le⟩ rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}

/-- The values of a section are real on the edges. -/
theorem rep_mem_realVectors {p : ℝ≥0∞} [Fact (1 ≤ p)] (ξ : TR.StripSections d p) {q : ℝ × ℝ}
    (he : q.1 = 0 ∨ q.1 = 1) : CR.rep ξ q ∈ realVectors d := by
  obtain ⟨s, t⟩ := q
  intro k
  rcases he with rfl | rfl
  · exact CR.rep_mem_left ξ t k
  · exact CR.rep_mem_right ξ t k

/-- **Representatives of sections.**  The representative of the section of a disc that is smooth
up to the edges with exponential ends lies over the class of the disc. -/
theorem isOver_chartRep {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : C(closedBall (0 : ℂ) 1, X)}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J))
    (hw : IsWhitneyDisk Tα Tβ x y u) (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) {ξ : TR.StripSections d p}
    (hξ : TR.IsSectionOf Φ ρ ξ u) :
    (chartRep Φ J (CR.rep ξ)).IsOver (Quot.mk _ ⟨u, hw⟩ : WhitneyClass Tα Tβ x y) := by
  obtain ⟨r, hrρ, hr⟩ := hξ.1
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  obtain ⟨hb, δ, hδ, C, hdec⟩ := exists_bounds_section h hsm hends hξ
  have hf : ContDiffOn ℝ ∞ (CR.rep ξ) strip := (hb.1 ()).of_le le_rfl
  have hfr : ∀ q ∈ strip, ‖CR.rep ξ q‖ ≤ r := fun q _ => hr q
  have hsmall : ∀ q ∈ strip, ‖CR.rep ξ q‖ < ρ := fun q _ => (hr q).trans_lt hrρ
  refine ⟨⟨u, hw, rfl, fun q hq => by rw [diskExtension_stripPoint, map_chartRep, hξ.2 q hq]⟩,
    fun q hq => ?_, contMDiffOn_chartRep_frame h hf hsmall, ?_, fun t => ⟨?_, ?_⟩, ?_, ?_⟩
  · have hi := h.isInvertible _ (mk_mem_source h hq (hsmall q hq))
    exact ⟨ContinuousLinearMap.ext fun v => hi.self_apply_inverse v,
      ContinuousLinearMap.ext fun v => hi.inverse_apply_self v⟩
  · exact ((hasUniformDerivBounds_chartPotential h hJ hab hr0 hrρ hb hfr).1 ()).of_le le_rfl
  · have hq : ((1 : ℝ), t) ∈ strip := ⟨by simp, mem_univ _⟩
    exact frame_image_chartRep h hq (hsmall _ hq) (rep_mem_realVectors ξ (.inr rfl)) (h.edge_one t)
  · have hq : ((0 : ℝ), t) ∈ strip := ⟨by simp, mem_univ _⟩
    exact frame_image_chartRep h hq (hsmall _ hq) (rep_mem_realVectors ξ (.inl rfl)) (h.edge_zero t)
  · exact hasEnd_chartRep h hJ hab hr0 hrρ hb hfr hδ hdec (-1)
      (fun q hq hqR => h.zero_neg q hq (by simp at hqR; linarith))
      fun q t hq hqR ht => h.static_neg q t hq (by simp at hqR; linarith)
        (by simp at ht; linarith)
  · exact hasEnd_chartRep h hJ hab hr0 hrρ hb hfr hδ hdec 1
      (fun q hq hqR => h.zero_pos q hq (by simpa using hqR))
      fun q t hq hqR ht => h.static_pos q t hq (by simpa using hqR) (by simpa using ht)

/-- **The linearisation in operator form.**  At the section of a smooth disc with exponential ends
the linearised equation is the operator of the structure in the chart and of the potential of the
representative. -/
theorem linearisation_eq_linOperator {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J))
    {u : C(closedBall (0 : ℂ) 1, X)} (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) {ξ : TR.StripSections d p}
    (hξ : TR.IsSectionOf Φ ρ ξ u) :
    (fderiv ℝ (TR.stripMap (TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
        ((0 : EuclideanSpace ℝ (Fin 0)), ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) (TR.StripSections d p)) =
      TR.linOperator (fun q => GLUB.chartA Φ J (q, CR.rep ξ q))
        (chartPotential Φ J (CR.rep ξ)) := by
  obtain ⟨r, hrρ, hr⟩ := hξ.1
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  set f := CR.rep ξ
  obtain ⟨hb, δ, hδ, C, hdec⟩ := exists_bounds_section h hsm hends hξ
  have hf : ContDiffOn ℝ ∞ f strip := (hb.1 ()).of_le le_rfl
  have hfr : ∀ q ∈ strip, ‖f q‖ ≤ r := fun q _ => hr q
  have hsmall : ∀ q ∈ strip, ‖f q‖ < ρ := fun q _ => (hr q).trans_lt hrρ
  have hAF : ContDiffOn ℝ ∞ (fun q => GLUB.chartA Φ J q) (strip ×ˢ ball 0 ρ) :=
    (contDiffOn_chartPotential h hJ).1
  have hBF : ContDiffOn ℝ ∞ (fun q => GLUB.chartB Φ J q) (strip ×ˢ ball 0 ρ) :=
    (contDiffOn_chartPotential h hJ).2.1
  set P := chartPotential Φ J f
  have hPb : HasUniformDerivBounds ⊤ (fun _ : Unit => P) strip :=
    hasUniformDerivBounds_chartPotential h hJ hab hr0 hrρ hb hfr
  set z : EuclideanSpace ℝ (Fin 0) × TR.StripSections d p := (0, ξ) with hzdef
  set a := TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J
  set b := TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J
  set w := fun q => fderivWithin ℝ f strip q (0, 1)
  have hzd : z ∈ TR.stripDomain univ ρ := ⟨mem_univ _, r, hrρ, hr⟩
  have hwc : ContinuousOn w strip :=
    (hf.continuousOn_fderivWithin TR.uniqueDiffOn_strip (by simp)).clm_apply continuousOn_const
  have hw0 : ∀ ε > 0, ∃ T, ∀ q ∈ strip, T ≤ |q.2| → ‖w q‖ ≤ ε := fun ε hε => by
    obtain ⟨T, hT⟩ := (hξ.smooth_decay h hsm hends).2 ε hε
    refine ⟨T, fun q hq hqT => ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans (hT q hq hqT).2⟩
    exact mul_le_of_le_one_right (norm_nonneg _) (by simp [Prod.norm_def])
  obtain ⟨hLc, hZc, ⟨C₁, hC₁⟩, -⟩ := TR.linCoeff_props hab hp hp' hzd hwc hw0
  have hlin := TR.fderiv_stripMap_comp_inr hab hp hp' hzd hwc hw0
    (TR.jet_snd_snd_ae_eq (hf.of_le (by exact_mod_cast le_top)))
  have hZ : ∀ q ∈ strip, TR.linZero a b z w q = P q := by
    intro q hq
    have hd : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        {F : (ℝ × ℝ) × (Fin d → ℂ) → Z}, ContDiffOn ℝ ∞ F (strip ×ˢ ball 0 ρ) →
        fderiv ℝ (fun c : EuclideanSpace ℝ (Fin 0) × (Fin d → ℂ) => F (q, c.2))
            ((0 : EuclideanSpace ℝ (Fin 0)), f q) =
          (fderiv ℝ (fun v => F (q, v)) (f q)).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 0)) (Fin d → ℂ)) := by
      intro Z _ _ F hF
      have hd : DifferentiableAt ℝ (fun v => F (q, v)) (f q) :=
        ((hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (s := ball (0 : Fin d → ℂ) ρ) fun v hv => ⟨hq, hv⟩).contDiffAt
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hsmall q hq)))).differentiableAt (by simp)
      exact (hd.hasFDerivAt.comp ((0 : EuclideanSpace ℝ (Fin 0)), f q)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : EuclideanSpace ℝ (Fin 0)), f q)))).fderiv
    ext v : 1
    rw [TR.linZero_apply]
    show fderiv ℝ (fun c : EuclideanSpace ℝ (Fin 0) × (Fin d → ℂ) => GLUB.chartA Φ J (q, c.2))
        ((0 : EuclideanSpace ℝ (Fin 0)), f q) (0, v) (w q) +
      fderiv ℝ (fun c : EuclideanSpace ℝ (Fin 0) × (Fin d → ℂ) => GLUB.chartB Φ J (q, c.2))
        ((0 : EuclideanSpace ℝ (Fin 0)), f q) (0, v) = _
    rw [hd hAF, hd hBF]
    rfl
  obtain ⟨CP, -, hCP⟩ := hPb.exists_norm_le
  rw [hlin]
  refine Eq.symm (ContinuousLinearMap.ext fun η => Lp.ext ?_)
  filter_upwards [TR.linOperator_ae_eq (p := p) hLc (hPb.1 ()).continuousOn
      ⟨max C₁ CP, fun q hq => ⟨(hC₁ q hq).1.trans (le_max_left _ _),
        (hCP () q hq).trans (le_max_right _ _)⟩⟩ η,
    TR.linOperator_ae_eq (p := p) hLc hZc ⟨C₁, hC₁⟩ η, CR.ae_mem_strip] with q h₁ h₂ hq
  rw [h₂, hZ q hq]
  exact h₁

/-- **Regular discs are cut out transversally.**  At a regular disc that is smooth up to the edges
with exponential ends the linearised equation has a representative over the class of the disc
whose operator maps the decaying sections onto the decaying right-hand sides. -/
theorem exists_transverse_stripRep {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {u : C(closedBall (0 : ℂ) 1, X)}
    (hw : IsWhitneyDisk Tα Tβ x y u) (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y)
    (hreg : TR.IsRegularDisc p J Tα Tβ x y u)
    (hcoeff : ∀ {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
      {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ},
      TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R →
        TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
          (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J)) :
    ∃ r : StripRep d X, r.IsOver (Quot.mk _ ⟨u, hw⟩ : WhitneyClass Tα Tβ x y) ∧
      (∀ q ∈ strip, r.map q = diskExtension u (HeegaardFloer.stripPoint q)) ∧
      r.IsLinearization J ∧ SurjOn (r.operator J) (stripSections d) (stripTargets d) := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ, hzero⟩ := hreg
  have hab := hcoeff h
  obtain ⟨r, hrρ, hr⟩ := hξ.1
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  set f := CR.rep ξ
  obtain ⟨hb, δ, hδ, C, hdec⟩ := exists_bounds_section h hsm hends hξ
  have hf : ContDiffOn ℝ ∞ f strip := (hb.1 ()).of_le le_rfl
  have hfr : ∀ q ∈ strip, ‖f q‖ ≤ r := fun q _ => hr q
  have hsmall : ∀ q ∈ strip, ‖f q‖ < ρ := fun q _ => (hr q).trans_lt hrρ
  have hform : ∀ q ∈ strip, stripForm u q = Φ (q, f q) := hξ.2
  have hmap : ∀ q ∈ strip,
      (chartRep Φ J f).map q = diskExtension u (HeegaardFloer.stripPoint q) :=
    fun q hq => by rw [diskExtension_stripPoint, map_chartRep, hform q hq]
  have hreal : ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 → f q ∈ realVectors d := fun q _ he =>
    rep_mem_realVectors ξ he
  -- the equation in the chart
  have heq : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), fderiv ℝ f q (1, 0) +
      GLUB.chartA Φ J (q, f q) (fderiv ℝ f q (0, 1)) + GLUB.chartB Φ J (q, f q) = 0 := by
    intro q hq
    have hqs : q ∈ strip := ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
    have hn : strip ∈ 𝓝 q := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hev : stripForm u =ᶠ[𝓝 q] fun q => Φ (q, f q) := mem_of_superset hn hform
    have hV := mk_mem_source h hqs (hsmall q hqs)
    refine (GLUB.equation_iff_chart_equation (J := J) (mdifferentiableAt_chart h hV)
      ((hf.contDiffAt hn).differentiableAt (by simp)) (h.isInvertible _ hV)).1 ?_
    have he := GLUB.flat_equation_of_isHolomorphicDisk hJ.1 hu hq.1
    simp only [GLUB.flatDeriv] at he ⊢
    rw [hev.mfderiv_eq, hev.eq_of_nhds] at he
    exact he
  refine ⟨chartRep Φ J f, isOver_chartRep hJ h hab hw hsm hends hξ, hmap,
    isLinearization_chartRep h hJ hf hsmall heq, ?_⟩
  -- surjectivity
  set A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => GLUB.chartA Φ J (q, f q) with hA
  set P := chartPotential Φ J f with hP
  have hAF : ContDiffOn ℝ ∞ (fun q => GLUB.chartA Φ J q) (strip ×ˢ ball 0 ρ) :=
    (contDiffOn_chartPotential h hJ).1
  have hAb : HasUniformDerivBounds ⊤ (fun _ : Unit => A) strip :=
    hasUniformDerivBounds_comp_section (R := R + 1) hr0 hrρ hAF
      (fun s hs t ht v hv =>
        (hab.static_pos s hs t ht ((0 : EuclideanSpace ℝ (Fin 0)), v) ⟨mem_univ _, hv⟩).1)
      (fun s hs t ht v hv =>
        (hab.static_neg s hs t ht ((0 : EuclideanSpace ℝ (Fin 0)), v) ⟨mem_univ _, hv⟩).1)
      hb hfr
  have hPb : HasUniformDerivBounds ⊤ (fun _ : Unit => P) strip :=
    hasUniformDerivBounds_chartPotential h hJ hab hr0 hrρ hb hfr
  have hsurj : Function.Surjective (TR.linOperator A P : TR.StripSections d p →L[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) := by
    rw [← linearisation_eq_linOperator hp hp' hJ h hab hsm hends hξ]
    exact hzero.2
  obtain ⟨k, hk⟩ := exists_edge_bound hab (by linarith [h.time_nonneg]) hrρ hfr hreal
  intro g hg
  obtain ⟨η, hη, hηg⟩ := exists_decaying_preimage hp hp' hAb hPb
    (fun q hq v => hab.sq_lead q hq ((0 : EuclideanSpace ℝ (Fin 0)), f q)
      ⟨mem_univ _, mem_ball_zero_iff.2 (hsmall q hq)⟩ v) hk hsurj hg
  refine ⟨η, hη, funext fun q => ?_⟩
  by_cases hq : q ∈ strip
  · rw [operator_chartRep Φ J f η hq]
    have hc : ContinuousOn (fun q => fderivWithin ℝ η strip q (1, 0) +
        A q (fderivWithin ℝ η strip q (0, 1)) + P q (η q)) strip := by
      have hd := hη.1.2.1.continuousOn_fderivWithin TR.uniqueDiffOn_strip (by simp)
      exact ((hd.clm_apply continuousOn_const).add
        ((hAb.1 ()).continuousOn.clm_apply (hd.clm_apply continuousOn_const))).add
          ((hPb.1 ()).continuousOn.clm_apply hη.1.2.1.continuousOn)
    refine (EqOn.of_subset_closure (s := openStrip) (fun q' hq' => ?_) hc hg.2.1.continuousOn
      openStrip_subset_strip ?_) hq
    · rw [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_openStrip.mem_nhds hq')
        openStrip_subset_strip)]
      exact hηg q' hq'
    · rw [openStrip, closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
      exact Subset.rfl
  · rw [hg.1 q hq]
    simp [StripRep.operator, hq]

end FurtherProofs.RationalSurgery.FloerAnalysis.Transverse
