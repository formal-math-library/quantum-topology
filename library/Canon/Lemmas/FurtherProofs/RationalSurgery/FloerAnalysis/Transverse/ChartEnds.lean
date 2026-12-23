/-
The ends of the representative of a section of a chart family.
-/
import Canon.Lemmas.FloerAnalysis.Transverse.SectionEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Transverse.ChartRep

/-!
# The ends of a representative from a chart family

Beyond the time after which a chart family is static, the representative of a decaying section
converges to the constant map at the generator, to the fibre derivative of the chart family at
the zero section there, and to the potential of the equation linearised at the constant map.  The
last limit is the derivative in `s` of that frame, seen in the frame itself, by differentiating
the term of order zero in the fibre.

## Main results

* `FloerAnalysis.Transverse.hasUniformDerivBounds_chartPotential`: bounds on the potential.
* `FloerAnalysis.Transverse.hasEnd_chartRep`: the ends.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ContinuousLinearMap HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Transverse

open _root_.FloerAnalysis _root_.FloerAnalysis.Transverse

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X} {x y z : X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ r R : ℝ} {ξ : ℝ × ℝ → Fin d → ℂ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Beyond the time of a strip coefficient the fibre derivatives of the coefficients in a chart
do not depend on the time. -/
theorem fderiv_chart_coefficients_static
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R
      (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J))
    {s t t' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : R ≤ t ∧ R ≤ t' ∨ t ≤ -R ∧ t' ≤ -R)
    {v : Fin d → ℂ} (hv : v ∈ ball (0 : Fin d → ℂ) ρ) :
    fderiv ℝ (fun v => GLUB.chartA Φ J ((s, t), v)) v =
        fderiv ℝ (fun v => GLUB.chartA Φ J ((s, t'), v)) v ∧
      fderiv ℝ (fun v => GLUB.chartB Φ J ((s, t), v)) v =
        fderiv ℝ (fun v => GLUB.chartB Φ J ((s, t'), v)) v := by
  have key : ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
      GLUB.chartA Φ J ((s, t), w) = GLUB.chartA Φ J ((s, t'), w) ∧
        GLUB.chartB Φ J ((s, t), w) = GLUB.chartB Φ J ((s, t'), w) := by
    intro w hw
    have hz : ((0 : EuclideanSpace ℝ (Fin 0)), w) ∈
        (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ ball (0 : Fin d → ℂ) ρ := ⟨mem_univ _, hw⟩
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨(hab.static_pos s hs t h₁ _ hz).1.trans (hab.static_pos s hs t' h₂ _ hz).1.symm,
        (hab.static_pos s hs t h₁ _ hz).2.trans (hab.static_pos s hs t' h₂ _ hz).2.symm⟩
    · exact ⟨(hab.static_neg s hs t h₁ _ hz).1.trans (hab.static_neg s hs t' h₂ _ hz).1.symm,
        (hab.static_neg s hs t h₁ _ hz).2.trans (hab.static_neg s hs t' h₂ _ hz).2.symm⟩
  exact ⟨Filter.EventuallyEq.fderiv_eq (eventually_of_mem (isOpen_ball.mem_nhds hv)
      fun w hw => (key w hw).1),
    Filter.EventuallyEq.fderiv_eq (eventually_of_mem (isOpen_ball.mem_nhds hv)
      fun w hw => (key w hw).2)⟩

/-- **Bounds on the potential.**  Along a section with bounded derivatives of all orders the
potential has bounded derivatives of all orders. -/
theorem hasUniformDerivBounds_chartPotential (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J))
    (hr : 0 ≤ r) (hrρ : r < ρ) (hξ : HasUniformDerivBounds ⊤ (fun _ : Unit => ξ) strip)
    (hξr : ∀ q ∈ strip, ‖ξ q‖ ≤ r) :
    HasUniformDerivBounds ⊤ (fun _ : Unit => chartPotential Φ J ξ) strip := by
  obtain ⟨-, -, hDA, hDB⟩ := contDiffOn_chartPotential h hJ
  have hu := TR.uniqueDiffOn_strip
  have hA := hasUniformDerivBounds_comp_section (R := R + 1) hr hrρ hDA
    (fun s hs t ht v hv =>
      (fderiv_chart_coefficients_static hab hs (.inl ⟨ht, le_rfl⟩) hv).1)
    (fun s hs t ht v hv =>
      (fderiv_chart_coefficients_static hab hs (.inr ⟨ht, le_rfl⟩) hv).1) hξ hξr
  have hB := hasUniformDerivBounds_comp_section (R := R + 1) hr hrρ hDB
    (fun s hs t ht v hv =>
      (fderiv_chart_coefficients_static hab hs (.inl ⟨ht, le_rfl⟩) hv).2)
    (fun s hs t ht v hv =>
      (fderiv_chart_coefficients_static hab hs (.inr ⟨ht, le_rfl⟩) hv).2) hξ hξr
  have hw := ((hξ.fderivWithin hu (m := ⊤) le_top).clm_comp
    (ContinuousLinearMap.apply ℝ (Fin d → ℂ) ((0 : ℝ), (1 : ℝ))) hu).clm_comp
      (Z := ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →L[ℝ] (Fin d → ℂ))
      (ContinuousLinearMap.apply ℝ (Fin d → ℂ)) hu
  exact ((hw.bilinear hA (ContinuousLinearMap.compL ℝ (Fin d → ℂ)
    ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (Fin d → ℂ)) hu).add hB hu).congr fun _ _ _ => rfl

/-- Functions that agree on `[0, 1]` are limits of the same maps. -/
theorem convergesAtEnd_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {l l' : ℝ → F} {σ : ℤˣ} (h : ConvergesAtEnd f l σ)
    (hl : EqOn l' l (Icc 0 1)) : ConvergesAtEnd f l' σ := fun n => by
  obtain ⟨δ, hδ, C, T, hC⟩ := h n
  refine ⟨δ, hδ, C, T, fun p hp hpT => ?_⟩
  rw [iteratedFDerivWithin_congr
    (fun q hq => congrArg (f q - ·) (hl hq.1)) hp]
  exact hC p hp hpT

/-- **The end of a representative.**  At an end where the chart family is static with zero
section `z`, the representative of a section that decays exponentially there, with bounded
derivatives of all orders, has its end at `z`. -/
theorem hasEnd_chartRep (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J))
    (hr : 0 ≤ r) (hrρ : r < ρ) (hξ : HasUniformDerivBounds ⊤ (fun _ : Unit => ξ) strip)
    (hξr : ∀ q ∈ strip, ‖ξ q‖ ≤ r) {δ C : ℝ} (hδ : 0 < δ)
    (hdec : ∀ q ∈ strip, ‖ξ q‖ ≤ C * Real.exp (-δ * |q.2|)) (σ : ℤˣ)
    (hzero : ∀ p : ℝ × ℝ, (p, (0 : Fin d → ℂ)) ∈ V → R < ((σ : ℤ) : ℝ) * p.2 → Φ (p, 0) = z)
    (hstat : ∀ (q : (ℝ × ℝ) × (Fin d → ℂ)) (t : ℝ), q ∈ V → R < ((σ : ℤ) : ℝ) * q.1.2 →
      R < ((σ : ℤ) : ℝ) * t → ((q.1.1, t), q.2) ∈ V ∧ Φ q = Φ ((q.1.1, t), q.2)) :
    (chartRep Φ J ξ).HasEnd z σ := by
  set c : ℝ := ((σ : ℤ) : ℝ)
  set R' : ℝ := c * (R + 1)
  have hcc : c * R' = R + 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [R', c]
  have hR' : R < c * R' := by rw [hcc]; exact lt_add_one R
  obtain ⟨hU, hg⟩ := contDiffOn_chart_comp h z
  set U := V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z).source
  set g := extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ with hgdef
  have hg' : ContDiffOn ℝ ∞ (fderiv ℝ g) U := hg.fderiv_of_isOpen hU le_rfl
  have h0U : ∀ s ∈ Icc (0 : ℝ) 1, ((s, R'), (0 : Fin d → ℂ)) ∈ U := fun s hs => by
    have hV : ((s, R'), (0 : Fin d → ℂ)) ∈ V :=
      h.subset_source ⟨⟨hs, mem_univ _⟩, mem_ball_self h.radius_pos⟩
    refine ⟨hV, ?_⟩
    show Φ ((s, R'), 0) ∈ (chartAt (Fin d → ℂ) z).source
    rw [hzero (s, R') hV hR']
    exact mem_chart_source _ z
  -- a tube
  have hUpre : IsOpen ((fun a : ℝ × (Fin d → ℂ) => ((a.1, R'), a.2)) ⁻¹' U) :=
    hU.preimage (by fun_prop)
  obtain ⟨a, b, -, hbo, hab', hcb, habU⟩ := generalized_tube_lemma isCompact_Icc
    (isCompact_singleton (x := (0 : Fin d → ℂ))) hUpre (by
      rintro ⟨s, v⟩ ⟨hs, rfl⟩
      exact h0U s hs)
  obtain ⟨ρ₁, hρ₁, hρ₁b⟩ := Metric.mem_nhds_iff.1 (hbo.mem_nhds (hcb rfl))
  set ρ' := min ρ₁ ρ
  have hρ' : 0 < ρ' := lt_min hρ₁ h.radius_pos
  have hballU : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ ball (0 : Fin d → ℂ) ρ', ((s, R'), v) ∈ U :=
    fun s hs v hv => habU (show (s, v) ∈ a ×ˢ b from
      ⟨hab' hs, hρ₁b (ball_subset_ball (min_le_left _ _) hv)⟩)
  have hemb : ContDiff ℝ ∞ fun a : ℝ × (Fin d → ℂ) => ((a.1, R'), a.2) :=
    (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
  have hGmap : ContDiffOn ℝ ∞ (fun a : ℝ × (Fin d → ℂ) => g ((a.1, R'), a.2))
      (Icc (0 : ℝ) 1 ×ˢ ball 0 ρ') :=
    hg.comp hemb.contDiffOn fun a ha => hballU a.1 ha.1 a.2 ha.2
  have hGfr : ContDiffOn ℝ ∞ (fun a : ℝ × (Fin d → ℂ) =>
      (fderiv ℝ g ((a.1, R'), a.2)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ)))
      (Icc (0 : ℝ) 1 ×ˢ ball 0 ρ') :=
    (hg'.comp hemb.contDiffOn fun a ha => hballU a.1 ha.1 a.2 ha.2).clm_comp contDiffOn_const
  set l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun s => (fderiv ℝ g ((s, R'), (0 : Fin d → ℂ))).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))
  have hinv : ∀ s ∈ Icc (0 : ℝ) 1, (l s).IsInvertible := fun s hs =>
    (GLUB.chart_coefficients_eq (J := J) (mdifferentiableAt_chart h (h0U s hs).1) (h0U s hs).2
      (h.isInvertible _ (h0U s hs).1)).1
  -- the points near the end
  set T := R + 1
  have hloc : ∀ (p : ℝ × ℝ) (v : Fin d → ℂ), (p, v) ∈ V → R < c * p.2 →
      g =ᶠ[𝓝 (p, v)] fun q => g ((q.1.1, R'), q.2) := fun p v hpV hp => by
    filter_upwards [h.isOpen_source.mem_nhds hpV,
      (isOpen_lt continuous_const (continuous_const.mul
        (continuous_snd.comp continuous_fst))).mem_nhds (show R < c * ((p, v).1).2 from hp)]
      with q hqV hq
    exact congrArg (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (hstat q R' hqV hq hR').2
  have hval : ∀ q ∈ strip, T ≤ c * q.2 → ‖ξ q‖ < ρ' →
      Φ (q, ξ q) ∈ (chartAt (Fin d → ℂ) z).source ∧ g (q, ξ q) = g ((q.1, R'), ξ q) ∧
        (chartRep Φ J ξ).frameInChart z q =
          (fderiv ℝ g ((q.1, R'), ξ q)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ)) := by
    intro q hq hqT hqξ
    have hqV : (q, ξ q) ∈ V := mk_mem_source h hq (hqξ.trans_le (min_le_right _ _))
    have hqR : R < c * q.2 := (lt_add_one R).trans_le hqT
    have hs := hstat (q, ξ q) R' hqV hqR hR'
    have hU' : ((q.1, R'), ξ q) ∈ U := hballU q.1 hq.1 _ (mem_ball_zero_iff.2 hqξ)
    have hsrc : Φ (q, ξ q) ∈ (chartAt (Fin d → ℂ) z).source := by
      rw [hs.2]; exact hU'.2
    refine ⟨hsrc, congrArg (extChartAt 𝓘(ℝ, Fin d → ℂ) z) hs.2, ?_⟩
    rw [frameInChart_chartRep h hqV hsrc, ← hgdef]
    set P : (ℝ × ℝ) × (Fin d → ℂ) →L[ℝ] (ℝ × ℝ) × (Fin d → ℂ) :=
      ((inl ℝ ℝ ℝ).comp ((fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (Fin d → ℂ)))).prod
        (snd ℝ (ℝ × ℝ) (Fin d → ℂ))
    have hπ : HasFDerivAt (fun a : (ℝ × ℝ) × (Fin d → ℂ) => ((a.1.1, R'), a.2)) P (q, ξ q) :=
      (P.hasFDerivAt.add_const (((0 : ℝ), R'), (0 : Fin d → ℂ))).congr_of_eventuallyEq
        (Eventually.of_forall fun a => by simp [P])
    have hd : HasFDerivAt g ((fderiv ℝ g ((q.1, R'), ξ q)).comp P) (q, ξ q) :=
      (((hg.contDiffAt (hU.mem_nhds hU')).differentiableAt (by simp)).hasFDerivAt.comp
        (x := (q, ξ q)) hπ).congr_of_eventuallyEq (hloc q (ξ q) hqV hqR)
    rw [hd.fderiv]
    ext v : 1
    simp [P, Prod.mk_zero_zero]
  -- where the section is small
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((show Tendsto (fun t => |C| * Real.exp (-δ * t)) atTop
    (𝓝 0) by simpa using (Real.tendsto_exp_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg
      (neg_neg_of_pos hδ))).const_mul |C|).eventually_lt_const hρ')
  have hsmall : ∀ q ∈ strip, T₀ ≤ c * q.2 → ‖ξ q‖ < ρ' := fun q hq hqT => by
    have habs : c * q.2 ≤ |q.2| := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [c, le_abs_self, neg_le_abs]
    exact ((hdec q hq).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
      ).trans_lt (hT₀ _ (hqT.trans habs))
  have hgz : ∀ s ∈ Icc (0 : ℝ) 1, g ((s, R'), 0) = extChartAt 𝓘(ℝ, Fin d → ℂ) z z := fun s hs =>
    congrArg (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (hzero (s, R') (h0U s hs).1 hR')
  -- the derivative of the limit frame
  set B₀ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun s => fderiv ℝ (fun v => GLUB.chartB Φ J ((s, R'), v)) 0
  have hpot : ∀ s ∈ Icc (0 : ℝ) 1, (l s).inverse.comp (derivWithin l (Icc 0 1) s) = B₀ s := by
    intro s hs
    set p₀ : ℝ × ℝ := (s, R')
    set q₀ : (ℝ × ℝ) × (Fin d → ℂ) := (p₀, 0)
    have hq₀ : q₀ ∈ U := h0U s hs
    have hg2 : ContDiffAt ℝ ∞ g q₀ := hg.contDiffAt (hU.mem_nhds hq₀)
    have hDg : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) q₀) q₀ :=
      ((hg2.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
        (by simp)).hasFDerivAt
    set D := fderiv ℝ (fderiv ℝ g) q₀
    have hsym : ∀ u w, D u w = D w u := fun u w =>
      ContDiffAt.isSymmSndFDerivAt hg2 (by simp; exact WithTop.coe_le_coe.2 le_top) u w
    have hline : HasDerivAt (fun s' : ℝ => ((s', R'), (0 : Fin d → ℂ)))
        (((1 : ℝ), (0 : ℝ)), (0 : Fin d → ℂ)) s :=
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s R')).prodMk (hasDerivAt_const s _)
    have hDl : HasDerivAt l ((D (((1 : ℝ), (0 : ℝ)), (0 : Fin d → ℂ))).comp
        (inr ℝ (ℝ × ℝ) (Fin d → ℂ))) s := by
      have h1 : HasDerivAt (fun s' : ℝ => fderiv ℝ g ((s', R'), (0 : Fin d → ℂ)))
          (D (((1 : ℝ), (0 : ℝ)), (0 : Fin d → ℂ))) s := hDg.comp_hasDerivAt s hline
      simpa using h1.clm_comp (hasDerivAt_const s (inr ℝ (ℝ × ℝ) (Fin d → ℂ)))
    rw [hDl.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
    -- the identity of the term of order zero, differentiated in the fibre
    have hfib : HasFDerivAt (fun v : Fin d → ℂ => (p₀, v)) (inr ℝ (ℝ × ℝ) (Fin d → ℂ)) 0 :=
      hasFDerivAt_prodMk_right p₀ 0
    have hBd : HasFDerivAt (fun v => GLUB.chartB Φ J (p₀, v)) (B₀ s) 0 := by
      have hcd : ContDiffOn ℝ ∞ (fun v => GLUB.chartB Φ J (p₀, v)) (ball 0 ρ) :=
        (contDiffOn_chartPotential h hJ).2.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun v hv => ⟨⟨hs, mem_univ _⟩, hv⟩
      exact ((hcd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self h.radius_pos))).differentiableAt
        (by simp)).hasFDerivAt
    have hid : (fun v => fderiv ℝ g (p₀, v) ((0 : ℝ × ℝ), GLUB.chartB Φ J (p₀, v))) =ᶠ[𝓝 0]
        fun v => fderiv ℝ g (p₀, v) (((1 : ℝ), (0 : ℝ)), (0 : Fin d → ℂ)) := by
      filter_upwards [hfib.continuousAt.preimage_mem_nhds (hU.mem_nhds hq₀)] with v hv
      obtain ⟨hi, -, hb⟩ := GLUB.chart_coefficients_eq (J := J)
        (mdifferentiableAt_chart h hv.1) hv.2 (h.isInvertible _ hv.1)
      have ht0 : fderiv ℝ g (p₀, v) (((0 : ℝ), (1 : ℝ)), (0 : Fin d → ℂ)) = 0 := by
        rw [(hloc p₀ v hv.1 hR').fderiv_eq]
        have hP : HasFDerivAt (fun a : (ℝ × ℝ) × (Fin d → ℂ) => ((a.1.1, R'), a.2))
            (((inl ℝ ℝ ℝ).comp ((fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (Fin d → ℂ)))).prod
              (snd ℝ (ℝ × ℝ) (Fin d → ℂ))) (p₀, v) :=
          ((((inl ℝ ℝ ℝ).comp ((fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (Fin d → ℂ)))).prod
            (snd ℝ (ℝ × ℝ) (Fin d → ℂ))).hasFDerivAt.add_const
              (((0 : ℝ), R'), (0 : Fin d → ℂ))).congr_of_eventuallyEq
            (Eventually.of_forall fun a => by simp)
        have hgd : HasFDerivAt g (fderiv ℝ g (p₀, v)) ((p₀.1, R'), v) :=
          ((hg.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
        rw [show (fun q : (ℝ × ℝ) × (Fin d → ℂ) => g ((q.1.1, R'), q.2)) =
          g ∘ fun a => ((a.1.1, R'), a.2) from rfl, (hgd.comp (x := (p₀, v)) hP).fderiv]
        simp [Prod.mk_zero_zero]
      rw [hb]
      refine (hi.self_apply_inverse _).trans ?_
      rw [ht0, map_zero, add_zero]
    have hd₁ : HasFDerivAt (fun v => fderiv ℝ g (p₀, v)) (D.comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))) 0 :=
      hDg.comp (0 : Fin d → ℂ) hfib
    have hL := hd₁.clm_apply ((hasFDerivAt_const (0 : ℝ × ℝ) (0 : Fin d → ℂ)).prodMk hBd)
    have hRt := hd₁.clm_apply (hasFDerivAt_const (((1 : ℝ), (0 : ℝ)), (0 : Fin d → ℂ))
      (0 : Fin d → ℂ))
    have key := hL.unique (hRt.congr_of_eventuallyEq hid)
    have hb0 : GLUB.chartB Φ J (p₀, 0) = 0 := by
      refine hab.end_zero p₀ ⟨hs, mem_univ _⟩ (le_of_eq ?_) 0 (mem_univ _)
      show R + 1 = |c * (R + 1)|
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ R + 1 by linarith [h.time_nonneg]),
        show |c| = 1 by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [c], one_mul]
    ext v : 1
    have hv := ContinuousLinearMap.ext_iff.1 key v
    refine (hinv s hs).bijective.1 ?_
    rw [ContinuousLinearMap.comp_apply]
    show l s ((l s).inverse _) = _
    rw [(hinv s hs).self_apply_inverse]
    show D (((1 : ℝ), (0 : ℝ)), (0 : Fin d → ℂ)) ((0 : ℝ × ℝ), v) =
      fderiv ℝ g q₀ ((0 : ℝ × ℝ), B₀ s v)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.flip_apply, inr_apply, zero_apply, map_zero, hb0, zero_add,
      Prod.mk_zero_zero] at hv ⊢
    rw [hsym]
    rw [hv.symm, add_zero]
  -- the limits
  obtain ⟨-, -, hDA, hDB⟩ := contDiffOn_chartPotential h hJ
  have hlsm : ContDiffOn ℝ ∞ l (Icc 0 1) :=
    (hg'.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
      fun s hs => h0U s hs).clm_comp contDiffOn_const
  refine ⟨l, fun s => (l s).inverse, fun s hs => ⟨?_, ?_⟩, hlsm,
    ⟨max T T₀, fun p hp hpT => ?_⟩,
    ?_, ?_, ?_⟩
  · exact ContinuousLinearMap.ext fun v => (hinv s hs).self_apply_inverse v
  · exact ContinuousLinearMap.ext fun v => (hinv s hs).inverse_apply_self v
  · rw [extChartAt_source]
    exact (hval p hp ((le_max_left _ _).trans hpT)
      (hsmall p hp ((le_max_right _ _).trans hpT))).1
  · refine convergesAtEnd_congr (convergesAtEnd_comp_section hρ' hGmap hξ hδ hdec σ (T := T)
      fun q hq hqT hqξ => ?_) fun s hs => (hgz s hs).symm
    exact (hval q hq hqT hqξ).2.1
  · exact convergesAtEnd_comp_section hρ' hGfr hξ hδ hdec σ (T := T)
      fun q hq hqT hqξ => (hval q hq hqT hqξ).2.2
  · refine convergesAtEnd_congr (l := B₀) ?_ fun s hs => hpot s hs
    have hbd := hasUniformDerivBounds_chartPotential h hJ hab hr hrρ hξ hξr
    have hB₀ : ContDiffOn ℝ ∞ B₀ (Icc 0 1) :=
      (contDiffOn_freeze hDB R').comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun s hs => ⟨hs, mem_ball_self h.radius_pos⟩
    obtain ⟨δ₁, hδ₁, C₁, T₁, hd₁⟩ := exists_decay_end σ (hasBoundedDerivs_end hξ σ 0) hδ
      (fun p hp _ => hdec p hp) 1
    obtain ⟨CA, hCA0, hCA⟩ := (hasUniformDerivBounds_comp_section (R := R + 1) hr hrρ hDA
      (fun s hs t ht v hv =>
        (fderiv_chart_coefficients_static hab hs (.inl ⟨ht, le_rfl⟩) hv).1)
      (fun s hs t ht v hv =>
        (fderiv_chart_coefficients_static hab hs (.inr ⟨ht, le_rfl⟩) hv).1) hξ hξr).exists_norm_le
    obtain ⟨-, L, hL⟩ := hasBoundedDerivs_comp_static hr hrρ (contDiffOn_freeze hDB R')
    set T' := max T T₁
    refine convergesAtEnd_of_decay σ (T := T') (hasBoundedDerivs_end hbd σ T') hB₀
      (lt_min hδ hδ₁) (C := |C₁| * CA + |L| * |C|) fun p hp hpT => ?_
    have hpR : (R + 1 ≤ p.2 ∧ R + 1 ≤ R') ∨ (p.2 ≤ -(R + 1) ∧ R' ≤ -(R + 1)) := by
      have hT : R + 1 ≤ c * p.2 := (le_max_left _ _).trans hpT
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact .inl ⟨by simpa [c] using hT, by simp [R', c]⟩
      · exact .inr ⟨by simp [c] at hT; linarith, by simp [R', c]⟩
    have hball : ξ p ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_zero_iff.2 ((hξr p hp).trans_lt hrρ)
    have hexp : ∀ e, min δ δ₁ ≤ e →
        Real.exp (-e * |p.2|) ≤ Real.exp (-(min δ δ₁) * |p.2|) := fun e he =>
      Real.exp_le_exp.2 (by nlinarith [abs_nonneg p.2])
    have hw : ‖fderivWithin ℝ ξ strip p (0, 1)‖ ≤ |C₁| * Real.exp (-(min δ δ₁) * |p.2|) := by
      have h1 := hd₁ p hp ((le_max_right _ _).trans hpT)
      rw [norm_iteratedFDerivWithin_one _ (TR.uniqueDiffOn_strip p hp)] at h1
      refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans (mul_le_mul (le_abs_self C₁)
        (hexp δ₁ (min_le_right _ _)) (Real.exp_pos _).le (abs_nonneg _))
      rw [show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one]
      exact h1
    have h2 : ‖fderiv ℝ (fun v => GLUB.chartB Φ J (p, v)) (ξ p) - B₀ p.1‖ ≤
        |L| * |C| * Real.exp (-(min δ δ₁) * |p.2|) := by
      rw [show fderiv ℝ (fun v => GLUB.chartB Φ J (p, v)) (ξ p) =
        fderiv ℝ (fun v => GLUB.chartB Φ J ((p.1, R'), v)) (ξ p) from
          (fderiv_chart_coefficients_static hab hp.1 hpR hball).2, mul_assoc]
      refine (hL p.1 hp.1 (ξ p) (by simpa using hξr p hp)).trans ?_
      rw [sub_zero]
      exact mul_le_mul (le_abs_self L) ((hdec p hp).trans (mul_le_mul (le_abs_self C)
        (hexp δ (min_le_left _ _)) (Real.exp_pos _).le (abs_nonneg C))) (norm_nonneg _)
          (abs_nonneg L)
    rw [potential_chartRep, chartPotential, add_sub_assoc]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_) h2
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hCA () p hp) (norm_nonneg v))) hw (norm_nonneg _)
        (by positivity)).trans_eq ?_
    ring

end FurtherProofs.RationalSurgery.FloerAnalysis.Transverse
