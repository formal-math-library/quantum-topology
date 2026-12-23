/-
Framed problems with one end in another complex frame.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FrameFamily

/-!
# Framings in another frame

A change of frame of the half plane that is the identity far out carries the sections for one
boundary condition to those for another and right-hand sides to right-hand sides, and it intertwines
the operators.  So it carries framed problems to framed ones.

## Main results

* `KnotContact.gauge_mem_discSections`, `KnotContact.gauge_mem_discTargets`,
  `KnotContact.dbarOperator_gaugePotential`: the action of a change of frame.
* `KnotContact.EndProblem.IsGauge.gaugePotential_mem`, `KnotContact.EndProblem.IsFramed.gauge`: a
  framed problem in the frame of the operator at its end.
-/

open Set Filter Topology SingularInstanton
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- Exponential decay is a property of the values far out. -/
theorem IsExpDecaying.congr_of_lt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {σ R : ℝ}
    {g g' : ℂ → F} (hg : IsExpDecaying σ g) (h : ∀ w ∈ endStrip, R < σ * w.re → g' w = g w) :
    IsExpDecaying σ g' := fun n => by
  obtain ⟨δ, hδ, C, R', hC⟩ := hg n
  refine ⟨δ, hδ, C, max R' (R + 1), fun w hw hr => ?_⟩
  have h1 : R < σ * w.re := (lt_add_one R).trans_le ((le_max_right _ _).trans hr)
  have h2 : g' =ᶠ[𝓝[endStrip] w] g := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
      (continuous_const.mul Complex.continuous_re)).mem_nhds h1)] with v hv hv' using h v hv hv'
  rw [h2.iteratedFDerivWithin_eq (h w hw h1) n]
  exact hC w hw ((le_max_left _ _).trans hr)

variable {Φ : ℂ → Vec →L[ℂ] Vec}

/-- Far out in the strip a change of frame is the identity. -/
private theorem exists_exp_eq (hfar : IsIdFarOut Φ) :
    ∃ R : ℝ, ∀ w ∈ endStrip, R < 1 * w.re → Φ (Complex.exp w) = .id ℂ Vec := by
  obtain ⟨R, hR⟩ := hfar
  refine ⟨R, fun w hw h => hR _ ?_ ?_⟩
  · exact (mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hw.1 hw.2)).trans_eq
      (Complex.exp_im w).symm
  · rw [Complex.norm_exp]
    linarith [Real.add_one_le_exp w.re]

private theorem contDiffOn_gauge (hΦ : ContDiffOn ℝ ∞ Φ upperHalf) {ξ : ℂ → Vec}
    (hξ : ContDiffOn ℝ ∞ ξ upperHalf) : ContDiffOn ℝ ∞ (fun z => Φ z (ξ z)) upperHalf :=
  ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp_contDiffOn hΦ).clm_apply hξ

private theorem puncturedHalf_none : puncturedHalf (Fin.elim0 : Fin 0 → ℝ) = upperHalf :=
  Set.ext fun _ => and_iff_left fun i => i.elim0

/-- A change of frame carries the sections for one boundary condition to those for another. -/
theorem gauge_mem_discSections (hΦ : ContDiffOn ℝ ∞ Φ upperHalf) (hfar : IsIdFarOut Φ)
    {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} (hF : ∀ (s : ℝ) v, F' s v = Φ s (F s v)) {r : Vec}
    {ξ : ℂ → Vec} (hξ : ξ ∈ discSections (Fin.elim0 : Fin 0 → ℝ) F r) :
    (fun z => Φ z (ξ z)) ∈ discSections (Fin.elim0 : Fin 0 → ℝ) F' r := by
  obtain ⟨h0, hs, hb, -, a, ha⟩ := hξ
  rw [puncturedHalf_none] at hs
  obtain ⟨R, hR⟩ := exists_exp_eq hfar
  refine ⟨fun z hz => by simp only [h0 z hz, map_zero], puncturedHalf_none ▸ contDiffOn_gauge hΦ hs,
    fun s hs => ?_, fun i => i.elim0, a, ha.congr_of_lt (R := R) fun w hw h => ?_⟩
  · obtain ⟨v, hv⟩ := hb s hs
    exact ⟨v, (hF s v).trans (congrArg (Φ s) hv)⟩
  · simp only [hR w hw h, ContinuousLinearMap.id_apply]

/-- A change of frame carries right-hand sides to right-hand sides. -/
theorem gauge_mem_discTargets (hΦ : ContDiffOn ℝ ∞ Φ upperHalf) (hfar : IsIdFarOut Φ)
    {f : ℂ → Vec} (hf : f ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) :
    (fun z => Φ z (f z)) ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) := by
  obtain ⟨h0, hs, -, ha⟩ := hf
  rw [puncturedHalf_none] at hs
  obtain ⟨R, hR⟩ := exists_exp_eq hfar
  refine ⟨fun z hz => by simp only [h0 z hz, map_zero], puncturedHalf_none ▸ contDiffOn_gauge hΦ hs,
    fun i => i.elim0, ha.congr_of_lt (R := R) fun w hw h => ?_⟩
  simp only [hR w hw h, ContinuousLinearMap.id_apply]

/-- The operator in another frame. -/
theorem dbarOperator_gaugePotential (hΦ : ContDiffOn ℝ ∞ Φ upperHalf)
    (hb : ∀ z ∈ upperHalf, Function.Bijective (Φ z)) (B : ℂ → Vec →L[ℝ] Vec) {ξ : ℂ → Vec}
    (hξ : ContDiffOn ℝ ∞ ξ upperHalf) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) (gaugePotential Φ B) ξ = fun z =>
      (Φ z).inverse (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B (fun w => Φ w (ξ w)) z) := by
  funext z
  by_cases hz : z ∈ puncturedHalf (Fin.elim0 : Fin 0 → ℝ)
  swap
  · rw [dbarOperator, dbarOperator, if_neg hz, if_neg hz, map_zero]
  rw [dbarOperator, dbarOperator, if_pos hz, if_pos hz]
  rw [puncturedHalf_none] at hz
  have h1 : HasFDerivWithinAt (fun w => (Φ w).restrictScalars ℝ)
      (fderivWithin ℝ (fun w => (Φ w).restrictScalars ℝ) upperHalf z) upperHalf z :=
    ((((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp_contDiffOn
      hΦ).differentiableOn (by simp)) z hz).hasFDerivWithinAt
  have h2 : fderivWithin ℝ (fun w => Φ w (ξ w)) upperHalf z = _ :=
    (h1.clm_apply (hξ.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin
      (uniqueDiffWithinAt_upper hz)
  have hi := isInvertible_of_bijective (hb z hz)
  simp [gaugePotential, h2, hi.inverse_apply_self]
  module

/-- A change of frame carries forms to forms. -/
theorem gauge_mem_discForms (Φ : ℂ → Vec →L[ℂ] Vec) {k : ℕ} {x : Fin k → ℝ} {q : (ℂ → Vec) → ℝ}
    (hq : q ∈ discForms x) : (fun ξ : ℂ → Vec => q fun z => Φ z (ξ z)) ∈ discForms x := by
  refine Submodule.span_induction (p := fun q _ => (fun ξ : ℂ → Vec => q fun z => Φ z (ξ z)) ∈
    Submodule.span ℝ _) ?_ (zero_mem _) (fun _ _ _ _ h h' => add_mem h h')
    (fun c _ _ h => Submodule.smul_mem _ c h) hq
  rintro _ ⟨z, hz, ℓ, rfl⟩
  exact Submodule.subset_span ⟨z, hz, ℓ.comp ((Φ z).restrictScalars ℝ), rfl⟩

/-- Maps of the half plane in another frame. -/
private theorem inverse_eq_iff (hb : ∀ z ∈ upperHalf, Function.Bijective (Φ z)) {f g : ℂ → Vec}
    (hf : ∀ z ∉ upperHalf, f z = 0) (hg : ∀ z ∉ upperHalf, g z = 0) :
    (fun z => (Φ z).inverse (g z)) = f ↔ (fun z => Φ z (f z)) = g := by
  refine funext_iff.trans ((forall_congr' fun z => ?_).trans funext_iff.symm)
  by_cases hz : z ∈ upperHalf
  · exact (isInvertible_of_bijective (hb z hz)).inverse_apply_eq.trans eq_comm
  · simp [hf z hz, hg z hz]

namespace EndProblem

variable {P : EndProblem} {top : EndOperator} {r : Vec}

/-- In the frame `Φ` the term of order zero is that of `top` far out. -/
theorem IsGauge.gaugePotential_mem (hP : P.IsOver top) (hΦ : P.IsGauge top Φ) :
    gaugePotential Φ P.potential ∈ top.potentials := by
  obtain ⟨hs, hb, ⟨R, hR⟩, -⟩ := hΦ
  obtain ⟨R', -, hR'⟩ := hP.eq_top
  have hr {Ψ : ℂ → Vec →L[ℂ] Vec} (h : ContDiffOn ℝ ∞ Ψ upperHalf) :
      ContDiffOn ℝ ∞ (fun z => (Ψ z).restrictScalars ℝ) upperHalf :=
    (ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp_contDiffOn h
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ (fun w => (Φ w).restrictScalars ℝ) upperHalf)
      upperHalf := (hr hs).fderivWithin (fun z hz => uniqueDiffWithinAt_upper hz) (by simp)
  refine ⟨(hr (contDiffOn_frame_inverse hs hb)).clm_comp (((hd.clm_apply contDiffOn_const).add
    ((hd.clm_apply contDiffOn_const).const_smul Complex.I)).add
      (hP.contDiffOn_potential.clm_comp (hr hs))), max (R + 1) R', fun z hz hm => ?_⟩
  refine (gaugePotential_of_eventuallyEq hz ?_).trans (hR' z hz ((le_max_right _ _).trans hm))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
    continuous_norm).mem_nhds ((lt_add_one R).trans_le ((le_max_left _ _).trans hm)))] with w hw hw'
  exact hR w hw (le_of_lt hw')

/-- A change of frame carries the framed problem to a framed one with the boundary condition of
`top`. -/
theorem IsFramed.gauge (hf : P.IsFramed r) (hΦ : P.IsGauge top Φ) :
    Border.IsFraming
      (⟨P.unknowns, P.equations, fun j z => (Φ z).inverse (P.image j z),
        fun ξ i => P.form i fun z => Φ z (ξ z), 0⟩ : Border (ℂ → Vec) (ℂ → Vec))
      (dbarOperator (Fin.elim0 : Fin 0 → ℝ) (gaugePotential Φ P.potential))
      (discSections (Fin.elim0 : Fin 0 → ℝ) top.frame r) (discTargets (Fin.elim0 : Fin 0 → ℝ))
      (discForms (Fin.elim0 : Fin 0 → ℝ)) := by
  obtain ⟨hs, hb, hfar, hF⟩ := hΦ
  have hi (z : ℂ) (hz : z ∈ upperHalf) := isInvertible_of_bijective (hb z hz)
  have hs' := contDiffOn_frame_inverse hs hb
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  have hF' (s : ℝ) (v) : top.frame s v = (Φ s).inverse (P.frame s v) := by
    rw [hF, (hi s (Complex.ofReal_im s).ge).inverse_apply_self]
  have hgo {ξ : ℂ → Vec} (hξ : ξ ∈ discSections (Fin.elim0 : Fin 0 → ℝ) top.frame r) :=
    gauge_mem_discSections hs hfar hF hξ
  have hback {ξ : ℂ → Vec} (hξ : ξ ∈ discSections (Fin.elim0 : Fin 0 → ℝ) P.frame r) :=
    gauge_mem_discSections hs' hfar.inverse hF' hξ
  refine ⟨fun j => gauge_mem_discTargets hs' hfar.inverse (h1 j), fun i =>
    gauge_mem_discForms Φ (h2 i), fun ξ hξ η hη => ?_, fun c ξ hξ => ?_, fun f hf y => ?_⟩
  · exact .trans (congrArg P.border.Q (funext fun z => map_add (Φ z) _ _))
      (h3 _ (hgo hξ) _ (hgo hη))
  · exact .trans (congrArg P.border.Q (funext fun z => (Φ z).map_smul_of_tower c _))
      (h4 c _ (hgo hξ))
  · have hz {ξ : ℂ → Vec} (h : ∀ z ∉ puncturedHalf (Fin.elim0 : Fin 0 → ℝ), ξ z = 0) :
        ∀ z ∉ upperHalf, ξ z = 0 := puncturedHalf_none ▸ h
    have key (ξ : ℂ → Vec) (hξ : ξ ∈ discSections (Fin.elim0 : Fin 0 → ℝ) top.frame r)
        (p : Fin P.unknowns → ℝ) :
        Border.extend (dbarOperator (Fin.elim0 : Fin 0 → ℝ) (gaugePotential Φ P.potential))
            (fun j z => (Φ z).inverse (P.image j z)) (fun ξ i => P.form i fun z => Φ z (ξ z))
            (0 : Matrix (Fin P.equations) (Fin P.unknowns) ℝ) (ξ, p) = (f, y) ↔
          Border.extend (dbarOperator (Fin.elim0 : Fin 0 → ℝ) P.potential) P.border.ψ P.border.Q
            P.border.M (fun z => Φ z (ξ z), p) = (fun z => Φ z (f z), y) := by
      have h6 : dbarOperator (Fin.elim0 : Fin 0 → ℝ) (gaugePotential Φ P.potential) ξ +
          ∑ j, p j • (fun z => (Φ z).inverse (P.image j z)) = fun z => (Φ z).inverse
            ((dbarOperator (Fin.elim0 : Fin 0 → ℝ) P.potential (fun z => Φ z (ξ z)) +
              ∑ j, p j • P.image j) z) := by
        rw [dbarOperator_gaugePotential hs hb _ (puncturedHalf_none ▸ hξ.2.1)]
        funext z
        simp [Finset.sum_apply, map_sum]
      refine Prod.mk_inj.trans ((and_congr_left' ?_).trans Prod.mk_inj.symm)
      rw [h6, inverse_eq_iff hb (hz hf.1) (hz fun z hz => ?_), eq_comm]
      · rfl
      · have h7 (j) : P.image j z = 0 := (h1 j).1 z hz
        simp [dbarOperator, hz, h7]
    obtain ⟨⟨η, p⟩, ⟨hη, he⟩, hu⟩ := h5 _ (gauge_mem_discTargets hs hfar hf) y
    have hη' := (inverse_eq_iff hb (hz (hback hη).1) (hz hη.1)).1 rfl
    refine ⟨(fun z => (Φ z).inverse (η z), p), ⟨hback hη, (key _ (hback hη) p).2 (by rwa [hη'])⟩,
      ?_⟩
    rintro ⟨ξ, q⟩ ⟨hξ, he'⟩
    obtain ⟨h6, rfl⟩ := Prod.mk.inj (hu (fun z => Φ z (ξ z), q) ⟨hgo hξ, (key ξ hξ q).1 he'⟩)
    exact Prod.ext ((inverse_eq_iff hb (hz hξ.1) (hz hη.1)).2 h6).symm rfl

end EndProblem

end KnotContact

end
