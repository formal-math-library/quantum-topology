/-
Curves between two half circles in the coordinate of the strip, and the growth of the action.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.NeckRates
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Stokes

/-!
# Curves on a neck of the strip

A curve on a half annulus is a curve on a neck of the strip in the coordinate `log (z - x)`.  By
Stokes' theorem the action of the half circles grows with the logarithm of the radius at the rate of
the energy density on them.

## Main results

* `KnotContact.Compactness.IsBoundedCurve.comp_exp`: curves in the coordinate of the strip.
* `KnotContact.Compactness.IsFamily.hasDerivAt_halfAction`: the growth of the action.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {T : Target} {u : ℂ → Phase} {x t t' : ℝ}

private theorem measurableSet_strip (a b : ℝ) :
    MeasurableSet ({w | a < w.re ∧ w.re < b} ∩ endStrip) :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).measurableSet.inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)).measurableSet

/-- Integrals over a rectangle of the strip. -/
private theorem setIntegral_strip {f : ℂ → ℝ} {F : ℝ × ℝ → ℝ} (hF : Continuous F) {a b : ℝ}
    (hab : a ≤ b)
    (h : ∀ w ∈ endStrip, a ≤ w.re → w.re ≤ b → f w = F (w.re, w.im)) :
    IntegrableOn f ({w | a < w.re ∧ w.re < b} ∩ endStrip) ∧
      ∫ w in {w | a < w.re ∧ w.re < b} ∩ endStrip, f w =
        ∫ r in a..b, ∫ θ in (0 : ℝ)..Real.pi, F (r, θ) := by
  have he : MeasurePreserving Complex.measurableEquivRealProd.symm :=
    Complex.volume_preserving_equiv_real_prod.symm
  have hemb := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' ({w | a < w.re ∧ w.re < b} ∩ endStrip) =
      Ioo a b ×ˢ Icc 0 Real.pi := rfl
  have hm := measurableSet_strip a b
  have hcongr : EqOn f (fun w => F (w.re, w.im)) ({w | a < w.re ∧ w.re < b} ∩ endStrip) :=
    fun w hw => h w hw.2 hw.1.1.le hw.1.2.le
  have hi : IntegrableOn F (Ioo a b ×ˢ Icc 0 Real.pi) :=
    (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono_left Ioo_subset_Icc_self)
  have hfun : (fun p : ℝ × ℝ => (fun w : ℂ => F (w.re, w.im))
      (Complex.measurableEquivRealProd.symm p)) = F := rfl
  constructor
  · refine IntegrableOn.congr_fun ?_ hcongr.symm hm
    rw [← he.integrableOn_comp_preimage hemb, hpre]
    exact hi
  · rw [setIntegral_congr_fun hm hcongr, ← he.setIntegral_preimage_emb hemb, hpre, hfun,
      Measure.volume_eq_prod, setIntegral_prod _ hi, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Icc_eq_integral_Ioc]

theorem frontier_endStrip : frontier endStrip = {w | w.im = 0 ∨ w.im = Real.pi} := by
  have h : endStrip = Complex.im ⁻¹' Icc 0 Real.pi := rfl
  rw [h, Complex.frontier_preimage_im, frontier_Icc Real.pi_pos.le]
  rfl

theorem neckDepth_pos_iff {w : ℂ} : 0 < neckDepth t t' w ↔ t < w.re ∧ w.re < t' := by
  rw [neckDepth, lt_min_iff, sub_pos, sub_pos]

theorem isOpen_neckDepth (t t' : ℝ) : IsOpen {w | 0 < neckDepth t t' w} :=
  isOpen_lt continuous_const (continuous_neckDepth t t')

/-- The exponential function maps necks of the strip to annuli. -/
theorem exp_mem_annulus {w : ℂ} (hw : 0 < neckDepth t t' w) (x : ℝ) :
    x + Complex.exp w ∈ {z : ℂ | Real.exp t < ‖z - x‖ ∧ ‖z - x‖ < Real.exp t'} := by
  show _ < _ ∧ _ < _
  rw [add_sub_cancel_left, Complex.norm_exp, Real.exp_lt_exp, Real.exp_lt_exp]
  exact neckDepth_pos_iff.1 hw

/-- A curve between two half circles in the coordinate of the strip. -/
theorem IsBoundedCurve.comp_exp (hu : IsBoundedCurve T L R upperHalf
    {z | Real.exp t < ‖z - x‖ ∧ ‖z - x‖ < Real.exp t'} u)
    (hT : ∀ y ∈ punctured, ∀ v, T.acs y (T.acs y v) = -v) :
    IsBoundedCurve T L R endStrip {w | 0 < neckDepth t t' w} fun w => u (x + Complex.exp w) := by
  refine hu.comp (h := fun w => x + Complex.exp w) hT uniqueDiffOn_endStrip (isOpen_neckDepth t t')
    (Complex.differentiable_exp.const_add _).differentiableOn
    (fun w hw => ⟨exp_mem_annulus hw.1 x, exp_mem_upperHalf hw.2 x⟩)
    fun w hw => ⟨exp_mem_annulus hw.1 x, ?_⟩
  rw [frontier_upperHalf]
  rw [frontier_endStrip] at hw
  have h2 := hw.2
  simp only [mem_ofPred_eq] at h2 ⊢
  rw [Complex.add_im, Complex.ofReal_im, Complex.exp_im]
  rcases h2 with h2 | h2 <;> simp [h2]

/-- **The action of a half circle** grows with the logarithm of its radius at the rate of the energy
density on it. -/
theorem IsFamily.hasDerivAt_halfAction (h : IsFamily 𝒯) (hL : IsLagrangianCone L) (hT : T ∈ 𝒯)
    (hu : IsBoundedCurve T L R upperHalf {z | Real.exp t < ‖z - x‖ ∧ ‖z - x‖ < Real.exp t'} u)
    {a : ℝ} (ha : a ∈ Ioo t t') : HasDerivAt (fun a => T.halfAction u x (Real.exp a))
      (∫ θ in (0 : ℝ)..Real.pi, T.density endStrip (fun w => u (x + Complex.exp w))
        (a + θ * Complex.I)) a := by
  set U : ℂ → Phase := fun w => u (x + Complex.exp w)
  set D : Set ℂ := {z | Real.exp t < ‖z - x‖ ∧ ‖z - x‖ < Real.exp t'} with hD
  obtain ⟨a₀, ha₀, ha₀'⟩ := exists_between ha.1
  obtain ⟨b₀, hb₀, hb₀'⟩ := exists_between ha.2
  have hπ := Real.pi_pos
  -- the density as a continuous function of the plane
  have hU := (hu.comp_exp (h.apply_apply T hT)).toIsCurve
  obtain ⟨F, hF, hFd⟩ : ∃ F : ℝ × ℝ → ℝ, Continuous F ∧ ∀ w ∈ endStrip, a₀ ≤ w.re → w.re ≤ b₀ →
      T.density endStrip U w = F (w.re, w.im) := by
    refine ⟨fun p => T.density endStrip U ⟨max a₀ (min b₀ p.1), max 0 (min Real.pi p.2)⟩, ?_,
      fun w hw h1 h2 => ?_⟩
    · refine (Target.continuousOn_density (h.contDiffOn_weight T hT) hU.contDiffOn hU.isOpen
        uniqueDiffOn_endStrip hU.mapsTo).comp_continuous ?_ fun p => ⟨?_, ?_, ?_⟩
      · have h1 : Continuous fun p : ℝ × ℝ => ((max a₀ (min b₀ p.1) : ℝ) : ℂ) +
            (max 0 (min Real.pi p.2) : ℝ) * Complex.I := by fun_prop
        simpa [Complex.mk_eq_add_mul_I] using h1
      · exact neckDepth_pos_iff.2 ⟨ha₀.trans_le (le_max_left _ _),
          (max_le (ha₀'.trans hb₀).le (min_le_left _ _)).trans_lt hb₀'⟩
      · exact le_max_left _ _
      · exact max_le hπ.le (min_le_left _ _)
    · congr 1
      exact Complex.ext (by simp [h1, h2]) (by simp [hw.1, hw.2])
  have key {b c : ℝ} (hb : a₀ ≤ b) (hbc : b < c) (hc : c ≤ b₀) :
      T.halfAction u x (Real.exp c) - T.halfAction u x (Real.exp b) =
        ∫ r in b..c, ∫ θ in (0 : ℝ)..Real.pi, F (r, θ) := by
    obtain ⟨h1, h2⟩ := h.energy_eq hL hT hu.toIsCurve (κ := Unit) (x := x) (r := Real.exp c)
      (p := fun _ => x) (s := fun _ => Real.exp b) (Real.exp_pos _) (fun _ => Real.exp_pos _)
      (fun _ => by simpa using hbc) (fun i j hij => (hij rfl).elim) fun z hz => by
        have h3 : ‖z - x‖ ≤ Real.exp c := by simpa [dist_eq_norm] using hz.1.1
        have h4 : Real.exp b ≤ ‖z - x‖ := by simpa [dist_eq_norm] using hz.1.2
        exact ⟨(Real.exp_lt_exp.2 (ha₀.trans_le hb)).trans_le h4,
          h3.trans_lt (Real.exp_lt_exp.2 (hc.trans_lt hb₀'))⟩
    obtain ⟨hi, h3⟩ := setIntegral_strip (f := T.density endStrip U) hF hbc.le
      fun w hw h4 h5 => hFd w hw (hb.trans h4) (h5.trans hc)
    have h4 : T.energy endStrip {w | b < w.re ∧ w.re < c} U = T.energy upperHalf
        (ball (x : ℂ) (Real.exp c) \ ⋃ _ : Unit, closedBall (x : ℂ) (Real.exp b)) u := by
      have hball {z : ℂ} : z ∈ ball (x : ℂ) (Real.exp c) \
          ⋃ _ : Unit, closedBall (x : ℂ) (Real.exp b) ↔
            Real.exp b < ‖z - x‖ ∧ ‖z - x‖ < Real.exp c := by
        simp [dist_eq_norm, and_comm]
      refine Target.energy_comp (h := fun w => x + Complex.exp w)
        (hu.contDiffOn.mono (inter_subset_inter_left _ fun z hz => ?_)) ?_ uniqueDiffOn_endStrip
        ?_ ?_ (Complex.differentiable_exp.const_add _).differentiableOn ?_ ?_
      · obtain ⟨h5, h6⟩ := hball.1 hz
        exact ⟨(Real.exp_lt_exp.2 (ha₀.trans_le hb)).trans h5,
          h6.trans (Real.exp_lt_exp.2 (hc.trans_lt hb₀'))⟩
      · simp_rw [iUnion_const]
        exact isOpen_ball.sdiff isClosed_closedBall
      · exact ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)).measurableSet
      · exact (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)
      · intro w hw w' hw' heq
        have h5 := congrArg halfLog (add_left_cancel heq)
        rwa [halfLog_exp hw.2.1 hw.2.2, halfLog_exp hw'.2.1 hw'.2.2] at h5
      · refine Subset.antisymm ?_ fun z hz => ?_
        · rintro _ ⟨w, hw, rfl⟩
          refine ⟨hball.2 ?_, exp_mem_upperHalf hw.2 x⟩
          rw [add_sub_cancel_left, Complex.norm_exp, Real.exp_lt_exp, Real.exp_lt_exp]
          exact hw.1
        · obtain ⟨h5, h6⟩ := hball.1 hz.1
          have h7 : 0 < ‖z - x‖ := (Real.exp_pos b).trans h5
          refine ⟨Complex.log (z - x), ⟨?_, ?_⟩, ?_⟩
          · show _ < _ ∧ _ < _
            rw [Complex.log_re]
            exact ⟨(Real.lt_log_iff_exp_lt h7).2 h5, (Real.log_lt_iff_lt_exp h7).2 h6⟩
          · constructor <;> rw [Complex.log_im]
            exacts [Complex.arg_nonneg_iff.2 (by simpa [upperHalf] using hz.2), Complex.arg_le_pi _]
          · simp [Complex.exp_log (norm_pos_iff.1 h7)]
    have h5 : ∀ w ∈ {w | b < w.re ∧ w.re < c} ∩ endStrip, 0 ≤ T.density endStrip U w :=
      fun w hw => h.density_nonneg hT hU ⟨neckDepth_pos_iff.2
        ⟨ha₀.trans_le (hb.trans hw.1.1.le), hw.1.2.trans_le (hc.trans hb₀'.le)⟩, hw.2⟩
    have hm := measurableSet_strip b c
    rw [← h4, Target.energy, ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_restrict_of_forall_mem hm h5), h3] at h2
    rw [← h3] at h2 ⊢
    have h6 := (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg hm h5)
      (sub_nonneg.2 h1)).1 h2
    simpa using h6.symm
  have hD' : Continuous fun r : ℝ => ∫ θ in (0 : ℝ)..Real.pi, F (r, θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by exact hF) _ _
  refine (((hD'.integral_hasStrictDerivAt a₀ a).hasDerivAt.const_add
    (T.halfAction u x (Real.exp a₀))).congr_deriv ?_).congr_of_eventuallyEq ?_
  · refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le hπ.le] at hθ
    have := hFd (a + θ * Complex.I) (by simpa [endStrip] using hθ) (by simpa using ha₀'.le)
      (by simpa using hb₀.le)
    simpa using this.symm
  · filter_upwards [Ioo_mem_nhds ha₀' hb₀] with b hb
    rw [← key le_rfl hb.1 hb.2.le]
    ring

end KnotContact.Compactness
