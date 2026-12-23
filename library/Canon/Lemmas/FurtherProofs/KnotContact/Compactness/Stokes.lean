/-
Stokes' theorem for curves with edges on a conical Lagrangian.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.HalfForms
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitEnergy
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The energy between half circles

The energy of a curve between a half circle and smaller ones inside it is the difference of the
actions, as the form `f p dq` vanishes along the edges.

## Main results

* `KnotContact.Compactness.IsFamily.energy_eq`: the energy between half circles.
* `KnotContact.Compactness.IsFamily.energy_eq_circle`: the energy of a disc in the plane.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace KnotContact.Compactness

variable {𝒯 : Set Target} {L : Set Phase} {S D : Set ℂ} {T : Target} {u : ℂ → Phase} {z : ℂ}

/-- The form `f p dq` pulled back to the closed domain `S`. -/
private def pullback (T : Target) (S : Set ℂ) (u : ℂ → Phase) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  T.weight (u z) • ((innerSL ℝ (u z).2).comp
    ((ContinuousLinearMap.fst ℝ Space Space).comp (fderivWithin ℝ u S z)))

private theorem halfAction_eq (T : Target) (u : ℂ → Phase) (x r : ℝ) :
    T.halfAction u x r = halfIntegral (pullback T upperHalf u) x r := rfl

private theorem contDiffOn_pullback (hT : ContDiffOn ℝ ∞ T.weight punctured)
    (hS : UniqueDiffOn ℝ S) (hu : IsCurve T.acs L S D u) :
    ContDiffOn ℝ 1 (pullback T S u) (D ∩ S) := by
  have h1 : ContDiffOn ℝ 1 (fderivWithin ℝ u S) (D ∩ S) := by
    refine (hu.contDiffOn.fderivWithin (m := 1) ?_ (WithTop.coe_le_coe.2 le_top)).congr
      fun z hz => ?_
    · rw [inter_comm]
      exact hS.inter hu.isOpen
    · rw [inter_comm, fderivWithin_inter (hu.isOpen.mem_nhds hz.1)]
  have h2 : ContDiffOn ℝ 1 u (D ∩ S) := hu.contDiffOn.of_le (by simp)
  exact ((hT.of_le (by simp)).comp h2 hu.mapsTo).smul
    (((innerSL ℝ).contDiff.comp_contDiffOn h2.snd).clm_comp (contDiffOn_const.clm_comp h1))

private theorem fderiv_pullback (hT : ContDiffOn ℝ ∞ T.weight punctured)
    (hu : IsCurve T.acs L S D u) (hz : z ∈ D) (hS : z ∈ interior S) :
    fderiv ℝ (pullback T S u) z 1 Complex.I - fderiv ℝ (pullback T S u) z Complex.I 1 =
      T.density S u z := by
  have hn : D ∩ S ∈ 𝓝 z :=
    Filter.inter_mem (hu.isOpen.mem_nhds hz) (mem_interior_iff_mem_nhds.1 hS)
  have hp : IsOpen punctured := isOpen_ne.preimage continuous_snd
  have h1 : ContDiffAt ℝ ∞ u z := hu.contDiffOn.contDiffAt hn
  have h2 : HasFDerivAt T.weight _ (u z) := ((hT.contDiffAt (hp.mem_nhds (hu.mapsTo
    (mem_of_mem_nhds hn)))).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fderiv ℝ u) _ z :=
    ((h1.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero).hasFDerivAt
  have h4 := (h1.differentiableAt (by simp)).hasFDerivAt
  have h5 : pullback T S u =ᶠ[𝓝 z] fun w => T.weight (u w) • ((innerSL ℝ (u w).2).comp
      ((ContinuousLinearMap.fst ℝ Space Space).comp (fderiv ℝ u w))) := by
    filter_upwards [isOpen_interior.mem_nhds hS] with w hw
    rw [pullback, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hw)]
  have h6 := (h2.comp z h4).smul (((innerSL ℝ).hasFDerivAt.comp z h4.snd).clm_comp
    ((hasFDerivAt_const (ContinuousLinearMap.fst ℝ Space Space) z).clm_comp h3))
  have h7 : fderiv ℝ (fderiv ℝ u) z 1 Complex.I = fderiv ℝ (fderiv ℝ u) z Complex.I 1 :=
    h1.isSymmSndFDerivAt
      (minSmoothness_of_isRCLikeNormedField.trans_le (WithTop.coe_le_coe.2 le_top)) 1 Complex.I
  have h8 := (h6.congr_of_eventuallyEq h5).fderiv
  rw [h8, Target.density, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hS), Target.area,
    liouvillePairing]
  simp [h7, innerSL_apply_apply ℝ]
  ring

private theorem pullback_apply_one (hL : IsLagrangianCone L)
    (hu : IsCurve T.acs L upperHalf D u) {t : ℝ} (ht : (t : ℂ) ∈ D) :
    pullback T upperHalf u t 1 = 0 := by
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hu.isOpen _ ht
  have hD (τ : ℝ) : ((t + ε / 2 * Real.sin τ : ℝ) : ℂ) ∈ D := by
    refine hεD ?_
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, add_sub_cancel_left,
      norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    nlinarith [Real.abs_sin_le_one τ]
  have hre (a : ℝ) : (a : ℂ) ∈ upperHalf := by simp [upperHalf]
  have hfr (a : ℝ) : (a : ℂ) ∈ frontier upperHalf := by
    rw [upperHalf, Complex.frontier_setOfPred_le_im]
    simp
  have h1 : ContDiff ℝ ∞ fun τ : ℝ => u (t + ε / 2 * Real.sin τ : ℝ) :=
    hu.contDiffOn.comp_contDiff (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.add (contDiff_const.mul Real.contDiff_sin))) fun τ => ⟨hD τ, hre _⟩
  have h2 := hL.inner_eq_zero _ h1 (fun τ => hu.boundary ⟨hD τ, hfr _⟩) 0
  have h3 : HasDerivAt (fun τ : ℝ => ((t + ε / 2 * Real.sin τ : ℝ) : ℂ)) (ε / 2 : ℝ) 0 := by
    simpa using (((Real.hasDerivAt_sin 0).const_mul (ε / 2)).const_add t).ofReal_comp
  have h4 : HasFDerivWithinAt u (fderivWithin ℝ u upperHalf t) upperHalf
      ((t + ε / 2 * Real.sin 0 : ℝ) : ℂ) := by
    have h := (hu.contDiffOn.differentiableOn (by simp)) t ⟨ht, hre t⟩
    rw [inter_comm, differentiableWithinAt_inter (hu.isOpen.mem_nhds ht)] at h
    simpa using h.hasFDerivWithinAt
  have h5 := HasFDerivWithinAt.comp_hasDerivWithinAt
    (f := fun τ : ℝ => ((t + ε / 2 * Real.sin τ : ℝ) : ℂ)) 0 h4
    (h3.hasDerivWithinAt (s := univ)) fun τ _ => hre _
  rw [hasDerivWithinAt_univ] at h5
  have h6 : (fderivWithin ℝ u upperHalf t) ((ε / 2 : ℝ) : ℂ) =
      (ε / 2) • fderivWithin ℝ u upperHalf t 1 := by
    rw [← map_smul]
    simp
  have h7 : deriv (fun τ : ℝ => u (t + ε / 2 * Real.sin τ : ℝ)) 0 = _ := h5.deriv
  rw [h7, h6] at h2
  have h8 : ⟪(u t).2, (fderivWithin ℝ u upperHalf t 1).1⟫ = 0 := by
    simpa [real_inner_smul_right, hε.ne'] using h2
  simp [pullback, innerSL_apply_apply ℝ, h8]

/-- **Stokes.**  The energy of a curve between a half circle and smaller ones inside it is the
difference of the actions. -/
theorem IsFamily.energy_eq (h : IsFamily 𝒯) (hL : IsLagrangianCone L) {T : Target} (hT : T ∈ 𝒯)
    {D : Set ℂ} {u : ℂ → Phase} (hu : IsCurve T.acs L upperHalf D u) {κ : Type*} [Fintype κ]
    {x r : ℝ} {p s : κ → ℝ} (hr : 0 < r) (hs : ∀ i, 0 < s i) (hin : ∀ i, |p i - x| + s i < r)
    (hap : ∀ i j, i ≠ j → s i + s j < |p i - p j|)
    (hD : (closedBall (x : ℂ) r \ ⋃ i, ball (p i : ℂ) (s i)) ∩ upperHalf ⊆ D) :
    ∑ i, T.halfAction u (p i) (s i) ≤ T.halfAction u x r ∧
      T.energy upperHalf (ball (x : ℂ) r \ ⋃ i, closedBall (p i : ℂ) (s i)) u =
        ENNReal.ofReal (T.halfAction u x r - ∑ i, T.halfAction u (p i) (s i)) := by
  have hD' : ∀ z ∈ upperHalf, ‖z - x‖ ≤ r → (∀ i ∈ Finset.univ, s i ≤ ‖z - p i‖) → z ∈ D :=
    fun z hz hzr hzs => hD ⟨⟨by simpa [dist_eq_norm] using hzr, by simpa [dist_eq_norm] using hzs⟩,
      hz⟩
  have hpull := contDiffOn_pullback (S := upperHalf) (h.contDiffOn_weight T hT)
    (fun z hz => uniqueDiffWithinAt_upper hz) hu
  have key := setIntegral_halfCurl hr hs hin hap Finset.univ hu.isOpen hpull
    (fun t => pullback_apply_one hL hu) hD'
  set W : Set ℂ := {z | 0 < z.im ∧ ‖z - x‖ < r ∧ ∀ i ∈ Finset.univ, s i < ‖z - p i‖} with hW
  have hWD {z : ℂ} (hz : z ∈ W) : z ∈ D :=
    hD' z hz.1.le hz.2.1.le fun i hi => (hz.2.2 i hi).le
  have hWm : MeasurableSet W := (isOpen_halfRegion p s Finset.univ).measurableSet
  have hcurl : EqOn (halfCurl (pullback T upperHalf u)) (T.density upperHalf u) W := fun z hz => by
    rw [halfCurl, fderivWithin_upperHalf hz.1]
    exact fderiv_pullback (h.contDiffOn_weight T hT) hu (hWD hz)
      (mem_interior_iff_mem_nhds.2 (upperHalf_mem_nhds hz.1))
  have hint : IntegrableOn (T.density upperHalf u) W :=
    (integrableOn_halfCurl hu.isOpen hpull hD').congr_fun hcurl hWm
  have h0 : ∀ z ∈ W, 0 ≤ T.density upperHalf u z := fun z hz =>
    h.density_nonneg hT hu ⟨hWD hz, hz.1.le⟩
  rw [setIntegral_congr_fun hWm hcurl] at key
  simp only [halfAction_eq]
  rw [← key]
  refine ⟨sub_nonneg.1 (key ▸ setIntegral_nonneg hWm h0), ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem hWm h0), Target.energy]
  refine setLIntegral_congr (Filter.eventuallyEq_set.2 ?_)
  have hnull : volume {z : ℂ | z.im = 0} = 0 :=
    Measure.addHaar_submodule volume (LinearMap.ker Complex.imLm) fun h => by
      have h1 : Complex.I ∈ LinearMap.ker Complex.imLm := h ▸ Submodule.mem_top
      simp at h1
  filter_upwards [compl_mem_ae_iff.2 hnull] with z hz
  have h1 : 0 ≤ z.im ↔ 0 < z.im := ⟨fun h => h.lt_of_ne' hz, le_of_lt⟩
  simp [hW, upperHalf, dist_eq_norm, h1]
  tauto

/-- **Stokes' theorem for a disc in the plane.** -/
theorem IsFamily.energy_eq_circle (h : IsFamily 𝒯) (hT : T ∈ 𝒯) (hu : IsCurve T.acs L univ univ u)
    {r : ℝ} (hr : 0 < r) :
    T.energy univ (ball 0 r) u = ENNReal.ofReal (∫ t in (0 : ℝ)..2 * Real.pi,
      T.form (u (r * Complex.exp (t * Complex.I))) (fderiv ℝ u (r * Complex.exp (t * Complex.I))
        (r * Complex.exp (t * Complex.I) * Complex.I))) := by
  have hA := contDiffOn_pullback (h.contDiffOn_weight T hT) uniqueDiffOn_univ hu
  rw [univ_inter, contDiffOn_univ] at hA
  have hd : EqOn (T.density univ u) (fun z => fderiv ℝ (pullback T univ u) z 1 Complex.I -
      fderiv ℝ (pullback T univ u) z Complex.I 1) (ball 0 r) := fun z _ =>
    (fderiv_pullback (h.contDiffOn_weight T hT) hu (mem_univ z) (by simp)).symm
  have hA' := hA.continuous_fderiv one_ne_zero
  have hint : IntegrableOn (T.density univ u) (ball 0 r) :=
    (((((hA'.clm_apply continuous_const).clm_apply continuous_const).sub ((hA'.clm_apply
      continuous_const).clm_apply continuous_const)).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : ℂ) r)).mono_set ball_subset_closedBall).congr_fun hd.symm
          measurableSet_ball
  have key := setIntegral_sector (x := 0) (α := -Real.pi) (β := Real.pi) hr.le
    (by linarith [Real.pi_pos]) hA.continuous.continuousOn hA'.continuousOn
    (fun _ _ _ _ => mem_univ _) fun _ _ _ _ => (hA.differentiable one_ne_zero _).hasFDerivAt
  rw [Target.energy, inter_univ, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z => h.density_nonneg hT hu (by simp)),
    setIntegral_congr_fun measurableSet_ball hd, setIntegral_polar (x := 0)
      (Q := Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi) measurableSet_ball
      (measurableSet_Ioo.prod measurableSet_Ioo) ?_ ?_, key]
  · have e1 : Complex.exp ((-Real.pi : ℝ) * Complex.I) =
        Complex.exp ((Real.pi : ℝ) * Complex.I) := by
      rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
    have hper : Function.Periodic (fun t : ℝ => pullback T univ u (r * Complex.exp (t * Complex.I))
        (r * Complex.exp (t * Complex.I) * Complex.I)) (2 * Real.pi) := fun t => by
      have : Complex.exp ((t + 2 * Real.pi : ℝ) * Complex.I) = Complex.exp (t * Complex.I) := by
        rw [Complex.ofReal_add, add_mul]
        simpa using Complex.exp_periodic (t * Complex.I)
      simp only [this]
    have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
    simp only [e1, sub_self, zero_add, Complex.ofReal_zero, zero_mul, map_zero,
      intervalIntegral.integral_zero, sub_zero]
    rw [h1]
    simp only [pullback, fderivWithin_univ]
    rfl
  · exact fun q hq => ⟨hq.1.1, hq.2⟩
  · intro q hq
    have h0 : 0 < q.1 := hq.1
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos h0, h0, hq.2.1, hq.2.2]

end KnotContact.Compactness
