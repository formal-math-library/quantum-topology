/-
The spinor of a flow line for a perturbation that depends on the time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Continuation

/-!
# Unique continuation for spinors, with a weight

A path `Φ` of spinors for which the square integral of `dΦ/dt + D Φ` is bounded by that of `Φ`, near
each time of an interval, is zero at all these times or at none.  So is the spinor of a flow line
for a tame perturbation with a weight that depends on the time.

## Main results

* `FurtherProofs.MonopoleKnot.spinor_eq_zero_of_integral_le`: paths of spinors.
* `FurtherProofs.MonopoleKnot.spinor_eq_zero_of_weighted_flow`: **flow lines with a weight.**
-/

open scoped ContDiff RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **Unique continuation for paths of spinors** which nearly solve the Dirac equation. -/
theorem spinor_eq_zero_of_integral_le {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    {J : Set ℝ} (hJ : J.OrdConnected)
    (h : ∀ t ∈ J, ∃ C, ∀ᶠ r in 𝓝 t,
      ∫ y, ‖(timeDeriv 1 z r).2 y + diracOperator he u 0 (z r).2 y‖ ^ 2 ∂frameVolume e ≤
        C * ∫ y, ‖(z r).2 y‖ ^ 2 ∂frameVolume e) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (h0 : (z t₀).2 = 0) {t : ℝ}
    (ht : t ∈ J) : (z t).2 = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hdir := contMDiff_direction he u hu hu0
  -- the spinor and its image as paths of pairs
  set w : ℝ → MonopoleFloer.Field Y := fun t => (0, (z t).2) with hw
  set D : ℝ → MonopoleFloer.Field Y := fun t => (0, diracOperator he u 0 (z t).2) with hD
  set w' : ℝ → MonopoleFloer.Field Y := fun t => (0, (timeDeriv 1 z t).2) with hw'
  have hws : IsSmoothFamily w := ⟨contMDiff_const, hz.2⟩
  have hw's : IsSmoothFamily w' := ⟨contMDiff_const, (isSmoothFamily_timeDeriv hz 1).2⟩
  have hDs : IsSmoothFamily D := ⟨contMDiff_const,
    (isSmoothFamily_gradient he hdir hws).2.congr fun p => by simp [gradient, hD, hw]⟩
  have hwt : ∀ t, timeDeriv 1 w t = w' t := fun t => by
    simp only [hw, hw', timeDeriv_one, Pi.zero_apply, deriv_const]
    rfl
  have h0s : IsSmoothMap fun _ : MonopoleFloer.Field Y => (0 : MonopoleFloer.Field Y) :=
    fun n z _ => isSmoothFamily_const ⟨contMDiff_const, contMDiff_const⟩
  have hDt : ∀ t, timeDeriv 1 D t = (0, diracOperator he u 0 (w' t).2) := fun t => by
    rw [timeDeriv_one]
    refine Prod.ext (by simp only [hD, Pi.zero_apply, deriv_const]; rfl) (funext fun y => ?_)
    have h := ((isSmoothMap_gradient hdir h0s).hasDerivAt_comp hws t y).2
    rw [hwt, fieldDerivative_gradient_spinor he (isSmoothField_slice hws t)
      (isSmoothField_slice hw's t).2] at h
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).deriv
    simp [gradient, hD, hw]
  -- in the space of square integrable spinors
  have hL : ∀ {v : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily v → ∀ t,
      MemLp (v t).2 2 (frameVolume e) := fun hv t =>
    (isSmoothField_slice hv t).2.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hin : ∀ {v v' : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v) (hv' : IsSmoothFamily v')
      (h1 : ∀ t, (v t).1 = 0) (t : ℝ), ⟪(hL hv t).toLp, (hL hv' t).toLp⟫ =
        fieldInner e (v t) (v' t) := fun hv hv' h1 t => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hL hv t).coeFn_toLp, (hL hv' t).coeFn_toLp] with y h2 h3
    simp [h2, h3, h1]
  have hsq : ∀ t, ‖(hL hws t).toLp‖ ^ 2 = fieldInner e (w t) (w t) := fun t => by
    rw [← real_inner_self_eq_norm_sq, hin hws hws fun _ => rfl]
  have hcomm : ∀ x x' : MonopoleFloer.Field Y, fieldInner e x x' = fieldInner e x' x :=
    fun x x' => by simp only [fieldInner, real_inner_comm, mul_comm]
  have key := InstantonKnot.eq_zero_of_norm_add_le (u := fun t => (hL hws t).toLp)
    (u' := fun t => (hL hw's t).toLp) (w := fun t => (hL hDs t).toLp) hJ
    (fun t _ => ?_) (fun t _ => ?_) (fun t ht => ?_) ht₀ ?_ ht
  · by_contra h
    have h1 := integral_norm_sq_pos he (isSmoothField_slice hz t).2.continuous h
    have h2 := hsq t
    rw [key] at h2
    simp [fieldInner, hw] at h2
    linarith
  · simp only [hsq, hin hws hw's fun _ => rfl]
    refine (hasDerivAt_fieldInner_path he hws hws t).congr_deriv ?_
    rw [hwt, hcomm, two_mul]
  · simp only [hin hws hDs fun _ => rfl, hin hw's hDs fun _ => rfl]
    refine (hasDerivAt_fieldInner_path he hws hDs t).congr_deriv ?_
    rw [hwt, hDt, two_mul]
    congr 1
    have h := integral_inner_diracOperator he hu hu0 (a := 0) contMDiff_const
      (isSmoothField_slice hws t).2 (isSmoothField_slice hw's t).2
    simpa [fieldInner, hw, hw', hD, real_inner_comm] using h.symm
  · obtain ⟨C, hC⟩ := h t ht
    refine ⟨√|C|, hC.mono fun r hr => ?_⟩
    have hR : IsSmoothFamily (w' + D) := ⟨hw's.1.add hDs.1, hw's.2.add hDs.2⟩
    have h1 : (hL hw's r).toLp + (hL hDs r).toLp = (hL hR r).toLp := rfl
    have h2 : ‖(hL hR r).toLp‖ ^ 2 = ∫ y, ‖(w' r).2 y + (D r).2 y‖ ^ 2 ∂frameVolume e := by
      rw [← real_inner_self_eq_norm_sq, hin hR hR fun _ => by simp [hw', hD]]
      simp [fieldInner, hw', hD]
    have h3 : ‖(hL hws r).toLp‖ ^ 2 = ∫ y, ‖(z r).2 y‖ ^ 2 ∂frameVolume e := by
      rw [hsq]
      simp [fieldInner, hw]
    rw [h1]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (abs_nonneg C), h2, h3]
    exact hr.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (integral_nonneg fun y => sq_nonneg _))
  · exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      ((hsq t₀).trans (by simp [fieldInner, hw, h0])))

/-- **The spinor of a flow line** with a weight is zero at all times or at none. -/
theorem spinor_eq_zero_of_weighted_flow (hq : IsTame he u q) {β : ℝ → ℝ} (hβ : Continuous β)
    {J : Set ℝ} (hJ : J.OrdConnected) (hJo : IsOpen J) {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z)
    (hflow : ∀ t ∈ J, (timeDeriv 1 z t).2 = -(gradient he u (β t • q) (z t)).2) {t₀ : ℝ}
    (ht₀ : t₀ ∈ J) (h0 : (z t₀).2 = 0) {t : ℝ} (ht : t ∈ J) : (z t).2 = 0 := by
  have hdir := contMDiff_direction he u hu hu0
  refine spinor_eq_zero_of_integral_le he hu hu0 hz hJ (fun t ht => ?_) ht₀ h0 ht
  obtain ⟨C, hC⟩ := exists_integral_spinor_le hq hu0 hdir hz t
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    (isCompact_univ (X := Y))).exists_bound_of_continuousOn
      (f := fun p : ℝ × Y => imQCLM ((z p.1).1 p.2))
      (imQCLM.continuous.comp hz.1.continuous).continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := t - 1) (b := t + 1)).exists_bound_of_continuousOn
    hβ.continuousOn
  refine ⟨K ^ 2 / 2 + 2 * B ^ 2 * |C|, ?_⟩
  filter_upwards [hC, Icc_mem_nhds (sub_one_lt t) (lt_add_one t), hJo.mem_nhds ht] with r hr hrt hrJ
  have h4 (y : Y) : ‖(timeDeriv 1 z r).2 y + diracOperator he u 0 (z r).2 y‖ ^ 2 ≤
      K ^ 2 / 2 * ‖(z r).2 y‖ ^ 2 + 2 * B ^ 2 * ‖(q (z r)).2 y‖ ^ 2 := by
    set S := spinorSMul (direction he u y) Complex.I (clifford ((z r).1 y) ((z r).2 y))
    have h5 : (timeDeriv 1 z r).2 y + diracOperator he u 0 (z r).2 y =
        (1 / 2 : ℝ) • S - β r • (q (z r)).2 y := by
      simp only [hflow r hrJ, Pi.neg_apply, gradient, diracOperator, Pi.zero_apply, Pi.smul_apply,
        Prod.smul_snd]
      rw [dirac_eq_add he u y ((z r).1 y)]
      abel
    have h6 : ‖S‖ ≤ K * ‖(z r).2 y‖ := by
      rw [norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (by simp), clifford, norm_mul]
      exact mul_le_mul_of_nonneg_right (hK (r, y) ⟨hrt, mem_univ y⟩) (norm_nonneg _)
    have h7 : ‖(1 / 2 : ℝ) • S - β r • (q (z r)).2 y‖ ≤ ‖S‖ / 2 + B * ‖(q (z r)).2 y‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg one_half_pos.le]
      linarith [mul_le_mul_of_nonneg_right (hB r hrt) (norm_nonneg ((q (z r)).2 y))]
    rw [h5]
    have h8 := pow_le_pow_left₀ (norm_nonneg _) h7 2
    have h9 := pow_le_pow_left₀ (norm_nonneg _) h6 2
    nlinarith [sq_nonneg (‖S‖ / 2 - B * ‖(q (z r)).2 y‖)]
  have hzr := isSmoothField_slice hz r
  have i1 : Integrable (fun y => ‖(timeDeriv 1 z r).2 y + diracOperator he u 0 (z r).2 y‖ ^ 2)
      (frameVolume e) := by
    have h5 := isSmoothField_gradient he hdir (x := (0, (z r).2))
      ⟨contMDiff_const, (isSmoothField_slice hz r).2⟩
    refine integrable_frameVolume he
      (((isSmoothField_slice (isSmoothFamily_timeDeriv hz 1) r).2.continuous.add ?_).norm.fun_pow 2)
    simpa [gradient] using h5.2.continuous
  have i2 : Integrable (fun y => ‖(z r).2 y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hzr.2.continuous.norm.fun_pow 2)
  have i3 : Integrable (fun y => ‖(q (z r)).2 y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he ((isSmoothField_apply hq.smooth hzr).2.continuous.norm.fun_pow 2)
  have h5 := integral_mono i1 ((i2.const_mul _).add (i3.const_mul _)) h4
  simp only [Pi.add_apply] at h5
  rw [integral_add (i2.const_mul _) (i3.const_mul _), integral_const_mul,
    integral_const_mul] at h5
  have h6 : 0 ≤ ∫ y, ‖(z r).2 y‖ ^ 2 ∂frameVolume e := integral_nonneg fun y => sq_nonneg _
  have h7 := mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_right (le_abs_self C) h6))
    (by positivity : 0 ≤ 2 * B ^ 2)
  linarith

end FurtherProofs.MonopoleKnot
