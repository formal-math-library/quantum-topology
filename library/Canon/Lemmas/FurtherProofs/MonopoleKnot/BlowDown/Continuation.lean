/-
The spinor of a flow line of pairs is zero at all times or at none.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Path
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Points
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SpinorBound
import Canon.Lemmas.SeibergWitten.MonopoleMap.Algebra
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Unique continuation for the spinor

The spinor `Φ` of a flow line `(a, Φ)` of the perturbed gradient obeys `dΦ/dt + D_{A₀} Φ = R` with
a term `R` that is bounded by `Φ`, and the Dirac operator is symmetric.  So the spinor is zero at
all times or at none.

## Main results

* `FurtherProofs.MonopoleKnot.hasDerivAt_fieldInner_path`: scalar products along paths.
* `FurtherProofs.MonopoleKnot.integral_inner_diracOperator`: the Dirac operator is symmetric.
* `FurtherProofs.MonopoleKnot.spinor_eq_zero_of_flow`: unique continuation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
/-- The derivative of the scalar product of two smooth paths. -/
theorem hasDerivAt_fieldInner_path {z w : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (hw : IsSmoothFamily w) (t : ℝ) : HasDerivAt (fun s => fieldInner e (z s) (w s))
      (fieldInner e (timeDeriv 1 z t) (w t) + fieldInner e (z t) (timeDeriv 1 w t)) t := by
  have hz' := isSmoothField_slice (isSmoothFamily_timeDeriv hz 1) t
  have hw' := isSmoothField_slice (isSmoothFamily_timeDeriv hw 1) t
  refine (hasDerivAt_integral he (contMDiff_fieldInner hz hw) t).congr_deriv ?_
  rw [fieldInner, fieldInner, ← integral_add
    (integrable_frameVolume he (continuous_fieldInner hz' (isSmoothField_slice hw t)))
    (integrable_frameVolume he (continuous_fieldInner (isSmoothField_slice hz t) hw'))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h1 := hasDerivAt_timeDeriv hz t y
  have h2 := hasDerivAt_timeDeriv hw t y
  have h3 := (h1.2.inner ℝ h2.2).add ((HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
    (hasDerivAt_pi.1 h1.1 k).mul (hasDerivAt_pi.1 h2.1 k)).const_mul (1 / 4))
  refine h3.deriv.trans ?_
  simp only [Finset.sum_add_distrib]
  ring

variable [T2Space Y] {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The derivative of the Dirac operator along a variation of the spinor. -/
theorem fieldDerivative_gradient_spinor {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    {η : Y → ℍ[ℝ]} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) :
    (fieldDerivative (gradient he u fun _ => 0) ![(0, η)] x).2 = diracOperator he u x.1 η := by
  funext y
  have h : ∀ s : ℝ, (gradient he u (fun _ => 0) (x + s • (0, η))).2 y =
      diracOperator he u x.1 x.2 y + s • diracOperator he u x.1 η y := fun s => by
    have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (s • η) :=
      (s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hη
    have h1 : (fun i => frameDeriv e i (x.2 + s • η) y) =
        (fun i => frameDeriv e i x.2 y) + fun i => frameDeriv e i (s • η) y := funext fun i =>
      frameDeriv_fun_add e i (hx.2.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
    rw [← diracOperator_smul _ _ hη]
    simp only [gradient, diracOperator, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_zero,
      add_zero, Pi.add_apply, Pi.zero_apply, Prod.snd_zero, h1, dirac_add, neg_add]
  refine HasDerivAt.deriv ?_
  have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const (diracOperator he u x.1 η y)).const_add
    (diracOperator he u x.1 x.2 y)
  rw [one_smul] at h2
  exact h2.congr_of_eventuallyEq (Eventually.of_forall h)

include hu hu0 in
/-- **The Dirac operator is symmetric.** -/
theorem integral_inner_diracOperator {a : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {ψ φ : Y → ℍ[ℝ]}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
    ∫ y, ⟪diracOperator he u a ψ y, φ y⟫ ∂frameVolume e =
      ∫ y, ⟪ψ y, diracOperator he u a φ y⟫ ∂frameVolume e := by
  have hx : IsSmoothField ((a, 0) : MonopoleFloer.Field Y) := ⟨ha, contMDiff_const⟩
  have h := (isGradientOf_chernSimonsDirac he u hu hu0).fieldInner_fieldDerivative he
    (isSmoothMap_gradient (contMDiff_direction he u hu hu0) fun n z _ =>
      isSmoothFamily_const ⟨contMDiff_const, contMDiff_const⟩) hx
    (h := (0, ψ)) (k := (0, φ)) ⟨contMDiff_const, hψ⟩ ⟨contMDiff_const, hφ⟩
  simpa [fieldInner, fieldDerivative_gradient_spinor he hx hψ,
    fieldDerivative_gradient_spinor he hx hφ, real_inner_comm] using h

include hu hu0 in
/-- **Unique continuation for the spinor of a flow line.** -/
theorem spinor_eq_zero_of_flow (hq : IsTame he u q) {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) (hflow : ∀ t, timeDeriv 1 z t = -gradient he u q (z t)) {t₀ : ℝ}
    (h0 : (z t₀).2 = 0) (t : ℝ) : (z t).2 = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hdir := contMDiff_direction he u hu hu0
  have hunit := fun y => direction_sq_add_sq_add_sq he u (hu0 y)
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
    (u' := fun t => (hL hw's t).toLp) (w := fun t => (hL hDs t).toLp) ordConnected_univ
    (fun t _ => ?_) (fun t _ => ?_) (fun t _ => ?_) (mem_univ t₀) ?_ (mem_univ t)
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
  · obtain ⟨C, hC⟩ := exists_integral_spinor_le hq hu0 hdir hz t
    obtain ⟨K, hK⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
      (isCompact_univ (X := Y))).exists_bound_of_continuousOn
        (f := fun p : ℝ × Y => imQCLM ((z p.1).1 p.2))
        (imQCLM.continuous.comp hz.1.continuous).continuousOn
    refine ⟨√(K ^ 2 / 2 + 2 * |C|), ?_⟩
    filter_upwards [hC, Icc_mem_nhds (sub_one_lt t) (lt_add_one t)] with r hr hrt
    have hR : IsSmoothFamily (w' + D) := ⟨hw's.1.add hDs.1, hw's.2.add hDs.2⟩
    have h1 : (hL hw's r).toLp + (hL hDs r).toLp = (hL hR r).toLp := rfl
    have h2 : ‖(hL hR r).toLp‖ ^ 2 = ∫ y, ‖(w' r).2 y + (D r).2 y‖ ^ 2 ∂frameVolume e := by
      rw [← real_inner_self_eq_norm_sq, hin hR hR fun _ => by simp [hw', hD]]
      simp [fieldInner, hw', hD]
    have h3 : ‖(hL hws r).toLp‖ ^ 2 = ∫ y, ‖(z r).2 y‖ ^ 2 ∂frameVolume e := by
      rw [hsq]
      simp [fieldInner, hw]
    have h4 : ∀ y, ‖(w' r).2 y + (D r).2 y‖ ^ 2 ≤
        K ^ 2 / 2 * ‖(z r).2 y‖ ^ 2 + 2 * ‖(q (z r)).2 y‖ ^ 2 := fun y => by
      set S := spinorSMul (direction he u y) Complex.I (clifford ((z r).1 y) ((z r).2 y))
      have h5 : (w' r).2 y + (D r).2 y = (1 / 2 : ℝ) • S - (q (z r)).2 y := by
        simp only [hw', hD, hflow, Prod.snd_neg, Pi.neg_apply, gradient, diracOperator,
          Pi.zero_apply]
        rw [dirac_eq_add he u y ((z r).1 y)]
        abel
      have h6 : ‖S‖ ≤ K * ‖(z r).2 y‖ := by
        rw [norm_spinorSMul (hunit y) (by simp), clifford, norm_mul]
        exact mul_le_mul_of_nonneg_right (hK (r, y) ⟨hrt, mem_univ y⟩) (norm_nonneg _)
      have h7 : ‖(1 / 2 : ℝ) • S - (q (z r)).2 y‖ ≤ ‖S‖ / 2 + ‖(q (z r)).2 y‖ := by
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_smul]
        norm_num
        ring
      rw [h5]
      have h8 := pow_le_pow_left₀ (norm_nonneg _) h7 2
      have h9 := pow_le_pow_left₀ (norm_nonneg _) h6 2
      nlinarith [sq_nonneg (‖S‖ / 2 - ‖(q (z r)).2 y‖)]
    rw [h1]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), h2, h3]
    have hzr := isSmoothField_slice hz r
    have i1 : Integrable (fun y => ‖(w' r).2 y + (D r).2 y‖ ^ 2) (frameVolume e) :=
      integrable_frameVolume he ((isSmoothField_slice hR r).2.continuous.norm.fun_pow 2)
    have i2 : Integrable (fun y => ‖(z r).2 y‖ ^ 2) (frameVolume e) :=
      integrable_frameVolume he (hzr.2.continuous.norm.fun_pow 2)
    have i3 : Integrable (fun y => ‖(q (z r)).2 y‖ ^ 2) (frameVolume e) :=
      integrable_frameVolume he ((isSmoothField_apply hq.smooth hzr).2.continuous.norm.fun_pow 2)
    have h5 := integral_mono i1 ((i2.const_mul _).add (i3.const_mul _)) h4
    simp only [Pi.add_apply] at h5
    rw [integral_add (i2.const_mul _) (i3.const_mul _), integral_const_mul,
      integral_const_mul] at h5
    have h6 : 0 ≤ ∫ y, ‖(z r).2 y‖ ^ 2 ∂frameVolume e := integral_nonneg fun y => sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) h6]
  · exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      ((hsq t₀).trans (by simp [fieldInner, hw, h0])))

end FurtherProofs.MonopoleKnot
