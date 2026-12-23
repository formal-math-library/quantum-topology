/-
Gauge fixing of variations along a flow line of pairs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.GaugeEquation

/-!
# Gauge fixing along a flow line

Let a path `w` of variations along a flow line between non-degenerate monopoles tend to zero at both
ends and solve the linearised equation up to a path of gauge directions with compact support in
time.  After a path of gauge directions has been subtracted, it is part of a solution of the
extended linear equation which decays exponentially.

## Main results

* `FurtherProofs.MonopoleKnot.solvesPath_of_triple`: solutions of the extended equation.
* `FurtherProofs.MonopoleKnot.IsFlowLine.exists_gaugeFixing`: the theorem.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

/-- **Solutions of the extended equation** are given by functions and variations. -/
theorem solvesPath_of_triple (h : IsJetScale hT) (hq : IsSmoothMap q)
    {x : ℝ → MonopoleFloer.Field Y} (hx : ∀ t, IsSmoothField (x t))
    {f v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t))
    (h1 : ∀ t y, HasDerivAt (fun s => (extendedSection.symm (v s)).1 y)
      ((extendedSection.symm (f t)).1 y -
        orbitAdjoint e.isFrame u (x t) (extendedSection.symm (v t)).2 y) t)
    (h2 : ∀ t, timeDeriv 1 (fun s => (extendedSection.symm (v s)).2) t =
      (extendedSection.symm (f t)).2 -
        (fieldDerivative (gradient e.isFrame u q) ![(extendedSection.symm (v t)).2] (x t) +
          orbitDirection e.isFrame u (x t) (extendedSection.symm (v t)).1)) :
    InstantonKnot.SolvesPath (freeOperator (he := e.isFrame) hn)
      (fun t => pairTerm hn hq (pairSection e.isFrame (hx t))) f v := fun t => by
  obtain ⟨-, h3⟩ := isSmoothFamily_triple hv
  rw [add_sub_assoc, ← LinearMap.sub_apply, freeOperator_sub_pairTerm]
  have h4 := h.hasDerivAt_embed hv (v := f t + (-sliceOperator hn hq (hx t)) (v t)) (t := t)
    (fun y => ?_) 0
  · simpa only [SolvableOperator.embed_zero] using h4
  have h5 := (extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair).hasFDerivAt.comp_hasDerivAt t
    ((h1 t y).prodMk ((hasDerivAt_timeDeriv h3 t y).1.prodMk (hasDerivAt_timeDeriv h3 t y).2))
  have h6 : ⇑(f t + (-sliceOperator hn hq (hx t)) (v t)) =
      extendedSection (extendedSection.symm (f t) -
        pairHessian e.isFrame u q (x t) (extendedSection.symm (v t))) := by
    rw [map_sub, LinearEquiv.apply_symm_apply, sub_eq_add_neg]
    rfl
  rw [h2] at h5
  rw [h6, funext fun s => (congrFun (extendedSection.apply_symm_apply (v s)) y).symm]
  exact h5

/-- Paths of fields that are at most a constant plus a function of class `L²` have bounded mean
squares. -/
theorem exists_integral_norm_sq_le {P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] {v : ℝ → FrameFields e.isFrame P} (hv : Continuous fun t => ‖v t‖)
    {A : ℝ} {m : ℝ × Y → ℝ} (hm : MemLp m 2 (.prod volume (frameVolume e.toFun)))
    (h : ∀ t y, ‖v t y‖ ≤ A + m (t, y)) : ∃ C : ℝ, ∀ t, ∫ s in t..t + 1, ‖v s‖ ^ 2 ≤ C := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  have h1 := hm.integrable_sq
  have h2 := h1.integral_prod_left
  refine ⟨(frameVolume e.toFun).real univ * (2 * A ^ 2) +
    2 * ∫ s, ∫ y, m (s, y) ^ 2 ∂frameVolume e.toFun, fun t => ?_⟩
  have h3 : ∫ s in t..t + 1, ‖v s‖ ^ 2 ≤ ∫ s in t..t + 1,
      ((frameVolume e.toFun).real univ * (2 * A ^ 2) +
        2 * ∫ y, m (s, y) ^ 2 ∂frameVolume e.toFun) := by
    refine intervalIntegral.integral_mono_ae (by linarith) ((hv.pow 2).intervalIntegrable _ _)
      (intervalIntegrable_const.add (h2.const_mul 2).intervalIntegrable) ?_
    filter_upwards [h1.prod_right_ae] with s hs
    rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def, ← integral_const_mul, ← smul_eq_mul,
      ← integral_const, ← integral_add (integrable_const _) (hs.const_mul 2)]
    refine integral_mono (FrameFields.integrable_inner _ _) ((integrable_const _).add
      (hs.const_mul 2)) fun y => ?_
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (h s y) 2
    rw [real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg (A - m (s, y))]
  refine h3.trans ?_
  rw [intervalIntegral.integral_add intervalIntegrable_const (h2.const_mul 2).intervalIntegrable,
    intervalIntegral.integral_const, add_sub_cancel_left, one_smul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
  have h4 := setIntegral_le_integral (s := Ioc t (t + 1)) h2
    (ae_of_all _ fun s => integral_nonneg fun y => sq_nonneg _)
  linarith

variable [T2Space Y] [ConnectedSpace Y] {x y : MonopoleFloer.Field Y}
  {z : ℝ → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) (hq : IsTame e.isFrame u q)
  (hx : IsMonopole e.isFrame u q x ∧ IsNondegenerate e.isFrame u q (blowUp e.toFun x))
  (hy : IsMonopole e.isFrame u q y ∧ IsNondegenerate e.isFrame u q (blowUp e.toFun y))
  (hz : IsFlowLine e.isFrame u q x y z)
include hu hu0 hx hy

/-- **Gauge fixing along a flow line.** -/
theorem IsFlowLine.exists_gaugeFixing {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w)
    (hl : TendsToField e.toFun atBot w 0) (hr : TendsToField e.toFun atTop w 0) {g : ℝ → Y → ℝ}
    (hg : FarTopology.InstantonClosed.IsSmoothFamily g) {R : ℝ} (hR : ∀ t, R ≤ |t| → g t = 0)
    (hwg : ∀ t, pairFlow e.isFrame u q z w t = -orbitDirection e.isFrame u (z t) (g t)) :
    ∃ θ : ℝ → Y → ℝ, FarTopology.InstantonClosed.IsSmoothFamily θ ∧
      ∃ r > 0, ∃ v ∈ InstantonKnot.weightedPaths hT (-r) r,
        InstantonKnot.SolvesPath (freeOperator hn) (fun t => pairTerm hn hq.isSmoothMap
          (pairSection e.isFrame (isSmoothField_slice hz.smooth t))) 0 v ∧
        ∀ t, extendedSection.symm (v t) = (fun y => g t y + deriv (fun s => θ s y) t,
          w t - orbitDirection e.isFrame u (z t) (θ t)) := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hzt := isSmoothField_slice hz.smooth
  have hg' := FarTopology.InstantonClosed.contMDiff_timeDeriv hg
  obtain ⟨δ, hδ, C, hC⟩ := hz.exists_abs_orbitAdjoint_le hu hu0 hq hx hy hw hl hr hg hR hwg
  obtain ⟨D, -, hD⟩ := exists_norm_le_exp_of_eq_zero (f := fun t y => deriv (fun s => g s y) t)
    (R := R + 1) hg'.continuous hδ.le fun t ht y => by
      have h1 : ∀ᶠ s in 𝓝 t, g s y = 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
          (show R < |t| by linarith)] with s hs
        exact congrFun (hR s (le_of_lt hs)) y
      exact (EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) h1).trans (deriv_const t 0)
  obtain ⟨θ, hθ, hθ2, hθt, hθd, hθe⟩ := hz.exists_gaugeSolution hu0 hu hq hx.1 hy.1
    (ρ := fun t y => orbitAdjoint e.isFrame u (z t) (w t) y + deriv (fun s => g s y) t)
    ((isSmoothFamily_orbitAdjoint hn hz.smooth hw).add hg') hδ (C := C + D) fun t y => by
      rw [add_mul]
      exact (abs_add_le _ _).trans (add_le_add (hC t y) (hD t y))
  have hθ' := FarTopology.InstantonClosed.contMDiff_timeDeriv hθ
  have hS := isSmoothFamily_orbitDirection (e := e) hn hz.smooth hθ
  set p : ℝ → Extended Y := fun t => (fun y => g t y + deriv (fun s => θ s y) t,
    w t - orbitDirection e.isFrame u (z t) (θ t)) with hp
  have hp1 : FarTopology.InstantonClosed.IsSmoothFamily fun t => (p t).1 := hg.add hθ'
  have hp2 : IsSmoothFamily fun t => (p t).2 := ⟨hw.1.sub hS.1, hw.2.sub hS.2⟩
  have hps := isSmoothFamily_extendedSection_iff.2 ⟨hp1, hp2⟩
  set v : ℝ → FrameFields e.isFrame SpinorPair := fun t => .mk e.isFrame (extendedSection (p t))
    (FarTopology.InstantonClosed.contMDiff_slice hps t)
  have hvp : ∀ t, extendedSection.symm (v t) = p t := fun t => extendedSection.symm_apply_apply _
  have hs : InstantonKnot.SolvesPath (freeOperator hn) (fun t => pairTerm hn hq.isSmoothMap
      (pairSection e.isFrame (isSmoothField_slice hz.smooth t))) 0 v := by
    have h0 : extendedSection.symm ⇑(0 : FrameFields e.isFrame SpinorPair) = 0 := map_zero _
    have hadd : ∀ t, (p t).2 + orbitDirection e.isFrame u (z t) (θ t) = w t := fun t =>
      sub_add_cancel _ _
    refine solvesPath_of_triple h hq.isSmoothMap hzt hps (fun t y => ?_) (fun t => ?_)
    · have h1 := orbitAdjoint_add hn (hzt t) (isSmoothField_slice hp2 t)
        (isSmoothField_slice hS t) y
      rw [hadd] at h1
      simp only [hvp, Pi.zero_apply, h0]
      refine ((FarTopology.InstantonClosed.hasDerivAt_timePartial hg t y).add
        (FarTopology.InstantonClosed.hasDerivAt_timePartial hθ' t y)).congr_deriv ?_
      refine (congrArg (deriv (fun s => g s y) t + ·) (hθe t y)).trans ?_
      rw [h1, Prod.fst_zero, Pi.zero_apply]
      ring
    · have h1 := pairFlow_add hn hq.isSmoothMap hzt hp2 hS t
      simp only [hadd, hwg, pairFlow_orbitDirection hu hu0 hq hz.smooth hz.flow hθ] at h1
      have h2 : orbitDirection e.isFrame u (z t) (p t).1 = orbitDirection e.isFrame u (z t) (g t) +
          orbitDirection e.isFrame u (z t) fun y => deriv (fun s => θ s y) t := by
        have h2 := orbitDirection_add_smul (e := e) (u := u) (x := z t)
          (FarTopology.InstantonClosed.contMDiff_slice hg t)
          (FarTopology.InstantonClosed.contMDiff_slice hθ' t) 1
        rw [one_smul, one_smul] at h2
        exact h2
      rw [pairFlow, neg_eq_iff_add_eq_zero] at h1
      simp only [hvp, Pi.zero_apply, h0]
      rw [Prod.snd_zero, zero_sub, eq_neg_iff_add_eq_zero, ← h1, h2]
      abel
  -- the mean squares are bounded
  obtain ⟨Z, hZ⟩ := exists_norm_le_of_eventually hz.smooth.2.continuous hx.1.smooth.2.continuous
    hy.1.smooth.2.continuous (hz.tendsto_atBot.2 [] 1 one_pos) (hz.tendsto_atTop.2 [] 1 one_pos)
  obtain ⟨W, hW⟩ := exists_norm_le_of_eventually hw.1.continuous (g := fun _ => 0)
    (g' := fun _ => 0) continuous_const continuous_const (hl.1 [] 1 one_pos) (hr.1 [] 1 one_pos)
  obtain ⟨W', hW'⟩ := exists_norm_le_of_eventually hw.2.continuous (g := fun _ => 0)
    (g' := fun _ => 0) continuous_const continuous_const (hl.2 [] 1 one_pos) (hr.2 [] 1 one_pos)
  obtain ⟨G, -, hG⟩ := exists_norm_le_exp_of_eq_zero (R := R) hg.continuous le_rfl fun t ht y =>
    congrFun (hR t ht) y
  set E := ‖(extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair)‖
  obtain ⟨c, hc⟩ := exists_integral_norm_sq_le (v := v) (A := E * (G + W + W'))
    (m := fun p => E * (‖deriv (fun s => θ s p.2) p.1‖ +
      (2 * ∑ i, ‖frameDeriv e.toFun i (θ p.1) p.2‖ + Z * ‖θ p.1 p.2‖)))
    (by
      have h1 := (h.continuous_embed (p := v) hps 0).norm
      simpa only [SolvableOperator.embed_zero, Completion.norm_coe] using h1)
    ((hθt.norm.add (((memLp_finsetSum _ fun i _ => (hθd i).norm).const_mul 2).add
      (hθ2.norm.const_mul Z))).const_mul E) fun t y => by
        have hG1 := hG t y
        rw [neg_zero, zero_mul, Real.exp_zero, mul_one] at hG1
        have hG0 := (norm_nonneg _).trans hG1
        have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW t y)
        have hW0' : 0 ≤ W' := (norm_nonneg _).trans (hW' t y)
        have hZ0 : 0 ≤ Z := (norm_nonneg _).trans (hZ t y)
        have hθ0 : 0 ≤ ∑ i, ‖frameDeriv e.toFun i (θ t) y‖ :=
          Finset.sum_nonneg fun i _ => norm_nonneg _
        have hm0 : 0 ≤ Z * ‖θ t y‖ := mul_nonneg hZ0 (norm_nonneg _)
        rw [← mul_add]
        refine ((extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair).le_opNorm
          ((p t).1 y, (p t).2.1 y, (p t).2.2 y)).trans (mul_le_mul_of_nonneg_left
            (norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩) (norm_nonneg _))
        · have h1 : ‖(p t).1 y‖ ≤ _ := norm_add_le (g t y) (deriv (fun s => θ s y) t)
          dsimp only
          linarith
        · have h1 : ‖(p t).2.1 y‖ ≤ _ :=
            norm_sub_le ((w t).1 y) ((orbitDirection e.isFrame u (z t) (θ t)).1 y)
          have h2 : ‖(orbitDirection e.isFrame u (z t) (θ t)).1 y‖ ≤
              2 * ∑ i, ‖frameDeriv e.toFun i (θ t) y‖ :=
            (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
              rw [orbitDirection, norm_mul, norm_neg, Real.norm_two]
              exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
                (f := fun i => ‖frameDeriv e.toFun i (θ t) y‖) (fun i _ => norm_nonneg _)
                (Finset.mem_univ i)) two_pos.le
          have h3 : ‖(w t).1 y‖ ≤ W := hW t y
          have h4 := norm_nonneg (deriv (fun s => θ s y) t)
          dsimp only
          linarith
        · have h1 : ‖(p t).2.2 y‖ ≤ _ :=
            norm_sub_le ((w t).2 y) ((orbitDirection e.isFrame u (z t) (θ t)).2 y)
          have h2 : ‖(orbitDirection e.isFrame u (z t) (θ t)).2 y‖ ≤ Z * ‖θ t y‖ := by
            rw [orbitDirection, norm_smul, mul_comm, SeibergWitten.norm_spinorSMul
              (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) Complex.norm_I]
            exact mul_le_mul_of_nonneg_right (hZ t y) (norm_nonneg _)
          have h3 : ‖(w t).2 y‖ ≤ W' := hW' t y
          have h4 := norm_nonneg (deriv (fun s => θ s y) t)
          dsimp only
          linarith
  obtain ⟨r, hr, hv⟩ := (hz.isConvergingPath hu hu0 hT hq hx.1.1 hy.1.1).1.exists_mem_weightedPaths
    (isSmoothTerm_pairTerm hu hu0 hn hq hT) (hasSmoothCore_freeOperator hu hu0 hn hT)
    (hx.1.injective_sub_pairTerm hu hu0 hq hx.2) (hy.1.injective_sub_pairTerm hu hu0 hq hy.2)
    (h.contDiff_embed hps) hs hc
  exact ⟨θ, hθ, r, hr, v, hv, hs, hvp⟩

end FurtherProofs.MonopoleKnot
