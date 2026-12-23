/-
The scalar equation for infinitesimal gauge transformations along a flow line of pairs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.GaugeDefect
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.ScalarGap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.ScalarSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderFrame

/-!
# The gauge fixing equation along a flow line

Let `S` be the infinitesimal action of the gauge group along a flow line between monopoles.  The
equation `-θ'' + S* S θ = ρ` has a solution of class `L²_1` for each function `ρ` which decays
exponentially: its potential is the square of the spinor, which is nowhere small in the mean.

## Main results

* `FurtherProofs.MonopoleKnot.orbitAdjoint_orbitDirection`: the operator `S* S`.
* `FurtherProofs.MonopoleKnot.IsFlowLine.exists_integral_sq_le`: its gap.
* `FurtherProofs.MonopoleKnot.IsFlowLine.exists_gaugeSolution`: the equation.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer Filter
open InstantonFloer (cylinderFrame)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} (hu0 : ∀ x, u x ≠ 0) {x : MonopoleFloer.Field Y}
include hu0

/-- **The square of the infinitesimal action** on functions is an operator of Laplace type with the
square of the spinor as its potential. -/
theorem orbitAdjoint_orbitDirection {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (y : Y) :
    orbitAdjoint e.isFrame u x (orbitDirection e.isFrame u x f) y =
      -∑ i, (frameDeriv e.toFun i (frameDeriv e.toFun i f) y +
        frameDivergence e.isFrame i y * frameDeriv e.toFun i f y) + ‖x.2 y‖ ^ 2 * f y := by
  have h1 : ∀ i, frameDeriv e.toFun i (fun z => -2 * frameDeriv e.toFun i f z) y =
      -2 * frameDeriv e.toFun i (frameDeriv e.toFun i f) y := fun i =>
    frameDeriv_clm_apply e.toFun i ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ((contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn e.isFrame i) hf).mdifferentiable (by simp) y)
  have h2 : ⟪spinorSMul (direction e.isFrame u y) Complex.I (x.2 y),
      f y • spinorSMul (direction e.isFrame u y) Complex.I (x.2 y)⟫ = ‖x.2 y‖ ^ 2 * f y := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, SeibergWitten.norm_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) Complex.norm_I, mul_comm]
  simp only [orbitAdjoint, orbitDirection, h1, h2, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  ring

omit hu0 in
/-- The infinitesimal action is linear in the function. -/
theorem orbitDirection_add_smul {f g : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (c : ℝ) : orbitDirection e.isFrame u x (f + c • g) =
      orbitDirection e.isFrame u x f + c • orbitDirection e.isFrame u x g := by
  have hcg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => c • g y :=
    (c • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hg
  refine Prod.ext (funext fun y => funext fun i => ?_) (funext fun y => ?_)
  · refine (congrArg (-2 * ·) ((frameDeriv_fun_add e.toFun i (hf.mdifferentiable (by simp) y)
      (hcg.mdifferentiable (by simp) y)).trans (congrArg (frameDeriv e.toFun i f y + ·)
        (frameDeriv_clm_apply e.toFun i (c • ContinuousLinearMap.id ℝ ℝ)
          (hg.mdifferentiable (by simp) y))))).trans ?_
    simp [orbitDirection]
    ring
  · exact (add_smul _ _ _).trans (congrArg (f y • _ + ·) (smul_assoc c (g y) _))

omit hu0 in
/-- A positive function with positive limits at both ends is bounded below. -/
theorem exists_pos_le_of_tendsto {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ t, 0 < f t) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hl : Tendsto f atBot (𝓝 a)) (hr : Tendsto f atTop (𝓝 b)) :
    ∃ c > 0, ∀ t, c ≤ f t := by
  obtain ⟨L, hL, hfL⟩ := exists_isCompact_of_tendsto (hf.inv₀ fun t => (h0 t).ne')
    (hl.inv₀ ha.ne') (hr.inv₀ hb.ne')
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn continuousOn_id
  have h1 : ∀ t, (f t)⁻¹ ≤ M := fun t => (le_abs_self _).trans (hM _ (hfL t))
  exact ⟨M⁻¹, inv_pos.2 ((inv_pos.2 (h0 0)).trans_le (h1 0)), fun t =>
    inv_le_of_inv_le₀ (h0 t) (h1 t)⟩

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {y : MonopoleFloer.Field Y}
  {z : ℝ → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hq : IsTame e.isFrame u q)
  (hx : IsMonopole e.isFrame u q x) (hy : IsMonopole e.isFrame u q y)
  (hz : IsFlowLine e.isFrame u q x y z)
include hu hq hx hy hz

/-- **The gap of the infinitesimal action** along a flow line. -/
theorem IsFlowLine.exists_integral_sq_le : ∃ K : ℝ, ∀ t, ∀ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
    ∫ y, f y ^ 2 ∂frameVolume e.toFun ≤ K * ∫ y, ∑ i, frameDeriv e.toFun i f y ^ 2 +
      ‖(z t).2 y‖ ^ 2 * f y ^ 2 ∂frameVolume e.toFun := by
  have h0 := hz.spinor_ne_zero hu hu0 hq hx.spinor_ne_zero
  obtain ⟨Z, hZ⟩ := exists_norm_le_of_eventually hz.smooth.2.continuous hx.smooth.2.continuous
    hy.smooth.2.continuous (hz.tendsto_atBot.2 [] 1 one_pos) (hz.tendsto_atTop.2 [] 1 one_pos)
  have hzt := isSmoothField_slice hz.smooth
  have hlim : ∀ {l : Filter ℝ} [l.IsCountablyGenerated] {x : MonopoleFloer.Field Y},
      IsSmoothField x → TendsToField e.toFun l z x →
        Tendsto (fun t => ∫ y, ‖(z t).2 y‖ ^ 2 ∂frameVolume e.toFun) l
          (𝓝 (∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e.toFun)) := fun {l _ x} hx hl => by
    have h1 := tendsto_integral_inner e.isFrame (fun t => (hzt t).2.continuous)
      (fun t => (hzt t).2.continuous) hx.2.continuous hx.2.continuous hl.2 hl.2
    simpa only [real_inner_self_eq_norm_sq] using h1
  have hcont : Continuous fun t => ∫ y, ‖(z t).2 y‖ ^ 2 ∂frameVolume e.toFun := by
    have h1 := (contDiff_fieldInner e.isFrame (z := fun t => ((0, (z t).2) : MonopoleFloer.Field Y))
      (w := fun t => (0, (z t).2)) ⟨contMDiff_const, hz.smooth.2⟩
        ⟨contMDiff_const, hz.smooth.2⟩).continuous
    simpa [fieldInner] using h1
  obtain ⟨c, hc, hc'⟩ := exists_pos_le_of_tendsto hcont
    (fun t => integral_norm_sq_pos e.isFrame (hzt t).2.continuous (h0 t))
    (integral_norm_sq_pos e.isFrame hx.smooth.2.continuous hx.spinor_ne_zero)
    (integral_norm_sq_pos e.isFrame hy.smooth.2.continuous hy.spinor_ne_zero)
    (hlim hx.smooth hz.tendsto_atBot) (hlim hy.smooth hz.tendsto_atTop)
  exact (exists_integral_sq_le_energy e.isFrame c (Z ^ 2) hc).imp fun K hK t =>
    hK _ ((hzt t).2.continuous.norm.pow 2)
      (fun y => ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (hZ t y) 2⟩) (hc' t)

/-- **The gauge fixing equation** `-θ'' + S* S θ = ρ` along a flow line. -/
theorem IsFlowLine.exists_gaugeSolution {ρ : ℝ → Y → ℝ}
    (hρ : FarTopology.InstantonClosed.IsSmoothFamily ρ) {δ C : ℝ} (hδ : 0 < δ)
    (hb : ∀ t y, |ρ t y| ≤ C * Real.exp (-δ * |t|)) :
    ∃ θ : ℝ → Y → ℝ, FarTopology.InstantonClosed.IsSmoothFamily θ ∧
      MemLp (fun p : ℝ × Y => θ p.1 p.2) 2 (.prod volume (frameVolume e.toFun)) ∧
      MemLp (fun p : ℝ × Y => deriv (fun s => θ s p.2) p.1) 2
        (.prod volume (frameVolume e.toFun)) ∧
      (∀ i, MemLp (fun p : ℝ × Y => frameDeriv e.toFun i (θ p.1) p.2) 2
        (.prod volume (frameVolume e.toFun))) ∧
      ∀ t y, deriv (fun s => deriv (fun r => θ r y) s) t =
        orbitAdjoint e.isFrame u (z t) (orbitDirection e.isFrame u (z t) (θ t)) y - ρ t y := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hV : frameVolume (cylinderFrame e.toFun) = Measure.prod volume (frameVolume e.toFun) :=
    (InstantonKnot.MetricFrame.ofFrame e.isFrame).volume_cylinder
  obtain ⟨Z, hZ⟩ := exists_norm_le_of_eventually hz.smooth.2.continuous hx.smooth.2.continuous
    hy.smooth.2.continuous (hz.tendsto_atBot.2 [] 1 one_pos) (hz.tendsto_atTop.2 [] 1 one_pos)
  obtain ⟨K, hK⟩ := hz.exists_integral_sq_le hu0 hu hq hx hy
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y => ‖(z p.1).2 p.2‖ ^ 2 :=
    (contDiff_norm_sq ℝ (E := ℍ[ℝ]) (n := ∞)).contMDiff.comp hz.smooth.2
  have hρ2 : MemLp (fun p : ℝ × Y => ρ p.1 p.2) 2 (frameVolume (cylinderFrame e.toFun)) := by
    have h1 : MemLp (fun t : ℝ => Real.exp (-δ * |t|)) 2 :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2
        ((FarTopology.InstantonClosed.Cylinder.integrable_exp_neg_abs_time
          (mul_pos two_pos hδ)).congr (ae_of_all _ fun t => by
            simp only [← Real.exp_nat_mul]
            ring_nf))
    rw [hV]
    exact (h1.comp_fst _).of_le_mul hρ.continuous.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hb p.1 p.2)
  obtain ⟨θ, hθ, hθ2, hθd, hθe⟩ := exists_scalarSolution e.isFrame hm (fun p => sq_nonneg _)
    (fun p => pow_le_pow_left₀ (norm_nonneg _) (hZ p.1 p.2) 2)
    hK hρ hρ2
  have hfd := fun i => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn
    (InstantonFloer.isLocalFrameOn_cylinderFrame e.isFrame) i) hθ
  have hzero : ∀ {f : ℝ × Y → ℝ}, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ f →
      frameDeriv (cylinderFrame e.toFun) 0 f = fun p => deriv (fun s => f (s, p.2)) p.1 :=
    fun hf => funext fun p => PropertyP.frameDeriv_cylinderFrame_zero
      (hf.mdifferentiable (by simp) p)
  have hsucc : ∀ {f : ℝ × Y → ℝ}, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ f → ∀ i : Fin 3,
      frameDeriv (cylinderFrame e.toFun) i.succ f = fun p =>
        frameDeriv e.toFun i (fun y => f (p.1, y)) p.2 := fun hf i => funext fun p =>
    PropertyP.frameDeriv_cylinderFrame_succ (hf.mdifferentiable (by simp) p) i
  rw [hV] at hθ2 hθd
  refine ⟨fun t y => θ (t, y), hθ, hθ2, hzero hθ ▸ hθd 0, fun i => hsucc hθ i ▸ hθd i.succ,
    fun t p => ?_⟩
  have h1 := hθe (t, p)
  simp only [Fin.sum_univ_succ (n := 3), PropertyP.frameDivergence_cylinderFrame e.isFrame,
    hzero (hfd 0), hsucc (hfd _)] at h1
  simp only [hzero hθ, hsucc hθ, Fin.cases_zero, Fin.cases_succ, zero_mul, add_zero] at h1
  refine Eq.trans ?_ (congrArg (· - ρ t p) (orbitAdjoint_orbitDirection hu0
    (hθ.comp (contMDiff_const.prodMk contMDiff_id)) p).symm)
  simp only [Function.comp_def, id]
  linarith

end FurtherProofs.MonopoleKnot
