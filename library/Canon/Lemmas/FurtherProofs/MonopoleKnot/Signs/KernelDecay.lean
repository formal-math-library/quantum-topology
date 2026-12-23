/-
The kernels of the operators which orient trajectories of monopoles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.DecayingSolutions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.DecayingVariation
import Canon.Lemmas.VonNeumann.Modular.Kernel

/-!
# Solutions along trajectories

The operator which orients a trajectory of the blow-up acts on the paths which decay exponentially
late and grow less than every exponential early.  Between non-degenerate critical points off the
boundary its solutions decay exponentially at both ends.  They lie over solutions of the linearised
flow equation below, up to gauge directions.

## Main results

* `FurtherProofs.MonopoleKnot.pairFlow_pushTangent_toTangent`: the equation below.
* `FurtherProofs.MonopoleKnot.exists_isBigO_of_pathOperator`: the solutions decay.
* `FurtherProofs.MonopoleKnot.IsFlowLine.exists_decaysBetween_of_pathOperator`: their values at
  time zero extend to variations of the flow line which decay modulo gauge.
-/

open Asymptotics Filter Manifold MeasureTheory Module Set UniformSpace MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot
open SeibergWitten (direction contMDiff_direction spinorSMul)
open SpectralFlow (RegularOperator SolvableOperator)
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

section Below

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : IsSmoothMap q)
  {γ : ℝ → BlownUp Y} (hγ : IsSmoothTangentPath (coordinates γ))
  (hc : ∀ t, IsConfiguration e (γ t)) (hr : ∀ t, (γ t).radius ≠ 0)
  (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t))
  {w : ExtendedPath Y}
  (hw : IsSmoothFamily fun t => (w t).2) (h0 : pathOperator he u q γ (fun _ => 0) w = 0)

include he hγ hc hr hw in
/-- The tangent vectors held by a smooth path of pairs form a smooth path. -/
theorem isTangentAlong_toTangent :
    IsTangentAlong e γ fun t => toTangent e (γ t) (w t).2 := by
  have h1 := (isTangentAlong_liftTangent he hγ hc hr hw).1.2
  refine ⟨⟨⟨hw.1, hw.2.sub ((h1.contMDiff.comp contMDiff_fst).smul hγ.1.2)⟩, h1⟩, fun t =>
    isTangent_toTangent he (hc t) (isSmoothField_slice hw t)⟩

include hn hq hγ hc hr hf hw h0 in
/-- **Solutions along a trajectory lie over solutions below**, up to gauge directions. -/
theorem pairFlow_pushTangent_toTangent (t : ℝ) :
    pairFlow he u q (fun t => (γ t).blowDown)
      (fun t => pushTangent (γ t) (toTangent e (γ t) (w t).2)) t +
        orbitDirection he u (γ t).blowDown (w t).1 = 0 := by
  have hv := isTangentAlong_toTangent (he := he) hγ hc hr hw
  set v : ℝ → Tangent Y := fun t => toTangent e (γ t) (w t).2
  rw [← pushTangent_linearisedFlow he hγ hc hr hn hq hf hv t, ← pushTangent_gaugeDirection (e := e),
    ← pushTangent_add]
  set V := linearisedFlow he u q γ v t + gaugeDirection (e := e) he u (γ t) (w t).1 with hV
  have h1 : extendedTimeDeriv w t + extendedHessian he u q (γ t) (w t) = 0 := by
    simpa [pathOperator, deformedHessian] using congrFun h0 t
  have h2 : V.1 = 0 := by
    refine Eq.trans ?_ (congrArg (fun x : Extended Y => x.2.1) h1)
    exact add_assoc _ _ _
  have h3 (y : Y) : V.2.2 y + V.2.1 • (γ t).spinor y = 0 := by
    have h4 := (contDiff_of_isSmoothFamily hγ.1 y).2.differentiable (by simp) t
    have h5 := (contDiff_of_isSmoothFamily hv.1.1 y).2.differentiable (by simp) t
    have h6 := h5.hasDerivAt.add ((hv.1.2.differentiable (by simp) t).hasDerivAt.smul h4.hasDerivAt)
    have h7 : deriv (fun s => (γ s).spinor y) t = -(blownGradient he u q (γ t)).2.2 y :=
      congrFun (congrArg (fun x : Tangent Y => x.2.2) (hf t)) y
    have h8 : deriv (fun s => (w s).2.2 y) t = deriv (fun s => (v s).2.2 y) t +
        ((v t).2.1 • -(blownGradient he u q (γ t)).2.2 y +
          deriv (fun s => (v s).2.1) t • (γ t).spinor y) := by
      rw [← h7]
      exact (h6.congr_of_eventuallyEq (.of_forall fun s => (sub_add_cancel _ _).symm)).deriv
    have h9 : deriv (fun s => (w s).2.2 y) t +
        ((hessian he u q (γ t) (v t) + gaugeDirection (e := e) he u (γ t) (w t).1).2.2 y +
          (hessian he u q (γ t) (v t) + gaugeDirection (e := e) he u (γ t) (w t).1).2.1 •
            (γ t).spinor y + (v t).2.1 • (blownGradient he u q (γ t)).2.2 y) = 0 :=
      congrFun (congrArg (fun x : Extended Y => x.2.2) h1) y
    rw [h8] at h9
    rw [← h9]
    simp only [hV, linearisedFlow, tangentTimeDeriv, Prod.snd_add, Prod.fst_add, Pi.add_apply]
    module
  have h4 : V.2.1 = 0 := by
    have h5 := (isTangent_linearisedFlow he hγ hc hr hn hq hf hv t).2
    have h6 (y : Y) : ⟪(γ t).spinor y, (linearisedFlow he u q γ v t).2.2 y⟫ =
        -V.2.1 * ‖(γ t).spinor y‖ ^ 2 := by
      have h7 : ⟪(γ t).spinor y, (gaugeDirection (e := e) he u (γ t) (w t).1).2.2 y⟫ = 0 := by
        simp [gaugeDirection, real_inner_smul_right, inner_spinorSMul_I]
      have h8 : (linearisedFlow he u q γ v t).2.2 y = V.2.2 y -
          (gaugeDirection (e := e) he u (γ t) (w t).1).2.2 y := (add_sub_cancel_right _ _).symm
      rw [h8, inner_sub_right, h7, sub_zero, eq_neg_of_add_eq_zero_left (h3 y), inner_neg_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, neg_mul]
    simp only [h6] at h5
    rwa [integral_const_mul, (hc t).2.2, mul_one, neg_eq_zero] at h5
  have h5 : V.2.2 = 0 := funext fun y => by simpa [h4] using h3 y
  simp only [pushTangent, h2, h4, h5, zero_smul, smul_zero, add_zero]
  rfl

include hn hq hc hr hw h0 in
/-- **The gauge fixing of the solutions below** is a function of the time, up to a weight. -/
theorem deriv_add_orbitAdjoint_pushTangent
    (hw1 : FarTopology.InstantonClosed.IsSmoothFamily fun t => (w t).1) (t : ℝ) (y : Y) :
    deriv (fun s => (w s).1 y) t + orbitAdjoint he u (γ t).blowDown
      (pushTangent (γ t) (toTangent e (γ t) (w t).2)) y = -(‖(γ t).spinor y‖ ^ 2 *
        ∫ z, ⟪spinorSMul (direction he u z) Complex.I ((γ t).spinor z), (w t).2.2 z⟫
          ∂frameVolume e) := by
  have h1 : extendedTimeDeriv w t + extendedHessian he u q (γ t) (w t) = 0 := by
    simpa [pathOperator, deformedHessian] using congrFun h0 t
  have h2 : deriv (fun s => (w s).1 y) t + (extendedHessian he u q (γ t) (w t)).1 y = 0 :=
    congrFun (congrArg Prod.fst h1) y
  have h3 : (extendedHessian he u q (γ t) (w t)).1 y + 0 = orbitAdjoint he u (γ t).blowDown
      (pushTangent (γ t) (toTangent e (γ t) (w t).2)) y + _ :=
    congrFun (congrArg Prod.fst (spread_extendedHessian_add hn hq (hc t) (hr t) (w := w t)
      ⟨FarTopology.InstantonClosed.contMDiff_slice hw1 t, isSmoothField_slice hw t⟩)) y
  linarith

end Below

section Decay

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq in
/-- **Solutions along a trajectory decay** exponentially at both ends. -/
theorem exists_isBigO_of_pathOperator {c c' : BlownUp Y} (hc : IsNondegenerate he u q c)
    (hc' : IsNondegenerate he u q c') (hr : c.radius ≠ 0) (hr' : c'.radius ≠ 0)
    {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
    (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c') {w : ExtendedPath Y}
    (hw : w ∈ weightedPaths Y) (h0 : pathOperator he u q γ (fun _ => 0) w = 0) :
    ∃ r > 0, (fun p : ℝ × Y => ((w p.1).1 p.2, (w p.1).2.1 p.2, (w p.1).2.2 p.2)) =O[⊤]
      fun p => Real.exp (-r * |p.1|) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  obtain ⟨B₀, K, B, K₀', hB, hK, hK₀', hgap⟩ :=
    exists_isGappedTerm_trajectory hu hu0 hq hc hc' hr hr' hT hγ h₀ h₁
  obtain ⟨r, hr, p, hp, hpw⟩ := exists_mem_weightedPaths_of_forall_mem_slowPaths hu hu0 hB hK hK₀'
    hgap (fun δ hδ => ⟨hw.1, hw.2.1, hw.2.2.1.imp fun _ h => ⟨hδ.trans h.1, h.2⟩, hw.2.2.2⟩) h0
  obtain ⟨C, hC⟩ := exists_norm_apply_le hu hu0 hr hp
  let L : SpinorPair →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ] := extendedValue.symm
  refine ⟨_, hr, isBigO_top.2 ⟨‖L‖ * C, fun x => ?_⟩⟩
  rw [Real.norm_eq_abs, Real.abs_exp, mul_assoc, ← hpw]
  exact L.le_opNorm_of_le (hC x.1 x.2)

omit [T2Space Y] [ConnectedSpace Y] in
/-- Continuous functions on the cylinder which decay exponentially are square integrable. -/
private theorem memLp_of_isBigO (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {V : Type*} [NormedAddCommGroup V] {f : ℝ × Y → V} (hf : Continuous f) {r : ℝ} (hr : 0 < r)
    (h : f =O[⊤] fun p => Real.exp (-r * |p.1|)) :
    MemLp f 2 (frameVolume (InstantonFloer.cylinderFrame e)) := by
  have : IsFiniteMeasure (frameVolume e) := SeibergWitten.isFiniteMeasure_frameVolume he
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hV : frameVolume (InstantonFloer.cylinderFrame e) = volume.prod (frameVolume e) :=
    (MetricFrame.ofFrame he).volume_cylinder
  rw [hV]
  have h1 : Integrable (fun p : ℝ × Y => Real.exp (-r * |p.1|) ^ 2) (volume.prod (frameVolume e)) :=
    ((TomitaTakesaki.integrable_exp_neg_abs (mul_pos two_pos hr)).comp_fst _).congr
      (.of_forall fun p => (congrArg Real.exp (by push_cast; ring)).trans (Real.exp_nat_mul _ 2))
  exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
    (((h.norm_left.pow 2).mono le_top).integrable (hf.norm.pow 2).aestronglyMeasurable h1)

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- Integrals over the slices of products with bounded functions. -/
private theorem isBigO_integral_inner {μ : Measure Y} [IsFiniteMeasure μ] {g h : ℝ × Y → ℍ[ℝ]}
    {E : ℝ → ℝ} (hg : g =O[⊤] fun _ => (1 : ℝ)) (hh : h =O[⊤] fun p => E p.1) :
    (fun p : ℝ × Y => ∫ y, ⟪g (p.1, y), h (p.1, y)⟫ ∂μ) =O[⊤] fun p => E p.1 := by
  obtain ⟨C, hC⟩ := isBigO_top.1 (hg.norm_left.mul hh.norm_left)
  refine isBigO_top.2 ⟨C * μ.real univ, fun p => (norm_integral_le_of_norm_le_const
    (.of_forall fun y => (norm_inner_le_norm _ _).trans ?_)).trans_eq (mul_right_comm _ _ _).symm⟩
  simpa using hC (p.1, y)

include hu hu0 hq in
/-- **The solutions along a flow line** agree at time zero with solutions of the linearised equation
below which decay modulo gauge. -/
theorem IsFlowLine.exists_decaysBetween_of_pathOperator {x y : MonopoleFloer.Field Y}
    {z : ℝ → MonopoleFloer.Field Y} (hx : IsMonopole he u q x ∧ IsNondegenerate he u q (blowUp e x))
    (hy : IsMonopole he u q y ∧ IsNondegenerate he u q (blowUp e y)) (hz : IsFlowLine he u q x y z)
    {w : ExtendedPath Y} (hw : w ∈ weightedPaths Y)
    (h0 : pathOperator he u q (fun t => blowUp e (z t)) (fun _ => 0) w = 0) :
    ∃ h, DecaysBetween he u x y h ∧ pairFlow he u q z h = 0 ∧
      h 0 = pushTangent (blowUp e (z 0)) (toTangent e (blowUp e (z 0)) (w 0).2) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  have : IsFiniteMeasure (frameVolume e.toFun) :=
    SeibergWitten.isFiniteMeasure_frameVolume e.isFrame
  obtain ⟨hγ, hc, hr, hf, hb⟩ := hz.blowUp_path hu hu0 hq hx.1 hy.1
  have hzs := isSmoothField_slice hz.smooth
  have hγ' := isTrajectory_blowUp hu hu0 hq hz hx.1 hy.1 ⟨hx.1.isCriticalPoint, rfl⟩
    ⟨hy.1.isCriticalPoint, rfl⟩
  have h₀ := tendsToPoint_blowUp e.isFrame hzs hx.1.smooth hx.1.spinor_ne_zero hz.tendsto_atBot
  have h₁ := tendsToPoint_blowUp e.isFrame hzs hy.1.smooth hy.1.spinor_ne_zero hz.tendsto_atTop
  have hxr := (isConfiguration_blowUp e.isFrame hx.1.smooth hx.1.spinor_ne_zero).2.ne'
  have hyr := (isConfiguration_blowUp e.isFrame hy.1.smooth hy.1.spinor_ne_zero).2.ne'
  obtain ⟨r, hr0, hC⟩ := exists_isBigO_of_pathOperator hu hu0 hq hx.2 hy.2 hxr hyr hγ' h₀ h₁ hw h0
  obtain ⟨-, hR, m, hm, hm'⟩ := isConvergingPath_of_isTrajectory hu hu0 hq hT hγ'
    hx.1.isCriticalPoint hy.1.isCriticalPoint hxr hyr h₀ h₁
  obtain ⟨R, hR⟩ := (hR 0).exists_bound
  obtain ⟨F, hF⟩ := hz.exists_norm_spinor_le hx.1 hy.1
  have hρ : (fun p : ℝ × Y => (blowUp e.toFun (z p.1)).radius) =O[⊤] fun _ => (1 : ℝ) :=
    isBigO_top.2 ⟨R, fun p => by simpa using hR p.1⟩
  have hφ : (fun p : ℝ × Y => (blowUp e.toFun (z p.1)).spinor p.2) =O[⊤] fun _ => (1 : ℝ) := by
    refine isBigO_top.2 ⟨F / m, fun p => ?_⟩
    have h1 : (blowUp e.toFun (z p.1)).radius • (blowUp e.toFun (z p.1)).spinor p.2 =
      (z p.1).2 p.2 := congrFun (congrArg Prod.snd (hb p.1)) p.2
    have h2 := h1 ▸ hF p.1 p.2
    rw [norm_smul, Real.norm_of_nonneg (hc p.1).2.1] at h2
    rw [norm_one, mul_one, le_div_iff₀ hm, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hm' p.1) (norm_nonneg _)).trans h2
  have hφ' : (fun p : ℝ × Y => spinorSMul (direction e.isFrame u p.2) Complex.I
      ((blowUp e.toFun (z p.1)).spinor p.2)) =O[⊤] fun _ => (1 : ℝ) :=
    (hφ.norm_left.congr_left fun p => (SeibergWitten.norm_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 p.2)) Complex.norm_I _).symm
        ).of_norm_left
  have hk := isSmoothFamily_pushTangent hγ (isTangentAlong_toTangent (he := e.isFrame) hγ hc hr
    hw.2.1).1
  have h1 := pairFlow_pushTangent_toTangent (he := e.isFrame) hn hq.smooth hγ hc hr hf hw.2.1 h0
  have h2 := deriv_add_orbitAdjoint_pushTangent (he := e.isFrame) hn hq.smooth hc hr hw.2.1 h0 hw.1
  simp only [hb] at h1 h2
  have hw2 := hC.prod_left_snd.prod_left_snd
  have hint {g : ℝ × Y → ℍ[ℝ]} (hg : g =O[⊤] fun _ => (1 : ℝ)) := isBigO_integral_inner
    (μ := frameVolume e.toFun) (E := fun t => Real.exp (-r * |t|)) hg hw2
  refine hz.exists_decaysBetween hu hu0 hq hx hy (c := fun t => (w t).1) hw.1 hk h1
    (memLp_of_isBigO e.isFrame hw.1.continuous hr0 hC.prod_left_fst)
    (memLp_of_isBigO e.isFrame (hk.1.continuous.prodMk hk.2.continuous) hr0
      (hC.prod_left_snd.prod_left_fst.prod_left ?_))
    (memLp_of_isBigO e.isFrame ((FarTopology.InstantonClosed.contMDiff_timeDeriv hw.1).add
      (isSmoothFamily_orbitAdjoint hn hz.smooth hk)).continuous hr0 ?_)
  · have h3 := ((hint hφ).smul hφ).congr_right fun p => mul_one _
    exact h3.add ((hρ.smul (hw2.sub h3)).congr_right fun p => one_mul _)
  · exact ((hφ.norm_left.pow 2).mul (hint hφ')).neg_left.congr (fun p => (h2 p.1 p.2).symm)
      fun p => by simp

end Decay

end FurtherProofs.MonopoleKnot
