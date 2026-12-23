/-
Obstructions along flow lines of monopoles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Orbits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trapezoid
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FamilyBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FlowUnique
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.TameFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.DualEstimate
import Mathlib.MeasureTheory.Integral.Asymptotics

/-!
# Obstructions along flow lines

The decaying solutions of the adjoint of the linearised equation vanish along constant flow lines.
Along another flow line such a solution is orthogonal to the velocity, so it is zero if it is
tangent to the flow line modulo gauge.  Hence families of perturbations that separate paths detect
all obstructions.

## Main results

* `FurtherProofs.MonopoleKnot.exists_fieldNorm_gradient_le`: the gradient is bounded near a smooth
  limit.
* `FurtherProofs.MonopoleKnot.IsObstruction.eq_zero_of_const`: constant flow lines have no
  obstructions.
* `FurtherProofs.MonopoleKnot.TameFamily.Separates.detects`: separation detects the others.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten Filter Metric

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- The gradient at a point is bounded by the values and the first derivatives. -/
theorem exists_norm_gradient_le [CompactSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (M : ℝ) :
    ∃ B : ℝ, ∀ x : MonopoleFloer.Field Y, IsSmoothField x → ∀ y, ‖x.1 y‖ ≤ M → ‖x.2 y‖ ≤ M →
      (∀ i, ‖frameDeriv e i x.1 y‖ ≤ M) → (∀ i, ‖frameDeriv e i x.2 y‖ ≤ M) →
        ‖(gradient he u (fun _ => 0) x).1 y‖ ≤ B ∧ ‖(gradient he u (fun _ => 0) x).2 y‖ ≤ B := by
  have hi := contMDiff_totalSpace_of_isLocalFrameOn he
  have h1 : ∀ i j k, Continuous (structureFunction he i j k) := fun i j k =>
    (contMDiff_structureFunction he i j k).continuous
  have h2 : ∀ i, Continuous (spinCoeff he i) := fun i => (contMDiff_spinCoeff i).continuous
  have h3 : Continuous (direction he u) := hn.continuous
  have h4 : ∀ i, Continuous (frameDeriv e i (direction he u)) := fun i =>
    (contMDiff_frameDeriv (hi i) hn).continuous
  have h5 : ∀ i, Continuous (frameDeriv e i fun y => imQ (direction he u y)) := fun i =>
    (contMDiff_frameDeriv (hi i) (imQCLM.contMDiff.comp hn)).continuous
  have h6 : Continuous imQ := imQCLM.continuous
  have hF : Continuous fun p : Y × (Fin 3 → ℝ) × ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) × (Fin 3 → Fin 3 → ℝ) =>
      ((fun k => curvature he u p.1 p.2.1 p.2.2.2.2 (k + 1) (k + 2) +
        cliffordCLM k p.2.2.1 (p.2.2.1 * imQCLM (direction he u p.1)) : Fin 3 → ℝ),
        dirac he u p.1 p.2.1 p.2.2.1 p.2.2.2.1) := by
    simp only [curvature, dirac, clifford, spinorDeriv]
    refine Continuous.prodMk (continuous_pi fun k => ?_) (continuous_finsetSum _ fun i _ => ?_)
    · have h7 : Continuous fun y => direction he u y ⬝ᵥ
          crossProduct (frameDeriv e (k + 1) (direction he u) y)
            (frameDeriv e (k + 2) (direction he u) y) := by
        have h8 := h4 (k + 1)
        have h9 := h4 (k + 2)
        simp only [dotProduct, cross_apply, Fin.sum_univ_three]
        simp
        fun_prop
      have h8 := h1 (k + 1) (k + 2)
      fun_prop
    · have h7 := h5 i
      have h8 := h2 i
      fun_prop
  obtain ⟨B, hB⟩ := ((isCompact_univ (X := Y)).prod (isCompact_closedBall
    (0 : (Fin 3 → ℝ) × ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) × (Fin 3 → Fin 3 → ℝ)) M)).exists_bound_of_continuousOn
      hF.continuousOn
  refine ⟨B, fun x hx y ha hφ hda hdφ => ?_⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans hφ
  have h7 : ∀ i j, frameDeriv e i (fun p => x.1 p j) y = frameDeriv e i x.1 y j := fun i j =>
    frameDeriv_clm_apply e i (ContinuousLinearMap.proj (R := ℝ) j)
      (hx.1.mdifferentiableAt (by simp))
  have h8 := norm_prod_le_iff.1 (hB (y, x.1 y, x.2 y, fun i => frameDeriv e i x.2 y,
    fun i => frameDeriv e i x.1 y) ⟨mem_univ _, mem_closedBall_zero_iff.2
      (norm_prod_le_iff.2 ⟨ha, norm_prod_le_iff.2 ⟨hφ, norm_prod_le_iff.2
        ⟨(pi_norm_le_iff_of_nonneg hM).2 hdφ, (pi_norm_le_iff_of_nonneg hM).2 hda⟩⟩⟩)⟩)
  refine ⟨?_, ?_⟩
  · refine Eq.trans_le (congrArg norm (funext fun k => ?_)) h8.1
    simp only [gradient, im_quadratic_eq_cliffordCLM, starCurvature, h7]
    simp [imQCLM_apply]
  · refine Eq.trans_le ?_ h8.2
    simp [gradient, diracOperator]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The scalar product with the opposite of a field. -/
theorem fieldInner_neg_right (x h : MonopoleFloer.Field Y) :
    fieldInner e x (-h) = -fieldInner e x h := by
  simp [fieldInner, ← integral_neg, add_comm]

/-- Obstructions tend to zero. -/
theorem IsObstruction.tendsto_fieldNorm {z k : ℝ → MonopoleFloer.Field Y}
    (hk : IsObstruction he u q z k) :
    Tendsto (fun t => fieldNorm e 0 (k t)) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨C, δ, hδ, h⟩ := hk.exists_fieldNorm_le
  refine squeeze_zero (fun t => Real.sqrt_nonneg _) h ?_
  have h1 : Tendsto (fun t : ℝ => -δ * |t|) (cocompact ℝ) atBot :=
    (tendsto_norm_cocompact_atTop (E := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.2 hδ)
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C

variable [CompactSpace Y]

/-- The norms of an obstruction are integrable. -/
theorem IsObstruction.integrable_fieldNorm {z k : ℝ → MonopoleFloer.Field Y}
    (hk : IsObstruction he u q z k) : Integrable fun t => fieldNorm e 0 (k t) := by
  obtain ⟨c, δ, hδ, h5⟩ := hk.exists_fieldNorm_le
  have h6 : Integrable fun t : ℝ => Real.exp (-δ * |t|) := by
    have h7 : Continuous fun t : ℝ => Real.exp (-δ * |t|) := by fun_prop
    refine LocallyIntegrable.integrable_of_isBigO_atTop_of_norm_isNegInvariant
      h7.locallyIntegrable (.of_forall fun t => by simp) (g := fun t => Real.exp (-δ * t))
        (EventuallyEq.isBigO ?_) ⟨Ioi 0, Ioi_mem_atTop 0,
          integrableOn_exp_mul_Ioi (neg_lt_zero.2 hδ) 0⟩
    filter_upwards [Ioi_mem_atTop 0] with t ht
    rw [abs_of_pos ht]
  refine (h6.const_mul c).mono' (continuous_fieldNorm_family he hk.smooth 0).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ fieldNorm e 0 (k t) from Real.sqrt_nonneg _)]
  exact h5 t

variable [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- The derivative of the gradient is symmetric. -/
theorem fieldInner_fieldDerivative_gradient (hq : IsTame he u q) {x h k : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hh : IsSmoothField h) (hk : IsSmoothField k) :
    fieldInner e (fieldDerivative (gradient he u q) ![h] x) k =
      fieldInner e h (fieldDerivative (gradient he u q) ![k] x) := by
  obtain ⟨L, hL⟩ := exists_isGradientOf_gradient hu hu0 hq
  rw [hL.fieldInner_fieldDerivative he (isSmoothMap_gradient (contMDiff_direction he u hu hu0)
    hq.smooth) hx hh hk, fieldInner_comm]

/-- **Constant flow lines have no obstructions.** -/
theorem IsObstruction.eq_zero_of_const (hq : IsTame he u q) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) {k : ℝ → MonopoleFloer.Field Y}
    (hk : IsObstruction he u q (fun _ => x) k) : k = 0 := by
  funext t
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y => (t - p.1, p.2) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have h1 := isSmoothFamily_shift hk.smooth t
  have h2 : IsSmoothFamily fun s => k (t - s) := ⟨hk.smooth.1.comp hs, hk.smooth.2.comp hs⟩
  have h3 : ∀ s, timeDeriv 1 (fun s => k (t - s)) s = -timeDeriv 1 k (t - s) := fun s => by
    simp only [timeDeriv_one]
    exact Prod.ext (funext fun y => deriv_comp_const_sub (fun s => (k s).1 y) t s)
      (funext fun y => deriv_comp_const_sub (fun s => (k s).2 y) t s)
  -- the scalar product of the values at `t + s` and `t - s` does not depend on `s`
  have h4 : ∀ s, HasDerivAt (fun s => fieldInner e (k (s + t)) (k (t - s))) 0 s := fun s => by
    refine (hasDerivAt_fieldInner_path he h1 h2 s).congr_deriv ?_
    rw [timeDeriv_shift, h3, fieldInner_neg_right, hk.flow, hk.flow,
      fieldInner_fieldDerivative_gradient hu hu0 hq hx (isSmoothField_slice hk.smooth _)
        (isSmoothField_slice hk.smooth _), add_neg_cancel]
  have h5 : Tendsto (fun s => fieldInner e (k (s + t)) (k (t - s))) (cocompact ℝ) (𝓝 0) := by
    have h6 := (hk.tendsto_fieldNorm.comp
      (Homeomorph.addRight t).isClosedEmbedding.tendsto_cocompact).mul
        (hk.tendsto_fieldNorm.comp (Homeomorph.subLeft t).isClosedEmbedding.tendsto_cocompact)
    rw [mul_zero] at h6
    exact squeeze_zero_norm (fun s => abs_fieldInner_le he (isSmoothField_slice hk.smooth _)
      (isSmoothField_slice hk.smooth _)) h6
  have h6 : ∀ s, fieldInner e (k (s + t)) (k (t - s)) = fieldInner e (k t) (k t) := fun s => by
    have := is_const_of_deriv_eq_zero (fun s => (h4 s).differentiableAt) (fun s => (h4 s).deriv) s 0
    simpa using this
  simp only [h6] at h5
  exact eq_zero_of_fieldInner_self he (isSmoothField_slice hk.smooth t)
    (tendsto_nhds_unique tendsto_const_nhds h5)

/-- The gradient is bounded near a smooth limit. -/
theorem exists_fieldNorm_gradient_le (hq : IsTame he u q) {l : Filter ℝ}
    {z : ℝ → MonopoleFloer.Field Y} (hz : ∀ t, IsSmoothField (z t)) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (h : TendsToField e l z x) :
    ∃ B : ℝ, ∀ᶠ t in l, fieldNorm e 0 (gradient he u q (z t)) ≤ B := by
  have hn := contMDiff_direction he u hu hu0
  have hi := contMDiff_totalSpace_of_isLocalFrameOn he
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hc : Continuous fun y => (x.1 y, x.2 y, (fun i => frameDeriv e i x.1 y : Fin 3 → Fin 3 → ℝ),
      (fun i => frameDeriv e i x.2 y : Fin 3 → ℍ[ℝ])) :=
    hx.1.continuous.prodMk (hx.2.continuous.prodMk ((continuous_pi fun i =>
      (contMDiff_frameDeriv (hi i) hx.1).continuous).prodMk (continuous_pi fun i =>
        (contMDiff_frameDeriv (hi i) hx.2).continuous)))
  obtain ⟨K, hK⟩ := (isCompact_univ (X := Y)).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨B, hB⟩ := exists_norm_gradient_le (he := he) hn (K + 1)
  obtain ⟨C, hC⟩ := hq.linear_bound
  set V := (frameVolume e).real univ
  refine ⟨√(4 * B ^ 2 * V) + |C| * (√((K + 1) ^ 2 * V) + 1), ?_⟩
  filter_upwards [h.1 [] 1 one_pos, h.2 [] 1 one_pos, eventually_all.2 fun i => h.1 [i] 1 one_pos,
    eventually_all.2 fun i => h.2 [i] 1 one_pos] with t h1 h2 h3 h4
  have hK' : ∀ y, (‖x.1 y‖ ≤ K ∧ ‖x.2 y‖ ≤ K) ∧ (∀ i, ‖frameDeriv e i x.1 y‖ ≤ K) ∧
      ∀ i, ‖frameDeriv e i x.2 y‖ ≤ K := fun y => by
    have h5 := norm_prod_le_iff.1 (hK y (mem_univ y))
    have h6 := norm_prod_le_iff.1 h5.2
    have h7 := norm_prod_le_iff.1 h6.2
    exact ⟨⟨h5.1, h6.1⟩, fun i => (norm_le_pi_norm _ i).trans h7.1,
      fun i => (norm_le_pi_norm _ i).trans h7.2⟩
  have hadd : ∀ {V : Type} [NormedAddCommGroup V] {a b : V}, ‖a - b‖ < 1 → ‖b‖ ≤ K →
      ‖a‖ ≤ K + 1 := fun {V} _ a b h5 h6 => by linarith [norm_le_norm_sub_add a b]
  have h5 : ∀ y, ‖(z t).2 y‖ ≤ K + 1 := fun y => hadd (h2 y) (hK' y).1.2
  have h6 := fun y => hB (z t) (hz t) y (hadd (h1 y) (hK' y).1.1) (h5 y)
    (fun i => hadd (h3 i y) ((hK' y).2.1 i)) fun i => hadd (h4 i y) ((hK' y).2.2 i)
  have hg := isSmoothField_gradient he hn (hz t)
  rw [gradient_eq_add he u q]
  refine (fieldNorm_add_le he 0 hg (isSmoothField_apply hq.smooth (hz t))).trans
    (add_le_add ?_ ((hC _ (hz t)).trans (mul_le_mul (le_abs_self C) (add_le_add_left
      (Real.sqrt_le_sqrt ?_) 1) (by positivity) (abs_nonneg C))))
  · refine Real.le_sqrt_of_sq_le ?_
    rw [fieldNorm_zero_sq]
    refine (integral_mono (g := fun _ => 4 * B ^ 2) (integrable_frameVolume he
      ((hg.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp hg.1.continuous).pow 2))) (integrable_const _)
          fun y => ?_).trans_eq (by simp [V, mul_comm])
    have h7 : ∀ i, (gradient he u (fun _ => 0) (z t)).1 y i ^ 2 ≤ B ^ 2 := fun i => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm _ i).trans (h6 y).1) 2
    have h8 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h7 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h8
    exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h6 y).2 2) h8).trans_eq
      (by push_cast; ring)
  · exact (integral_mono (g := fun _ => (K + 1) ^ 2) (integrable_frameVolume he
      ((hz t).2.continuous.norm.pow 2)) (integrable_const _) fun y =>
        pow_le_pow_left₀ (norm_nonneg _) (h5 y) 2).trans_eq (by simp [V, mul_comm])

/-- **Separation detects the obstructions** along flow lines which are not constant. -/
theorem TameFamily.Separates.detects {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : TameFamily he u E} {C : Set (MonopoleFloer.Field Y)} (hQ : Q.Separates C)
    (hq : IsTame he u q) (hC : ∀ x, IsMonopole he u q x ↔ x ∈ C) {x y : MonopoleFloer.Field Y}
    {z : ℝ → MonopoleFloer.Field Y} (hx : x ∈ C) (hy : y ∈ C) (hz : IsFlowLine he u q x y z)
    (h : z 0 ≠ x) : Q.Detects q z := by
  intro k hk hQk
  have hn := contMDiff_direction he u hu hu0
  have hzs := fun t => isSmoothField_slice hz.smooth t
  have hks := fun t => isSmoothField_slice hk.smooth t
  have hz' := MonopoleFloer.isSmoothFamily_timeDeriv hz.smooth 1
  have hG := isSmoothMap_gradient hn hq.smooth
  have h0 : ∀ t, gradient he u q (z t) ≠ 0 := fun t ht =>
    h (hz.eq_of_gradient_eq_zero hu hu0 hq ht 0)
  -- the velocity is not tangent to a gauge orbit
  have h1 : ∀ t f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      timeDeriv 1 z t ≠ orbitDirection he u (z t) f := fun t f hf ht => by
    have h2 := fieldInner_gradient_orbitDirection hf hu hu0 hq (hzs t)
    rw [← ht, hz.flow, fieldInner_neg_right, neg_eq_zero] at h2
    exact h0 t (eq_zero_of_fieldInner_self he (isSmoothField_apply hG (hzs t)) h2)
  -- the scalar product with the velocity is constant
  have h2 : ∀ t, HasDerivAt (fun t => fieldInner e (k t) (timeDeriv 1 z t)) 0 t := fun t => by
    have h3 : timeDeriv 1 (timeDeriv 1 z) t =
        -fieldDerivative (gradient he u q) ![timeDeriv 1 z t] (z t) := by
      have h4 := hG.hasDerivAt_comp hz.smooth t
      refine (congrArg (timeDeriv 1 · t) (funext hz.flow)).trans ?_
      rw [timeDeriv_one]
      exact Prod.ext (funext fun y => (h4 y).1.fun_neg.deriv)
        (funext fun y => (h4 y).2.fun_neg.deriv)
    refine (hasDerivAt_fieldInner_path he hk.smooth hz' t).congr_deriv ?_
    rw [h3, hk.flow, fieldInner_neg_right, fieldInner_fieldDerivative_gradient hu hu0 hq (hzs t)
      (hks t) (isSmoothField_slice hz' t), add_neg_cancel]
  have h3 : ∀ t, fieldInner e (k t) (timeDeriv 1 z t) = 0 := fun t => by
    obtain ⟨B, hB⟩ := exists_fieldNorm_gradient_le hu hu0 hq hzs ((hC y).2 hy).smooth
      hz.tendsto_atTop
    have h4 : Tendsto (fun t => fieldInner e (k t) (timeDeriv 1 z t)) atTop (𝓝 0) := by
      have h5 := (hk.tendsto_fieldNorm.mono_left atTop_le_cocompact).mul_const B
      rw [zero_mul] at h5
      refine squeeze_zero_norm' ?_ h5
      filter_upwards [hB] with t ht
      rw [hz.flow, fieldInner_neg_right, norm_neg]
      exact (abs_fieldInner_le he (hks t) (isSmoothField_apply hG (hzs t))).trans
        (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _))
    exact tendsto_nhds_unique tendsto_const_nhds (h4.congr fun s => is_const_of_deriv_eq_zero
      (fun s => (h2 s).differentiableAt) (fun s => (h2 s).deriv) s t)
  funext t
  obtain ⟨r, f, hf, h5⟩ := hQ x hx y hy z k hz.smooth hk.smooth hz.tendsto_atBot hz.tendsto_atTop
    (fun t => ⟨hz.spinor_ne_zero hu hu0 hq ((hC x).2 hx).spinor_ne_zero t, fun ht =>
      h0 t ((hC _).2 ht).gradient_eq_zero⟩)
    (fun s t g hg hst => hz.eq_of_eq_gaugeField hu hu0 hq h hg hst) h1 hk.integrable_fieldNorm hQk t
  have h6 : fieldInner e (r • timeDeriv 1 z t) (k t) =
      r * fieldInner e (timeDeriv 1 z t) (k t) := by
    rw [fieldInner, fieldInner, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp [real_inner_smul_left, Fin.sum_univ_three]
    ring
  refine eq_zero_of_fieldInner_self he (hks t) ?_
  nth_rw 1 [h5]
  rw [fieldInner_add_left he (isSmoothField_smul (isSmoothField_slice hz' t) r)
    (isSmoothField_orbitDirection hf hn (hzs t)) (hks t), h6, fieldInner_comm, h3, mul_zero,
    zero_add, fieldInner_comm, hk.fieldInner_eq_zero t f hf]

end FurtherProofs.MonopoleKnot
