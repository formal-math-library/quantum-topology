/-
Vector fields with positive divergence on manifolds all of whose ends carry a slowly growing weight.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.WeightedDivergence

/-!
# Energy with slow growth

Let a vector field on a manifold with cylindrical ends have a divergence which is not negative on
the ends, and let its flux through each slice of the ends be at most a multiple of the integral of
the divergence over the slice.  If the divergence grows slowly on the ends, then its integral over
the part before the ends is not positive, and it vanishes if the divergence is not negative there.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.integral_le_neg_integral`: the inequality.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M (n + 1)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {τ : M → ℝ}
  {Φ : κ → T.End J}

/-- The weight of slope `-δ` on all ends. -/
def decay (τ : M → ℝ) (δ : ℝ) (x : M) : ℝ := Real.exp (-δ * (lateTime (τ x - 1) + 1))

omit [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] in
theorem continuous_decay (hτ : Continuous τ) {δ : ℝ} : Continuous (decay τ δ) :=
  Real.continuous_exp.comp (((contDiff_lateTime.continuous.comp (hτ.sub continuous_const)).add
    continuous_const).const_mul _)

namespace IsEndSystem

variable (h : IsEndSystem τ Φ) {X : M → PiLp 2 fun _ : Fin (n + 1) => ℝ}
  (hX : (trivial T ℝ).forms.IsSmooth X) {u g : M → ℝ} (hu : ∀ x, 0 ≤ u x) (huc : Continuous u)
  {C : ℝ} (hC0 : 0 ≤ C)
  (hC : ∀ k t, 0 < (Φ k).sign * t → |∫ y, X ((Φ k).map (t, y)) 0 ∂(Φ k).frame.volume| ≤
    C * ∫ y, u ((Φ k).map (t, y)) ∂(Φ k).frame.volume) {δ : ℝ} (hδ0 : 0 ≤ δ)
include h hX hu huc hC0 hC hδ0

/-- The divergence against a weight which is cut off. -/
private theorem abs_integral_decay_mul_divergence_le {m : ℕ} (hm : 1 ≤ m) :
    |∫ x, stepCutoff m (τ x) * decay τ δ x * (trivial T ℝ).divergence X x ∂T.volume| ≤
      C * ∫ x, (|_root_.deriv (stepCutoff m) (τ x)| + δ * stepCutoff m (τ x)) *
        decay τ δ x * u x ∂T.volume := by
  set G : ℝ → ℝ := fun r => stepCutoff m r * Real.exp (-δ * (lateTime (r - 1) + 1))
  set G' : ℝ → ℝ := fun r => (_root_.deriv (stepCutoff m) r +
    stepCutoff m r * (-δ * Real.smoothTransition ((r - 1) / 2))) *
      Real.exp (-δ * (lateTime (r - 1) + 1))
  have hG (r : ℝ) : HasDerivAt G (G' r) r := by
    refine ((((contDiff_stepCutoff m).differentiable (by simp) r).hasDerivAt.mul
      ((((hasDerivAt_lateTime _).comp_sub_const r 1).add_const 1).const_mul
        (-δ)).exp)).congr_deriv ?_
    ring
  have hGs : ContDiff ℝ ∞ G := (contDiff_stepCutoff m).mul (Real.contDiff_exp.comp
    (contDiff_const.mul ((contDiff_lateTime.comp (contDiff_id.sub contDiff_const)).add
      contDiff_const)))
  set φ : M → ℝ := fun x => G (τ x)
  have hφs : ContMDiff I 𝓘(ℝ) ∞ φ := hGs.contMDiff.comp h.contMDiff
  have hφc : HasCompactSupport φ := HasCompactSupport.intro (h.isCompact_le (m + 1)) fun x hx => by
    simp [φ, G, stepCutoff_eq_zero (le_of_lt (not_le.1 hx))]
  have hφ0 (x : M) (hx : τ x ≤ 0) : (trivial T ℝ).gradient φ x = 0 := by
    have h4 : φ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds
        (hx.trans_lt one_pos)] with y hy
      have h5 : τ y - 1 ≤ 0 := sub_nonpos.2 (le_of_lt hy)
      simp [φ, G, lateTime_of_nonpos h5, stepCutoff_eq_one ((le_of_lt hy).trans
        (Nat.one_le_cast.2 hm))]
    ext i
    rw [gradient_apply, deriv_trivial, frameDeriv, h4.mfderiv_eq]
    exact frameDeriv_fun_const T.frame i (1 : ℝ) x
  have hφf (k : κ) (P : ℝ × (Φ k).Slice) (hP : P ∈ (Φ k).map.source) :
      φ ((Φ k).map P) = G ((Φ k).sign * P.1) := congrArg G (h.apply_map k P hP)
  have hf (k : κ) (t : ℝ) : HasDerivAt (fun t => G ((Φ k).sign * t))
      (G' ((Φ k).sign * t) * ((Φ k).sign * 1)) t :=
    (hG _).comp t ((hasDerivAt_id t).const_mul (Φ k).sign)
  refine (h.abs_integral_mul_divergence_le hX hC huc hφs hφc hφ0 hφf hf).trans
    (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ fun x =>
      mul_nonneg (norm_nonneg _) (hu x)) ?_ (ae_of_all _ fun x =>
        mul_le_mul_of_nonneg_right ?_ (hu x))) hC0)
  · have hτ := h.contMDiff.continuous
    refine (((((contDiff_stepCutoff m).continuous_deriv (by simp)).comp hτ).abs.add
      (((contDiff_stepCutoff m).continuous.comp hτ).const_mul δ)).mul
        (continuous_decay hτ)).mul huc |>.integrable_of_hasCompactSupport
          (HasCompactSupport.intro (h.isCompact_le (m + 1)) fun x hx => ?_)
    simp [stepCutoff_eq_zero (le_of_lt (not_le.1 hx)),
      deriv_stepCutoff_eq_zero fun h : τ x ∈ Icc (m : ℝ) (m + 1) => hx h.2]
  · have h4 := stepCutoff_nonneg m (τ x)
    rcases le_or_gt (τ x) 0 with hx | hx
    · rw [hφ0 x hx, norm_zero]
      exact mul_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hδ0 h4)) (Real.exp_nonneg _)
    · obtain ⟨k, P, hP, rfl⟩ := h.exists_map_eq hx
      rw [(Φ k).gradient_map (hφf k) hP (hφs.mdifferentiableAt (by simp)) (hf k P.1),
        PiLp.norm_single, decay, ← h.apply_map k P hP, mul_one, norm_mul, norm_mul,
        Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs (Φ k).sign,
        (Φ k).abs_sign, mul_one]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl ?_))
        (Real.exp_nonneg _)
      rw [abs_mul, abs_of_nonneg h4, abs_mul, abs_neg, abs_of_nonneg hδ0,
        abs_of_nonneg (Real.smoothTransition.nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hδ0
        (Real.smoothTransition.le_one _)) h4

/-- **Slow growth of the energy.**  The divergence of the vector field `X` is the sum of the
function `u`, which is not negative, and of the function `g`, which vanishes on the ends. -/
theorem integral_le_neg_integral (hg : ∀ x, 0 < τ x → g x = 0)
    (hd : ∀ x, (trivial T ℝ).divergence X x = u x + g x)
    (hi : Integrable (fun x => decay τ δ x * u x) T.volume) :
    (1 - δ * C) * ∫ x, decay τ δ x * u x ∂T.volume ≤ -∫ x, g x ∂T.volume := by
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_stepCutoff
  have hτm : Measurable τ := h.contMDiff.continuous.measurable
  set f : M → ℝ := fun x => decay τ δ x * u x
  have hf0 (x : M) : 0 ≤ f x := mul_nonneg (Real.exp_nonneg _) (hu x)
  have h1 := tendsto_integral_stepCutoff_mul hτm hi
  have h2 := tendsto_setIntegral_shell hτm hi
  have hgc : Continuous g := by
    have h3 := (trivial T ℝ).isParallel_traceForm.isSmooth (isSmooth_gradient hX)
    refine ((isSmooth_trivial.1 h3).continuous.sub huc).congr fun x => ?_
    refine sub_eq_iff_eq_add'.2 (Eq.trans ?_ (hd x))
    exact traceForm_apply _
  have hgi : Integrable g T.volume := hgc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (h.isCompact_le 0) fun x hx => hg x (not_le.1 hx))
  have h3 (m : ℕ) (hm : 1 ≤ m) : ∫ x, stepCutoff m (τ x) * f x ∂T.volume + ∫ x, g x ∂T.volume ≤
      C * (δ * ∫ x, stepCutoff m (τ x) * f x ∂T.volume +
        D * ∫ x in {x | τ x ∈ Icc (m : ℝ) (m + 1)}, |f x| ∂T.volume) := by
    have hS : MeasurableSet (τ ⁻¹' Icc (m : ℝ) (m + 1)) := hτm measurableSet_Icc
    have i1 : Integrable (fun x => stepCutoff m (τ x) * f x) T.volume := hi.norm.mono'
      (((contDiff_stepCutoff m).continuous.measurable.comp hτm).aestronglyMeasurable.mul
        hi.aestronglyMeasurable) (ae_of_all _ fun x => (norm_mul _ _).trans_le
          (mul_le_of_le_one_left (norm_nonneg _) (abs_stepCutoff_le_one _ _)))
    have i2 := (hi.abs.const_mul D).indicator hS
    have e1 := h.abs_integral_decay_mul_divergence_le hX hu huc hC0 hC hδ0 hm
    have e2 (x : M) : stepCutoff m (τ x) * decay τ δ x * (trivial T ℝ).divergence X x =
        stepCutoff m (τ x) * f x + g x := by
      rw [hd, mul_add, mul_assoc]
      congr 1
      rcases lt_or_ge 0 (τ x) with hx | hx
      · rw [hg x hx, mul_zero]
      · have h5 : τ x - 1 ≤ 0 := by linarith
        have h6 : τ x ≤ (m : ℝ) := hx.trans m.cast_nonneg
        simp [decay, lateTime_of_nonpos h5, stepCutoff_eq_one h6]
    simp only [e2, mul_assoc] at e1
    rw [integral_add i1 hgi] at e1
    refine (le_abs_self _).trans (e1.trans (mul_le_mul_of_nonneg_left
      ((integral_mono_of_nonneg (ae_of_all _ fun x => ?_) ((i1.const_mul δ).add i2)
        (ae_of_all _ fun x => ?_)).trans_eq ?_) hC0))
    · exact mul_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hδ0 (stepCutoff_nonneg m _))) (hf0 x)
    · show (|_root_.deriv (stepCutoff m) (τ x)| + δ * stepCutoff m (τ x)) * f x ≤
        δ * (stepCutoff m (τ x) * f x) +
          (τ ⁻¹' Icc (m : ℝ) (m + 1)).indicator (fun x => D * |f x|) x
      rw [add_mul, add_comm, mul_assoc]
      refine add_le_add le_rfl ?_
      by_cases hx : x ∈ τ ⁻¹' Icc (m : ℝ) (m + 1)
      · rw [indicator_of_mem hx, abs_of_nonneg (hf0 x)]
        exact mul_le_mul_of_nonneg_right (hD _ _) (hf0 x)
      · rw [indicator_of_notMem hx, deriv_stepCutoff_eq_zero hx, abs_zero, zero_mul]
    · rw [integral_add' (i1.const_mul _) i2, integral_const_mul, integral_indicator hS,
        integral_const_mul]
      rfl
  have h4 := le_of_tendsto_of_tendsto (h1.add_const _)
    (((h1.const_mul δ).add (h2.const_mul D)).const_mul C) ((eventually_ge_atTop 1).mono h3)
  linarith

end IsEndSystem

end FurtherProofs.InstantonKnot
