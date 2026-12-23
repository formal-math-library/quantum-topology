/-
Square integrable subharmonic sections are parallel.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets

/-!
# Subharmonic sections

On a manifold with an exhaustion a square integrable section is parallel if the inner product with
its Laplacian is nowhere negative, for example if it is harmonic: integration by parts with cut-offs
of small slope leaves nothing at infinity.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.gradient_eq_zero_of_inner_divergence`: such sections
  are parallel.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {f : M → V}

/-- The derivative of a subharmonic section where a cut-off is one. -/
private theorem MetricBundle.integral_norm_sq_gradient_le (hf : F.IsSmooth f)
    (h0 : MemLp f 2 T.volume) (h : ∀ x, 0 ≤ ⟪f x, F.divergence (F.gradient f) x⟫) {θ : M → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hc : HasCompactSupport θ) {c : ℝ}
    (hθc : ∀ x i, |frameDeriv T.frame i θ x| ≤ c) :
    ∫ x, ‖θ x • F.gradient f x‖ ^ 2 ∂T.volume ≤ 4 * n * c ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂T.volume := by
  have hg := isSmooth_gradient hf
  have hi {u v : M → PiLp 2 fun _ : Fin n => V} (hu : F.forms.IsSmooth u) (hv : F.forms.IsSmooth v)
      (hcu : HasCompactSupport u) : Integrable (fun x => ⟪u x, v x⟫) T.volume :=
    (hu.contMDiff_inner hv).continuous.integrable_of_hasCompactSupport
      (hcu.mono fun x hx h0 => hx (by simp [h0]))
  have h1 : ∫ x, ⟪F.gradient (fun y => θ y • θ y • f y) x, F.gradient f x⟫ ∂T.volume ≤ 0 := by
    rw [← neg_nonneg, ← F.integral_inner_divergence ((hf.smul hθ).smul hθ) hg (.inl hc.smul_right)]
    refine integral_nonneg fun x => ?_
    rw [real_inner_smul_left, real_inner_smul_left, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (h x)
  have h2 (x : M) : ‖θ x • F.gradient f x‖ ^ 2 / 2 - 2 * n * c ^ 2 * ‖f x‖ ^ 2 ≤
      ⟪F.gradient (fun y => θ y • θ y • f y) x, F.gradient f x⟫ := by
    have hθ' := (hθ x).mdifferentiableAt (by simp)
    set D := T.tensorDeriv V θ x (f x)
    have h3 : F.gradient (fun y => θ y • θ y • f y) x =
        θ x • (θ x • F.gradient f x + (2 : ℝ) • D) := by
      rw [gradient_smul hθ' ((hf.isDiffAt x).smul hθ'), gradient_smul hθ' (hf.isDiffAt x), map_smul,
        smul_add, smul_add, two_smul, smul_add, add_assoc]
    have h4 : ‖D‖ ^ 2 ≤ n * c ^ 2 * ‖f x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine (Finset.sum_le_card_nsmul _ _ (c ^ 2 * ‖f x‖ ^ 2) fun i _ => ?_).trans_eq (by
        simp [mul_assoc])
      rw [T.tensorDeriv_apply, norm_smul, mul_pow, Real.norm_eq_abs]
      gcongr
      exact hθc x i
    rw [h3, real_inner_smul_left, ← real_inner_smul_right, inner_add_left,
      real_inner_self_eq_norm_sq, real_inner_smul_left]
    have h5 := neg_le_of_abs_le (abs_real_inner_le_norm D (θ x • F.gradient f x))
    nlinarith [sq_nonneg (‖θ x • F.gradient f x‖ - 2 * ‖D‖)]
  have h6 : Integrable (fun x => ‖f x‖ ^ 2) T.volume := h0.integrable_norm_pow two_ne_zero
  have h7 : Integrable (fun x => ‖θ x • F.gradient f x‖ ^ 2) T.volume := by
    simp only [← real_inner_self_eq_norm_sq]
    exact hi (hg.smul hθ) (hg.smul hθ) hc.smul_right
  have h8 := integral_mono ((h7.div_const 2).sub (h6.const_mul (2 * n * c ^ 2)))
    (hi (isSmooth_gradient ((hf.smul hθ).smul hθ)) hg ?_) h2
  · refine le_of_sub_nonpos ?_
    have h9 := integral_sub (h7.div_const 2) (h6.const_mul (2 * n * c ^ 2))
    rw [integral_div, integral_const_mul] at h9
    have h10 := h9.symm.trans_le (h8.trans h1)
    linarith
  · have h9 : HasCompactSupport fun y => θ y • θ y • f y := hc.smul_right
    exact .intro h9 fun x hx => gradient_eq_zero_of_notMem_tsupport hx

/-- **Square integrable subharmonic sections** are parallel. -/
theorem MetricBundle.gradient_eq_zero_of_inner_divergence {τ : M → ℝ} (hτ : IsExhaustion T.frame τ)
    (hf : F.IsSmooth f) (h0 : MemLp f 2 T.volume)
    (h : ∀ x, 0 ≤ ⟪f x, F.divergence (F.gradient f) x⟫) : F.gradient f = 0 := by
  obtain ⟨ψ, C, -, -, -, hc, hb, hψ0, hψ1⟩ := hτ.exists_cutoffs
  set c := ∫ x, ‖f x‖ ^ 2 ∂T.volume
  have h1 (k : ℕ) := integral_norm_sq_gradient_le hf h0 h (hc k).contMDiff
    (hτ.hasCompactSupport_comp (hψ0 k)) fun x => (hb k x).2
  have hlim : Tendsto (fun k : ℕ => 4 * n * (C / (k + 1)) ^ 2 * c) atTop (𝓝 0) := by
    have h2 := (((tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)).pow
      2).const_mul (4 * n : ℝ) |>.mul_const c
    simpa using h2
  have hg := (isSmooth_gradient hf).continuous_norm.pow 2
  funext x₀
  set U := {x | τ x < τ x₀ + 1}
  have hU : IsOpen U := isOpen_lt hτ.contMDiff.continuous continuous_const
  have h2 : ∫ x in U, ‖F.gradient f x‖ ^ 2 ∂T.volume ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (τ x₀)
    filter_upwards [eventually_ge_atTop m] with k hk
    have h3 : Integrable (fun x => ‖ψ k (τ x) • F.gradient f x‖ ^ 2) T.volume :=
      (((isSmooth_gradient hf).smul (hc k).contMDiff).continuous_norm.pow
        2).integrable_of_hasCompactSupport ((hτ.hasCompactSupport_comp (hψ0 k)).mono fun x hx h3 =>
          hx (by simp [h3]))
    refine le_trans (le_of_eq ?_) ((setIntegral_le_integral (s := U) h3 (.of_forall fun x => by
      positivity)).trans (h1 k))
    refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
    have h4 : (m : ℝ) ≤ k := by exact_mod_cast hk
    have h5 : τ x < τ x₀ + 1 := hx
    simp only [hψ1 k (τ x) (by linarith), one_smul]
  have h3 : IntegrableOn (fun x => ‖F.gradient f x‖ ^ 2) U T.volume :=
    (hg.continuousOn.integrableOn_compact (hτ.isCompact_le (τ x₀ + 1))).mono_set fun x hx =>
      show τ x ≤ τ x₀ + 1 from le_of_lt hx
  have h4 := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun x => by positivity) h3).1
    (h2.antisymm (integral_nonneg fun x => by positivity))
  have h5 := Measure.eqOn_open_of_ae_eq (g := 0) h4 hU hg.continuousOn continuousOn_const
    (lt_add_one (τ x₀))
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 h5)

end FurtherProofs.InstantonKnot
