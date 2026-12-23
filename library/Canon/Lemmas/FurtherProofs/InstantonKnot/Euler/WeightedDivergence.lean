/-
Vector fields with positive divergence on manifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Detection
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.WeightedDivergence.Basic

/-!
# Weighted divergences

Let a vector field on a manifold with cylindrical ends have a divergence which is not negative, and
let its flux through each slice of the ends be at most a multiple of the integral of the divergence
over the slice.  Then the divergence vanishes if it is integrable for a weight which grows or decays
slowly enough.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.abs_integral_mul_divergence_le`: the divergence against
  a function of the time.
* `FurtherProofs.InstantonKnot.IsEndSystem.eq_zero_of_divergence_eq`: it vanishes.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M (n + 1)} {T' : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J} {Φ' : κ → T'.End J}

/-- The time on some of the ends, on each of the ends. -/
theorem IsEndSystem.lateTimeOn_map_eq (h : IsEndSystem τ Φ) (S : Set κ) {k : κ}
    {p : ℝ × (Φ k).Slice} (hp : p ∈ (Φ k).map.source) : lateTimeOn τ Φ S ((Φ k).map p) =
      S.indicator 1 k * (lateTime ((Φ k).sign * p.1 - 1) + 1) - 1 := by
  by_cases hk : k ∈ S
  · rw [h.lateTimeOn_map hk hp, indicator_of_mem hk, Pi.one_apply, one_mul, add_sub_cancel_right]
  · rw [lateTimeOn, indicator_of_notMem, indicator_of_notMem hk, zero_mul]
    intro h1
    obtain ⟨l, hl, hl'⟩ := mem_iUnion₂.1 h1
    exact disjoint_left.1 (h.disjoint (ne_of_mem_of_not_mem hl hk)) hl' ((Φ k).map.map_source hp)

/-- The difference of the times vanishes before the ends. -/
theorem timeDifference_eq_zero (Φ' : κ → T'.End J) (p q : κ) {x : M} (hx : τ x ≤ 1) :
    timeDifference τ Φ' p q x = 0 := by
  have h (S : Set κ) : lateTimeOn τ Φ' S x = -1 := by
    rw [lateTimeOn, indicator_apply_eq_zero.2 fun _ => by
      rw [lateTime_of_nonpos (sub_nonpos.2 hx), neg_add_cancel], zero_sub]
  rw [timeDifference, h, h, sub_self]

/-- The difference of the times on the ends. -/
theorem IsEndSystem.timeDifference_map (h : IsEndSystem τ Φ') (p q : κ) {k : κ}
    {P : ℝ × (Φ' k).Slice} (hP : P ∈ (Φ' k).map.source) : timeDifference τ Φ' p q ((Φ' k).map P) =
      (({p} : Set κ).indicator 1 k - ({q} : Set κ).indicator 1 k) *
        (lateTime ((Φ' k).sign * P.1 - 1) + 1) := by
  rw [timeDifference, h.lateTimeOn_map_eq _ hP, h.lateTimeOn_map_eq _ hP]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] [Finite κ]

namespace IsEndSystem

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Finite κ] in
/-- The integral of a function which vanishes before the ends. -/
theorem integral_eq_sum [Fintype κ] (h : IsEndSystem τ Φ) {f : M → ℝ} (hf : Integrable f T.volume)
    (h0 : ∀ x, τ x ≤ 0 → f x = 0) : ∫ x, f x ∂T.volume =
      ∑ k, ∫ p, (Φ k).pull f p ∂((volume : Measure ℝ).prod (Φ k).frame.volume) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x | 0 < τ x}) fun x hx =>
    h0 x (not_lt.1 hx), h.setIntegral_eq_sum hf]
  simp only [MetricFrame.volume_cylinder]

section Flux

variable (h : IsEndSystem τ Φ) {X : M → PiLp 2 fun _ : Fin (n + 1) => ℝ}
  (hX : (trivial T ℝ).forms.IsSmooth X) {u : M → ℝ} {C : ℝ}
  (hC : ∀ k t, 0 < (Φ k).sign * t → |∫ y, X ((Φ k).map (t, y)) 0 ∂(Φ k).frame.volume| ≤
    C * ∫ y, u ((Φ k).map (t, y)) ∂(Φ k).frame.volume)
include h hX hC

/-- **The divergence against a function of the time** is small if the flux through the slices is. -/
theorem abs_integral_mul_divergence_le (hu : Continuous u) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hc : HasCompactSupport φ) (h0 : ∀ x, τ x ≤ 0 → (trivial T ℝ).gradient φ x = 0)
    {f f' : κ → ℝ → ℝ} (hf : ∀ k, ∀ p ∈ (Φ k).map.source, φ ((Φ k).map p) = f k p.1)
    (hf' : ∀ k t, HasDerivAt (f k) (f' k t) t) :
    |∫ x, φ x * (trivial T ℝ).divergence X x ∂T.volume| ≤
      C * ∫ x, ‖(trivial T ℝ).gradient φ x‖ * u x ∂T.volume := by
  have := Fintype.ofFinite κ
  have hφ' : (trivial T ℝ).IsSmooth φ := isSmooth_trivial.2 hφ
  have hg := isSmooth_gradient hφ'
  have hgc (x : M) (hx : x ∉ tsupport φ) : (trivial T ℝ).gradient φ x = 0 :=
    gradient_eq_zero_of_notMem_tsupport hx
  have i1 : Integrable (fun x => ⟪(trivial T ℝ).gradient φ x, X x⟫) T.volume :=
    (hg.contMDiff_inner hX).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc fun x hx => by rw [hgc x hx, inner_zero_left])
  have i2 : Integrable (fun x => ‖(trivial T ℝ).gradient φ x‖ * u x) T.volume :=
    (hg.continuous_norm.mul hu).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc fun x hx => by simp [hgc x hx])
  have i3 {f : M → ℝ} (hf : Integrable f T.volume) (k : κ) :
      Integrable ((Φ k).pull f) ((volume : Measure ℝ).prod (Φ k).frame.volume) := by
    rw [← MetricFrame.volume_cylinder, ← memLp_one_iff_integrable]
    exact (Φ k).isIdentification.memLp_indicator_comp (memLp_one_iff_integrable.2 hf)
  have e1 := (trivial T ℝ).integral_inner_divergence hφ' hX (.inl hc)
  have e2 : ∫ x, φ x * (trivial T ℝ).divergence X x ∂T.volume =
      -∫ x, ⟪(trivial T ℝ).gradient φ x, X x⟫ ∂T.volume :=
    (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)).trans e1
  rw [e2, abs_neg, h.integral_eq_sum i1 fun x hx => by rw [h0 x hx, inner_zero_left],
    h.integral_eq_sum i2 fun x hx => by rw [h0 x hx, norm_zero, zero_mul], Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [integral_prod _ (i3 i1 k), integral_prod _ (i3 i2 k), ← integral_const_mul,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((i3 i2 k).integral_prod_left.const_mul C)
    (ae_of_all _ fun t => ?_)
  by_cases ht : 0 < (Φ k).sign * t
  · have hp (y : (Φ k).Slice) : (t, y) ∈ (Φ k).map.source := ((Φ k).mem_source_map _).2 ht
    have h1 (y : (Φ k).Slice) : (trivial T ℝ).gradient φ ((Φ k).map (t, y)) =
        EuclideanSpace.single 0 (f' k t) :=
      (Φ k).gradient_map (hf k) (hp y) (hφ.mdifferentiableAt (by simp)) (hf' k t)
    simp only [MetricFrame.End.pull_apply _ (hp _), h1, EuclideanSpace.inner_single_left,
      conj_trivial, PiLp.norm_single, integral_const_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hC k t ht) (norm_nonneg _)).trans_eq (mul_left_comm _ _ _)
  · have hp (y : (Φ k).Slice) : (t, y) ∉ (Φ k).map.source :=
      fun h => ht (((Φ k).mem_source_map _).1 h)
    simp [MetricFrame.End.pull, hp]

end Flux

variable {T : MetricFrame I M 4} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)
  {X : M → PiLp 2 fun _ : Fin 4 => ℝ}
  (hX : (trivial T ℝ).forms.IsSmooth X) {u : M → ℝ} (hu : ∀ x, 0 ≤ u x)
  (hd : ∀ x, (trivial T ℝ).divergence X x = u x) {C : ℝ}
  (hC : ∀ k t, 0 < (Φ k).sign * t → |∫ y, X ((Φ k).map (t, y)) 0 ∂(Φ k).frame.volume| ≤
    C * ∫ y, u ((Φ k).map (t, y)) ∂(Φ k).frame.volume)
include h hX hu hC

/-- The divergence against an exponential weight which is cut off. -/
theorem abs_integral_weight_mul_divergence_le (hC0 : 0 ≤ C) (huc : Continuous u) (p q : κ) (δ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) : |∫ x, stepCutoff n (τ x) * Real.exp (δ * timeDifference τ Φ p q x) *
      (trivial T ℝ).divergence X x ∂T.volume| ≤
        C * ∫ x, (|_root_.deriv (stepCutoff n) (τ x)| + |δ| * stepCutoff n (τ x)) *
          Real.exp (δ * timeDifference τ Φ p q x) * u x ∂T.volume := by
  set w := timeDifference τ Φ p q
  have hws : ContMDiff I 𝓘(ℝ) ∞ w :=
    (h.isNeckTime_lateTimeOn {p}).contMDiff.sub (h.isNeckTime_lateTimeOn {q}).contMDiff
  set φ : M → ℝ := fun x => stepCutoff n (τ x) * Real.exp (δ * w x)
  set σ : κ → ℝ := fun k => ({p} : Set κ).indicator 1 k - ({q} : Set κ).indicator 1 k with hσ
  have hσ1 (k : κ) : |σ k| ≤ 1 := by
    classical
    simp only [hσ, indicator_apply]
    split_ifs <;> simp
  have hφs : ContMDiff I 𝓘(ℝ) ∞ φ := ((contDiff_stepCutoff n).contMDiff.comp h.contMDiff).mul
    (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hws))
  have hφc : HasCompactSupport φ := HasCompactSupport.intro (h.isCompact_le (n + 1)) fun x hx => by
    simp [φ, stepCutoff_eq_zero (le_of_lt (not_le.1 hx))]
  have hφ0 (x : M) (hx : τ x ≤ 0) : (trivial T ℝ).gradient φ x = 0 := by
    have h4 : φ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds
        (hx.trans_lt one_pos)] with y hy
      simp [φ, w, timeDifference_eq_zero Φ p q (le_of_lt hy),
        stepCutoff_eq_one ((le_of_lt hy).trans (Nat.one_le_cast.2 hn))]
    ext i
    rw [gradient_apply, deriv_trivial, frameDeriv, h4.mfderiv_eq]
    exact frameDeriv_fun_const T.frame i (1 : ℝ) x
  have hG (k : κ) (r : ℝ) : HasDerivAt
      (fun r => stepCutoff n r * Real.exp (δ * (σ k * (lateTime (r - 1) + 1))))
      ((_root_.deriv (stepCutoff n) r + stepCutoff n r * (δ * (σ k *
        Real.smoothTransition ((r - 1) / 2)))) *
          Real.exp (δ * (σ k * (lateTime (r - 1) + 1)))) r := by
    refine ((((contDiff_stepCutoff n).differentiable (by simp) r).hasDerivAt.mul
      (((((hasDerivAt_lateTime _).comp_sub_const r 1).add_const 1).const_mul
        (σ k)).const_mul δ).exp)).congr_deriv ?_
    ring
  have hf (k : κ) (t : ℝ) := (hG k _).comp t ((hasDerivAt_id t).const_mul (Φ k).sign)
  have hφf (k : κ) (P : ℝ × (Φ k).Slice) (hP : P ∈ (Φ k).map.source) : φ ((Φ k).map P) =
      stepCutoff n ((Φ k).sign * P.1) *
        Real.exp (δ * (σ k * (lateTime ((Φ k).sign * P.1 - 1) + 1))) := by
    simp only [φ, w, h.timeDifference_map p q hP, h.apply_map k P hP, σ]
  refine (h.abs_integral_mul_divergence_le hX hC huc hφs hφc hφ0 hφf hf).trans
    (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ fun x =>
      mul_nonneg (norm_nonneg _) (hu x)) ?_ (ae_of_all _ fun x =>
        mul_le_mul_of_nonneg_right ?_ (hu x))) hC0)
  · refine ((((((contDiff_stepCutoff n).continuous_deriv (by simp)).comp
      h.contMDiff.continuous).abs.add (((contDiff_stepCutoff n).continuous.comp
        h.contMDiff.continuous).const_mul |δ|)).mul (Real.continuous_exp.comp
          (hws.continuous.const_mul δ))).mul huc).integrable_of_hasCompactSupport
            (HasCompactSupport.intro (h.isCompact_le (n + 1)) fun x hx => ?_)
    simp [stepCutoff_eq_zero (le_of_lt (not_le.1 hx)),
      deriv_stepCutoff_eq_zero fun h : τ x ∈ Icc (n : ℝ) (n + 1) => hx h.2]
  · have h4 := stepCutoff_nonneg n (τ x)
    rcases le_or_gt (τ x) 0 with hx | hx
    · rw [hφ0 x hx, norm_zero]
      positivity
    · obtain ⟨k, P, hP, rfl⟩ := h.exists_map_eq hx
      have h5 : w ((Φ k).map P) = σ k * (lateTime ((Φ k).sign * P.1 - 1) + 1) :=
        h.timeDifference_map p q hP
      rw [(Φ k).gradient_map (hφf k) hP (hφs.mdifferentiableAt (by simp)) (hf k P.1),
        PiLp.norm_single, h5, mul_one, norm_mul, norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs (Φ k).sign, (Φ k).abs_sign,
        mul_one]
      rw [h.apply_map k P hP] at h4 ⊢
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl ?_))
        (Real.exp_nonneg _)
      rw [abs_mul, abs_mul, abs_mul, mul_comm]
      refine mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ (hσ1 k)
        (abs_nonneg _) ?_)) (abs_of_nonneg h4).le (abs_nonneg _) (abs_nonneg _)
      exact (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le
        (Real.smoothTransition.le_one _)

include hd

/-- **A divergence which is not negative vanishes** if the flux through the slices is small and the
divergence is integrable for a weight of small slope. -/
theorem eq_zero_of_divergence_eq {p q : κ} {δ : ℝ} (hδ : |δ| * C < 1)
    (hi : Integrable (fun x => Real.exp (δ * timeDifference τ Φ p q x) * u x) T.volume) :
    u = 0 := by
  wlog hC0 : 0 ≤ C generalizing C
  · refine this (C := 0) (fun k t ht => (hC k t ht).trans ?_) (by simp) le_rfl
    exact mul_le_mul_of_nonneg_right (not_le.1 hC0).le (integral_nonneg fun y => hu _)
  have huc : Continuous u := by
    have h1 := (trivial T ℝ).isParallel_traceForm.isSmooth (isSmooth_gradient hX)
    refine (isSmooth_trivial.1 h1).continuous.congr fun x => ?_
    rw [traceForm_apply, ← hd x]
    rfl
  set w := timeDifference τ Φ p q
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_stepCutoff
  have hτm : Measurable τ := h.contMDiff.continuous.measurable
  set g : M → ℝ := fun x => Real.exp (δ * w x) * u x
  have hg0 (x : M) : 0 ≤ g x := mul_nonneg (Real.exp_nonneg _) (hu x)
  have h1 := tendsto_integral_stepCutoff_mul hτm hi
  have h2 := tendsto_setIntegral_shell hτm hi
  have h3 (n : ℕ) (hn : 1 ≤ n) : ∫ x, stepCutoff n (τ x) * g x ∂T.volume ≤
      C * (|δ| * ∫ x, stepCutoff n (τ x) * g x ∂T.volume +
        D * ∫ x in {x | τ x ∈ Icc (n : ℝ) (n + 1)}, |g x| ∂T.volume) := by
    have e3 (x : M) : (|_root_.deriv (stepCutoff n) (τ x)| + |δ| * stepCutoff n (τ x)) *
        Real.exp (δ * w x) * u x ≤ |δ| * (stepCutoff n (τ x) * g x) +
          (τ ⁻¹' Icc (n : ℝ) (n + 1)).indicator (fun x => D * |g x|) x := by
      rw [mul_assoc, add_mul, add_comm, mul_assoc]
      refine add_le_add le_rfl ?_
      by_cases hx : τ x ∈ Icc (n : ℝ) (n + 1)
      · rw [indicator_of_mem (mem_preimage.2 hx), abs_of_nonneg (hg0 x)]
        exact mul_le_mul_of_nonneg_right (hD _ _) (hg0 x)
      · rw [indicator_of_notMem (mt mem_preimage.1 hx), deriv_stepCutoff_eq_zero hx, abs_zero,
          zero_mul]
    have hS : MeasurableSet (τ ⁻¹' Icc (n : ℝ) (n + 1)) := hτm measurableSet_Icc
    have i1 : Integrable (fun x => stepCutoff n (τ x) * g x) T.volume := hi.norm.mono'
      (((contDiff_stepCutoff n).continuous.measurable.comp hτm).aestronglyMeasurable.mul
        hi.aestronglyMeasurable) (ae_of_all _ fun x => (norm_mul _ _).trans_le
          (mul_le_of_le_one_left (norm_nonneg _) (abs_stepCutoff_le_one _ _)))
    have i2 := (hi.abs.const_mul D).indicator hS
    have e1 := h.abs_integral_weight_mul_divergence_le hX hu hC hC0 huc p q δ hn
    simp only [hd, mul_assoc] at e1
    refine (le_abs_self _).trans (e1.trans (mul_le_mul_of_nonneg_left
      ((integral_mono_of_nonneg (ae_of_all _ fun x => ?_) ((i1.const_mul |δ|).add i2)
        (ae_of_all _ fun x => ?_)).trans_eq ?_) hC0))
    · have := stepCutoff_nonneg n (τ x)
      have := hu x
      positivity
    · exact (mul_assoc _ _ _).ge.trans (e3 x)
    · rw [integral_add' (i1.const_mul _) i2, integral_const_mul, integral_indicator hS,
        integral_const_mul]
      rfl
  have h4 := le_of_tendsto_of_tendsto h1 (((h1.const_mul |δ|).add (h2.const_mul D)).const_mul C)
    ((eventually_ge_atTop 1).mono h3)
  have h5 : ∫ x, g x ∂T.volume = 0 := by
    refine le_antisymm ?_ (integral_nonneg hg0)
    nlinarith
  have h6 := (Continuous.ae_eq_iff_eq T.volume ?_ continuous_const).1
    ((integral_eq_zero_iff_of_nonneg hg0 hi).1 h5)
  · exact funext fun x => (mul_eq_zero.1 (congrFun h6 x)).resolve_left (Real.exp_ne_zero _)
  · exact (Real.continuous_exp.comp (((h.isNeckTime_lateTimeOn {p}).contMDiff.continuous.sub
      (h.isNeckTime_lateTimeOn {q}).contMDiff.continuous).const_mul δ)).mul huc

end IsEndSystem

end FurtherProofs.InstantonKnot
