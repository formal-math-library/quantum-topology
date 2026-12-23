/-
The limits of gauge transformations which depend on the time.
-/
import Canon.Lemmas.Gauge.Patching.Bootstrap
import Canon.Lemmas.InstantonFloer.TangentField
import Canon.Lemmas.FurtherNotions.MovingGauge.Covariance
import Canon.Lemmas.FurtherProofs.SingularForms.SphereMap
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Limits of gauge transformations

Let a path of gauge transformations carry a smooth connection over an open part of the sphere to
connections which converge exponentially fast, with a component along the line that decays.  Then it
has a smooth limit, which carries the connection to the limit.

## Main results

* `FurtherNotions.MovingGauge.IsGaugePath.exists_limit`: the limit.
-/

open scoped Quaternion Topology ContDiff RealInnerProductSpace
open Filter Metric SingularInstanton

noncomputable section

namespace FurtherNotions.MovingGauge

variable {U V : Set ℍ[ℝ]} {G : Gram} {h : ℝ → ℍ[ℝ] → ℍ[ℝ]} {β α : Form}

/-- The linear map at the point `y` with the values `q` on the frame which is zero on the ray. -/
private def frameMap (y : ℍ[ℝ]) (q : Fin 3 → ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ∑ a, (‖y‖⁻¹ • innerSL ℝ (‖y‖⁻¹ • y * imUnit a)).smulRight (q a)

private theorem frameMap_apply {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (q : Fin 3 → ℍ[ℝ]) (a : Fin 3) :
    frameMap x q (x * imUnit a) = q a := by
  have h1 (b : Fin 3) : ⟪x * imUnit b, x * imUnit a⟫ = Pi.single (M := fun _ => ℝ) b 1 a := by
    rw [← inner_sum_smul_mul_imUnit hx (Pi.single b 1) a]
    simp [Pi.single_apply]
  simp [frameMap, hx, h1, Pi.single_apply]

/-- The derivative of a function of the sphere which is extended along rays. -/
private theorem hasFDerivAt_radial (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {f : ℍ[ℝ] → ℍ[ℝ]}
    (hf : SmoothOn f V) {y : ℍ[ℝ]} (hy : ‖y‖⁻¹ • y ∈ V) :
    HasFDerivAt (fun z => f (‖z‖⁻¹ • z)) (frameMap y fun a => frameDeriv a f (‖y‖⁻¹ • y)) y := by
  set x := ‖y‖⁻¹ • y with hx
  set F : ℍ[ℝ] → ℍ[ℝ] := fun z => f (‖z‖⁻¹ • z) with hF
  have hx1 : ‖x‖ = 1 := GaugeAnalysis.InstantonChain.norm_eq_one hV hy
  have hy0 : 0 < ‖y‖ := by
    rw [norm_pos_iff]
    rintro rfl
    simp [x] at hx1
  have hd : HasFDerivAt F (fderiv ℝ F x) x :=
    (GaugeAnalysis.InstantonChain.differentiableAt_radial hU hV hf hy).hasFDerivAt
  have hs {c : ℝ} (hc : 0 < c) (z : ℍ[ℝ]) : F (c • z) = F z := by
    have h1 : ‖c • z‖⁻¹ • c • z = ‖z‖⁻¹ • z := by
      rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul, mul_right_comm,
        inv_mul_cancel₀ hc.ne', one_mul]
    simp only [hF, h1]
  have h1 : HasFDerivAt F ((fderiv ℝ F x).comp (‖y‖⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ])) y := by
    exact (HasFDerivAt.comp (g := F) y hd (‖y‖⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).hasFDerivAt)
      |>.congr_of_eventuallyEq (.of_forall fun z => (hs (inv_pos.2 hy0) z).symm)
  have h2 (a : Fin 3) : fderiv ℝ F x (x * imUnit a) = frameDeriv a f x := by
    rw [← frameDeriv_eq_of_hasFDerivAt a hd, frameDeriv_radial a f hx1]
  have h3 : fderiv ℝ F x x = 0 := by
    have h4 : HasDerivAt (fun s : ℝ => F (s • x)) (fderiv ℝ F x x) 1 := by
      have h5 := HasFDerivAt.comp_hasDerivAt (1 : ℝ) (f := fun s : ℝ => s • x) (l := F)
        (by rwa [one_smul]) ((hasDerivAt_id (1 : ℝ)).smul_const x)
      simpa using! h5
    refine h4.unique ((hasDerivAt_const (1 : ℝ) (F x)).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds one_pos] with s hs' using hs hs' x
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have h4 : ⟪x, v - ⟪x, v⟫ • x⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx1]
    ring
  have h5 := sum_inner_smul_mul_imUnit hx1 h4
  have h6 : fderiv ℝ F x (v - ⟪x, v⟫ • x) = fderiv ℝ F x v := by
    rw [map_sub, map_smul, h3, smul_zero, sub_zero]
  have h7 (a : Fin 3) : ⟪v - ⟪x, v⟫ • x, x * imUnit a⟫ = ⟪x * imUnit a, v⟫ := by
    rw [inner_sub_left, inner_smul_left, FurtherProofs.InstantonKnot.inner_mul_imUnit, mul_zero,
      sub_zero, real_inner_comm]
  rw [← h5, map_sum] at h6
  simp only [h7, map_smul, h2] at h6
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, map_smul,
    ContinuousLinearMap.id_apply, ← h6, frameMap, _root_.sum_apply, ← hx,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Finset.smul_sum, smul_assoc]

/-- Families with a continuous bound that tends to zero converge locally uniformly. -/
private theorem tendstoLocallyUniformlyOn_of_norm_le {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] {s : Set E} {f : ℝ → E → F} {g : E → F} {m : E → ℝ} {b : ℝ → ℝ}
    (hm : ContinuousOn m s) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ t in atTop, ∀ y ∈ s, ‖f t y - g y‖ ≤ m y * b t) :
    TendstoLocallyUniformlyOn f g atTop s := by
  refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε y hy => ?_
  refine ⟨{z | |m z| < |m y| + 1} ∩ s, Filter.inter_mem ?_ self_mem_nhdsWithin, ?_⟩
  · exact (hm.abs y hy) (Iio_mem_nhds (lt_add_one _))
  · have h1 : Tendsto (fun t => (|m y| + 1) * |b t|) atTop (𝓝 0) := by
      simpa using (hb.abs.const_mul (|m y| + 1))
    filter_upwards [h, h1.eventually_lt_const hε] with t h2 h3 z hz
    rw [dist_comm, dist_eq_norm]
    refine ((h2 z hz.2).trans ((le_abs_self _).trans ?_)).trans_lt h3
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hz.1.le (abs_nonneg _)

/-- A curve whose derivative decays converges. -/
private theorem exists_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {C δ T : ℝ} (hδ : 0 < δ) (hf : Differentiable ℝ f)
    (h : ∀ t ≥ T, ‖deriv f t‖ ≤ C * Real.exp (-δ * t)) :
    ∃ l, ∀ t ≥ T, ‖f t - l‖ ≤ C / δ * Real.exp (-δ * t) := by
  have hC : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (h T le_rfl)
    exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)
  have h1 {s t : ℝ} (hs : T ≤ s) (ht : s ≤ t) : ‖f t - f s‖ ≤ C / δ * Real.exp (-δ * s) := by
    have h2 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => f t - f s)
      (f' := deriv f) (a := s) (b := t) (B := fun t => C / δ * (Real.exp (-δ * s) -
        Real.exp (-δ * t))) (B' := fun t => C * Real.exp (-δ * t))
      (hf.continuous.sub continuous_const).continuousOn
      (fun r _ => ((hf r).hasDerivAt.sub_const _).hasDerivWithinAt) (by simp)
      (fun r => by
        have h3 := ((((hasDerivAt_id r).const_mul (-δ)).exp).const_sub
          (Real.exp (-δ * s))).const_mul (C / δ)
        refine h3.congr_deriv ?_
        simp only [id_eq]
        field_simp) (fun r hr => h r (hs.trans hr.1)) ⟨ht, le_rfl⟩
    refine h2.trans ?_
    have h3 : 0 ≤ C / δ := by positivity
    nlinarith [mul_nonneg h3 (Real.exp_pos (-δ * t)).le]
  have h2 : Tendsto (fun t => C / δ * Real.exp (-δ * t)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun t : ℝ => -δ * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ)
    simpa using (Real.tendsto_exp_atBot.comp h3).const_mul (C / δ)
  have h3 : CauchySeq f := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN, hN'⟩ := ((h2.eventually_lt_const hε).and (eventually_ge_atTop T)).exists
    exact ⟨N, fun n hn => (dist_eq_norm (f n) (f N)).trans_lt ((h1 hN' hn).trans_lt hN)⟩
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete h3
  refine ⟨l, fun t ht => ?_⟩
  refine le_of_tendsto (hl.const_sub (f t)).norm ?_
  filter_upwards [eventually_ge_atTop t] with r hr
  rw [norm_sub_rev]
  exact h1 ht hr

private theorem norm_frameMap_sub_le {y : ℍ[ℝ]} (hy : y ≠ 0) (q q' : Fin 3 → ℍ[ℝ]) :
    ‖frameMap y q - frameMap y q'‖ ≤ ‖y‖⁻¹ * ∑ a, ‖q a - q' a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 : (frameMap y q - frameMap y q') v =
      ∑ a, (‖y‖⁻¹ * ⟪‖y‖⁻¹ • y * imUnit a, v⟫) • (q a - q' a) := by
    simp only [frameMap, _root_.sub_apply, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
      _root_.smul_apply, innerSL_apply_apply, smul_sub, Finset.sum_sub_distrib, smul_eq_mul]
  rw [h1, mul_right_comm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, norm_mul, norm_inv, norm_norm]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (norm_nonneg _)
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [norm_mul, norm_inv_norm_smul hy, norm_imUnit, one_mul, one_mul]

/-- **The limit** of a path of gauge transformations which carry a smooth connection to connections
that converge to a smooth one. -/
theorem IsGaugePath.exists_limit (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    (hh : IsGaugePath (fun _ => V) h) (hβ : ∀ a, SmoothOn (β a) V) (hα : ∀ a, SmoothOn (α a) V)
    {m : Fin 3 → ℍ[ℝ] → ℝ} (hm : ∀ a, ContinuousOn (m a) V) {C δ T : ℝ} (hδ : 0 < δ)
    (h1 : ∀ t ≥ T, ∀ x ∈ V, ‖deriv (fun s => h s x) t‖ ≤ C * Real.exp (-δ * t))
    (h2 : ∀ t ≥ T, ∀ x ∈ V, ∀ a,
      ‖gaugeTransform (h t) β a x - α a x‖ ≤ m a x * Real.exp (-δ * t)) :
    ∃ l, IsGaugePath (fun _ => V) (fun _ => l) ∧ (∀ x, Tendsto (fun t => h t x) atTop (𝓝 (l x))) ∧
      ∀ a, ∀ x ∈ V, α a x = gaugeTransform l β a x := by
  have hb : Tendsto (fun t => Real.exp (-δ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))
  have h3 (x : ℍ[ℝ]) : ∃ l, ∀ t ≥ T, ‖h t x - l‖ ≤ |C| / δ * Real.exp (-δ * t) := by
    by_cases hx : x ∈ V
    · refine MovingGauge.exists_limit hδ (fun t => ?_) fun t ht => (h1 t ht x hx).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
      exact (differentiableAt_time_frame (W := fun _ => V) (isOpen_cone hU hV)
        (fun _ _ hx => GaugeAnalysis.InstantonChain.norm_eq_one hV hx) hh.contDiffOn hx).1
    · refine ⟨1, fun t _ => ?_⟩
      rw [hh.eq_one t hx, sub_self, norm_zero]
      positivity
  choose l hl using h3
  have h4 (x : ℍ[ℝ]) : Tendsto (fun t => h t x) atTop (𝓝 (l x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun t => norm_nonneg _)
      ((eventually_ge_atTop T).mono fun t ht => hl x t ht) ?_)
    simpa using hb.const_mul (|C| / δ)
  have h5 (x : ℍ[ℝ]) : ‖l x‖ = 1 :=
    tendsto_nhds_unique (h4 x).norm (by simp [hh.norm_eq_one])
  have h6 (t : ℝ) (a : Fin 3) (x : ℍ[ℝ]) :
      frameDeriv a (h t) x = h t x * gaugeTransform (h t) β a x - β a x * h t x := by
    have h7 : h t x ≠ 0 := fun h0 => by simpa [h0] using hh.norm_eq_one t x
    rw [gaugeTransform, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h7, one_mul,
      mul_inv_cancel_left₀ h7, add_sub_cancel_left]
  set Q : ℍ[ℝ] → Fin 3 → ℍ[ℝ] := fun x a => l x * α a x - β a x * l x with hQ
  have h7 : ∀ t ≥ T, ∀ x ∈ V, ∀ a, ‖frameDeriv a (h t) x - Q x a‖ ≤
      (m a x + (‖α a x‖ + ‖β a x‖) * (|C| / δ)) * Real.exp (-δ * t) := by
    intro t ht x hx a
    have e : frameDeriv a (h t) x - Q x a = h t x * (gaugeTransform (h t) β a x - α a x) +
        ((h t x - l x) * α a x - β a x * (h t x - l x)) := by
      rw [h6, hQ]
      noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add_right (norm_sub_le _ _) _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, hh.norm_eq_one, one_mul]
    have h8 := hl x t ht
    have h9 := mul_le_mul_of_nonneg_left h8 (norm_nonneg (α a x))
    have h10 := mul_le_mul_of_nonneg_left h8 (norm_nonneg (β a x))
    linarith [h2 t ht x hx a]
  have hne {y : ℍ[ℝ]} (hy : ‖y‖⁻¹ • y ∈ V) : y ≠ 0 := fun h0 => by
    have := GaugeAnalysis.InstantonChain.norm_eq_one hV hy
    simp [h0] at this
  have hc : ContinuousOn (fun y : ℍ[ℝ] => ‖y‖⁻¹ • y) {y | ‖y‖⁻¹ • y ∈ V} := fun y hy =>
    (contDiffAt_inv_norm_smul (hne hy)).continuousAt.continuousWithinAt
  have ho : IsOpen {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ V} :=
    (isOpen_cone hU hV).preimage (by fun_prop : Continuous fun y : ℍ[ℝ] => ((0 : ℝ), y))
  have hs {f : ℍ[ℝ] → ℍ[ℝ]} (hf : SmoothOn f V) :
      ContinuousOn (fun y => f (‖y‖⁻¹ • y)) {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ V} := ContDiffOn.continuousOn hf
  have h8 : TendstoLocallyUniformlyOn
      (fun t y => frameMap y fun a => frameDeriv a (h t) (‖y‖⁻¹ • y))
      (fun y => frameMap y (Q (‖y‖⁻¹ • y))) atTop {y | ‖y‖⁻¹ • y ∈ V} := by
    refine tendstoLocallyUniformlyOn_of_norm_le (F := ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (m := fun y => ‖y‖⁻¹ * ∑ a, (m a (‖y‖⁻¹ • y) +
        (‖α a (‖y‖⁻¹ • y)‖ + ‖β a (‖y‖⁻¹ • y)‖) * (|C| / δ))) ?_ hb ?_
    · refine (continuous_norm.continuousOn.inv₀ fun y hy => norm_ne_zero_iff.2 (hne hy)).mul
        (continuousOn_finsetSum _ fun a _ => ?_)
      exact ((hm a).comp hc fun _ hy => hy).add
        ((((hs (hα a)).norm.add (hs (hβ a)).norm)).mul continuousOn_const)
    · filter_upwards [eventually_ge_atTop T] with t ht y hy
      refine (norm_frameMap_sub_le (hne hy) _ _).trans ?_
      rw [mul_assoc, Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h7 t ht _ hy a) (by positivity)
  have h9 {y : ℍ[ℝ]} (hy : ‖y‖⁻¹ • y ∈ V) :
      HasFDerivAt (fun y => l (‖y‖⁻¹ • y)) (frameMap y (Q (‖y‖⁻¹ • y))) y :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn ho h8
      (fun t z hz => hasFDerivAt_radial hU hV (hh.mem_gaugeGroup t).1 hz) (fun z _ => h4 _) hy
  have h10 : SmoothOn l V := by
    refine SmoothConvergence.contDiffOn_of_fderiv_eq ho (F := ℍ[ℝ])
      (P := Fin 3 → (ℍ[ℝ] →L[ℝ] ℝ) × ℍ[ℝ] × ℍ[ℝ])
      (Φ := fun p => ∑ a, (p.2 a).1.smulRight (p.1 * (p.2 a).2.1 - (p.2 a).2.2 * p.1))
      (p := fun y a => (‖y‖⁻¹ • innerSL ℝ (‖y‖⁻¹ • y * imUnit a), α a (‖y‖⁻¹ • y),
        β a (‖y‖⁻¹ • y))) ?_ ?_ fun y hy => h9 hy
    · refine ContDiff.sum fun a _ => ContDiff.smulRight ?_ ?_ <;> fun_prop
    · have hr : ContDiffOn ℝ ∞ (fun y : ℍ[ℝ] => ‖y‖⁻¹ • y) {y | ‖y‖⁻¹ • y ∈ V} := fun y hy =>
        (contDiffAt_inv_norm_smul (hne hy)).contDiffWithinAt
      refine contDiffOn_pi.2 fun a => ContDiffOn.prodMk ?_ ((hα a).prodMk (hβ a))
      refine contDiffOn_clm_apply.2 fun v => ?_
      simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul]
      exact ContDiffOn.mul (fun y hy => ((contDiffAt_norm ℝ (hne hy)).inv
        (norm_ne_zero_iff.2 (hne hy))).contDiffWithinAt) ((hr.mul contDiffOn_const).inner ℝ
          contDiffOn_const)
  have h11 : IsGaugePath (fun _ => V) fun _ => l :=
    ⟨ContDiffOn.comp (g := fun y : ℍ[ℝ] => l (‖y‖⁻¹ • y)) h10 contDiffOn_snd fun _ hp => hp,
      fun _ => h5, fun _ x hx => tendsto_nhds_unique (h4 x) (by simp [hh.eq_one _ hx])⟩
  refine ⟨l, h11, h4, fun a x hx => ?_⟩
  have hx1 := GaugeAnalysis.InstantonChain.norm_eq_one hV hx
  have hx2 : ‖x‖⁻¹ • x = x := by rw [hx1, inv_one, one_smul]
  have h12 := frameDeriv_eq_of_hasFDerivAt a (h9 (hx2.symm ▸ hx))
  rw [frameDeriv_radial a l hx1, frameMap_apply hx1, hx2] at h12
  have h13 : l x ≠ 0 := fun h0 => by simpa [h0] using h5 x
  rw [gaugeTransform, h12, hQ, mul_sub, inv_mul_cancel_left₀ h13]
  noncomm_ring

end FurtherNotions.MovingGauge
