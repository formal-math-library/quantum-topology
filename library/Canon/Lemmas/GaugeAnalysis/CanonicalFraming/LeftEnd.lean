/-
Solutions of a scalar end equation on a left half cylinder.
-/
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.LeftMode
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.LeftMode.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The left end

A solution of `∂ₛ + i ∂ₜ + σ` on `s < a` of subexponential growth is the solution of the least
admitted degree times a holomorphic function of `exp (2π (s + i t))` on a disc.

## Main result

* `GaugeAnalysis.exists_disc_of_left`.
-/

open scoped ContDiff Topology
open Set Filter FarFloer.Taubes

noncomputable section

namespace GaugeAnalysis

/-- The level of the left end is at most one step past the exponent. -/
theorem leftDegree_spec (σ : ℝ → ℝ) :
    0 ≤ 2 * Real.pi * leftDegree σ - mean σ ∧
      2 * Real.pi * leftDegree σ - mean σ < 2 * Real.pi := by
  have h1 : mean σ / (2 * Real.pi) ≤ leftDegree σ := Int.le_ceil _
  have h2 : (leftDegree σ : ℝ) < mean σ / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
  rw [div_le_iff₀ Real.two_pi_pos] at h1
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ Real.two_pi_pos] at h2
  exact ⟨by linarith, by linarith⟩

/-- A periodic function of the cylinder is a function of the coordinate. -/
theorem exists_comp_discPoint {v : CylinderField} {a : ℝ} (hv : IsPeriodicField v)
    (h : ∀ s < a, ∀ t, dbarField v s t = 0) :
    ∃ h₀ : ℂ → ℂ, DifferentiableOn ℂ h₀ (Metric.ball 0 (Real.exp (2 * Real.pi * a)) \ {0}) ∧
      ∀ s t, h₀ (discPoint s t) = v s t := by
  let V : ℂ → ℂ := fun w => v (w.re / (2 * Real.pi)) (w.im / (2 * Real.pi))
  have hper : ∀ w (n : ℤ), V (w + n * (2 * Real.pi * Complex.I)) = V w := fun w n => by
    simp only [V, Complex.add_re, Complex.add_im]
    have e1 : ((n : ℂ) * (2 * Real.pi * Complex.I)).re = 0 := by simp
    have e2 : ((n : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * n := by simp; ring
    rw [e1, e2, add_zero, add_div, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    simpa using (hv.periodic _).int_mul n (w.im / (2 * Real.pi))
  have hexp : ∀ w w', Complex.exp w = Complex.exp w' → V w = V w' := fun w w' e => by
    obtain ⟨n, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    exact hper w' n
  have hV : ∀ w : ℂ, w.re < 2 * Real.pi * a → DifferentiableAt ℂ V w := fun w hw => by
    set s := w.re / (2 * Real.pi) with hs
    set t := w.im / (2 * Real.pi) with ht
    have hsa : s < a := by rw [hs, div_lt_iff₀ Real.two_pi_pos]; linarith
    have hfd := (hv.smooth.differentiable (by simp) (s, t)).hasFDerivAt
    set L := fderiv ℝ (fun q : ℝ × ℝ => v q.1 q.2) (s, t)
    let P : ℂ →L[ℝ] ℝ × ℝ := ((2 * Real.pi)⁻¹ • Complex.reCLM).prod ((2 * Real.pi)⁻¹ • Complex.imCLM)
    have hP : ∀ z : ℂ, P z = (z.re / (2 * Real.pi), z.im / (2 * Real.pi)) := fun z => by
      simp [P, div_eq_inv_mul]
    have hVd : HasFDerivAt V (L.comp P) w := by
      have := (hfd.congr_fderiv rfl : HasFDerivAt _ L (s, t))
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => v q.1 q.2) L (P w) := by rwa [hP]
      refine (h2.comp w P.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      simp [V, hP]
    have hI : L (0, 1) = Complex.I * L (1, 0) := by
      have e := h s hsa t
      simp only [dbarField, timeDerivative, circleDerivative, (hv.hasDerivAt_fst s t).deriv,
        (hv.hasDerivAt_snd s t).deriv] at e
      linear_combination -Complex.I * e + L (0, 1) * Complex.I_mul_I
    refine (hasFDerivAt_of_restrictScalars (𝕜 := ℝ)
      (f' := ((2 * Real.pi : ℝ)⁻¹ • L (1, 0) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) hVd ?_).differentiableAt
    refine ContinuousLinearMap.ext fun z => ?_
    have hz : P z = (z.re / (2 * Real.pi)) • ((1 : ℝ), (0 : ℝ)) +
        (z.im / (2 * Real.pi)) • ((0 : ℝ), (1 : ℝ)) := by rw [hP]; simp
    rw [ContinuousLinearMap.comp_apply, hz, map_add, map_smul, map_smul, hI]
    simp only [ContinuousLinearMap.coe_restrictScalars', smul_apply,
      one_apply_eq_self, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im z]
    push_cast
    ring
  refine ⟨fun z => V (Complex.log z), fun z₀ hz₀ => ?_, fun s t => ?_⟩
  · obtain ⟨hb, h0⟩ := hz₀
    rw [Set.mem_singleton_iff] at h0
    refine DifferentiableAt.differentiableWithinAt ?_
    have hre : (Complex.log z₀).re < 2 * Real.pi * a := by
      rw [Complex.log_re, Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)]
      simpa using hb
    have hslit : z₀ / z₀ ∈ Complex.slitPlane := by rw [div_self h0]; exact Complex.one_mem_slitPlane
    have hd : DifferentiableAt ℂ (fun z => Complex.log (z / z₀) + Complex.log z₀) z₀ :=
      ((differentiableAt_id.div_const z₀).clog hslit).add_const _
    have hcomp : DifferentiableAt ℂ (fun z => V (Complex.log (z / z₀) + Complex.log z₀)) z₀ :=
      (hV _ (by simpa [h0] using hre)).comp z₀ hd
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds h0] with z hz
    refine hexp _ _ ?_
    rw [Complex.exp_add, Complex.exp_log hz, Complex.exp_log (div_ne_zero hz h0),
      Complex.exp_log h0, div_mul_cancel₀ _ h0]
  · have e : V ((2 * Real.pi : ℝ) * ((s : ℂ) + (t : ℂ) * Complex.I)) = v s t := by
      simp [V, Real.pi_ne_zero]
    rw [← e]
    refine hexp _ _ ?_
    rw [Complex.exp_log (discPoint_ne_zero s t), discPoint_eq_exp]

/-- A solution on a left half cylinder of subexponential growth. -/
theorem exists_disc_of_left {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hp : Function.Periodic σ 1)
    {u : CylinderField} (hu : IsPeriodicField u) {a : ℝ}
    (hD : ∀ s < a, ∀ t, dbarField u s t + σ t * u s t = 0)
    (hg : ∀ η > 0, ∃ C : ℝ, ∀ s < a, ∀ t, ‖u s t‖ ≤ C * Real.exp (-η * s)) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball 0 (Real.exp (2 * Real.pi * a))) ∧
      ∀ s < a, ∀ t, u s t = leftMode σ (leftDegree σ) s t * h (discPoint s t) := by
  set n := leftDegree σ
  have hL := isPeriodicField_leftMode hσ hp n
  let v : CylinderField := fun s t => u s t * (leftMode σ n s t)⁻¹
  have hv : IsPeriodicField v :=
    ⟨hu.smooth.mul (hL.smooth.inv fun q => leftMode_ne_zero σ n q.1 q.2),
      fun s t => by simp only [v, hu.periodic s t, hL.periodic s t]⟩
  have hv0 : ∀ s < a, ∀ t, dbarField v s t = 0 := fun s hs t => by
    have hne := leftMode_ne_zero σ n s t
    have d1 := (hasDerivAt_leftMode_fst σ n s t).differentiableAt
    have d2 := (hasDerivAt_leftMode_snd hσ.continuous n s t).differentiableAt
    rw [dbarField_mul (hu.hasDerivAt_fst s t).differentiableAt
      (hu.hasDerivAt_snd s t).differentiableAt (g := fun s t => (leftMode σ n s t)⁻¹)
      (d1.inv hne) (d2.inv hne), dbarField_inv hne d1 d2, dbarField_leftMode hσ.continuous,
      show dbarField u s t = -(σ t * u s t) from eq_neg_of_add_eq_zero_left (hD s hs t)]
    field_simp
    ring
  obtain ⟨h₀, hd, he⟩ := exists_comp_discPoint hv hv0
  obtain ⟨hn0, hn1⟩ := leftDegree_spec σ
  set e := 2 * Real.pi * (n : ℝ) - mean σ with hedef
  have hb : Metric.ball (0 : ℂ) (Real.exp (2 * Real.pi * a)) ∈ 𝓝 (0 : ℂ) :=
    Metric.ball_mem_nhds _ (Real.exp_pos _)
  set η := (2 * Real.pi - e) / 2 with hηdef
  have hη : 0 < η := by linarith
  obtain ⟨C, hC⟩ := hg η hη
  have hlim : Tendsto (fun z : ℂ => h₀ z * z) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun z : ℂ =>
      C * Real.exp ((2 * Real.pi - η - e) * (Real.log ‖z‖ / (2 * Real.pi)))) ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with z hz (h0 : z ≠ 0)
      have hz' : z = discPoint (Real.log ‖z‖ / (2 * Real.pi)) (Complex.arg z / (2 * Real.pi)) := by
        rw [discPoint_eq_exp]
        conv_lhs => rw [← Complex.exp_log h0]
        congr 1
        rw [← Complex.re_add_im (Complex.log z), Complex.log_re, Complex.log_im]
        push_cast
        field_simp
      have hsa : Real.log ‖z‖ / (2 * Real.pi) < a := by
        rw [div_lt_iff₀ Real.two_pi_pos, Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0), mul_comm a]
        simpa using hz
      generalize hs : Real.log ‖z‖ / (2 * Real.pi) = s at hz' hsa ⊢
      generalize Complex.arg z / (2 * Real.pi) = t at hz'
      rw [hz', he, norm_mul, norm_discPoint]
      simp only [v, norm_mul, norm_inv, norm_leftMode, ← Real.exp_neg]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC s hsa t)
        (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    · have h1 : Tendsto (fun z : ℂ => Real.log ‖z‖ / (2 * Real.pi)) (𝓝[≠] 0) atBot :=
        (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).atBot_div_const
          Real.two_pi_pos
      simpa using (Real.tendsto_exp_atBot.comp
        (h1.const_mul_atBot (show 0 < 2 * Real.pi - η - e by linarith))).const_mul C
  have ho : (fun z => h₀ z - h₀ 0) =o[𝓝[≠] (0 : ℂ)] fun z => (z - 0)⁻¹ := by
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz h
      exact absurd (inv_eq_zero.1 h) (by simpa using hz)
    · have h2 : Tendsto (fun z : ℂ => h₀ 0 * z) (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((Filter.tendsto_id (x := 𝓝 (0 : ℂ))).const_mul (h₀ 0)).mono_left
          (nhdsWithin_le_nhds (s := {0}ᶜ))
      refine (by simpa using hlim.sub h2 : Tendsto _ _ (𝓝 (0 : ℂ))).congr fun z => ?_
      simp only [sub_zero, div_inv_eq_mul, sub_mul]
  refine ⟨_, Complex.differentiableOn_update_limUnder_of_isLittleO hb hd ho, fun s hs t => ?_⟩
  rw [Function.update_of_ne (discPoint_ne_zero s t), he]
  simp only [v]
  rw [mul_left_comm, mul_inv_cancel₀ (leftMode_ne_zero σ n s t), mul_one]

end GaugeAnalysis

end
