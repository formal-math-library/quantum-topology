import Canon.Lemmas.AndersenKashaev.Parameter

/-!
# Laplace transforms of functions on the line

The Laplace transform of a function on the line, with the variable scaled by a number `Q > 0`, is
holomorphic and bounded between two points at which it converges absolutely.

## Main definitions

* `FurtherProofs.CassonInequality.laplace`

## Main results

* `FurtherProofs.CassonInequality.differentiableAt_laplace`
-/

noncomputable section

open Complex Filter MeasureTheory
open scoped Topology

namespace FurtherProofs.CassonInequality

/-- The Laplace transform of `f` with the scale `Q`. -/
def laplace (f : ℝ → ℂ) (Q : ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ, f x * exp (-(x * s * Q))

/-- The integrand of the Laplace transform at `s` is integrable. -/
def LaplaceIntegrable (f : ℝ → ℂ) (Q s : ℝ) : Prop :=
  Integrable fun x : ℝ => f x * exp (-(x * s * Q))

variable {f : ℝ → ℂ} {Q u v : ℝ}

/-- Between two points of convergence the integrand is dominated. -/
theorem norm_mul_exp_le (hQ : 0 < Q) {s : ℂ} (h1 : u ≤ s.re) (h2 : s.re ≤ v) (x : ℝ) :
    ‖f x * exp (-(x * s * Q))‖ ≤ ‖f x * exp (-(x * u * Q))‖ + ‖f x * exp (-(x * v * Q))‖ := by
  have h : ∀ w : ℂ, ‖f x * exp (-(x * w * Q))‖ = ‖f x‖ * Real.exp (-(x * w.re * Q)) := fun w => by
    rw [norm_mul, norm_exp]
    congr 2
    simp
  rw [h, h, h, ← mul_add, ofReal_re, ofReal_re]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases le_total 0 x with hx | hx
  · refine (Real.exp_le_exp.2 ?_).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hx) hQ.le)
  · refine (Real.exp_le_exp.2 ?_).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left h2 hx) hQ.le)

/-- The integrand is measurable everywhere if it is integrable at one point. -/
theorem LaplaceIntegrable.aestronglyMeasurable (hu : LaplaceIntegrable f Q u) (s : ℂ) :
    AEStronglyMeasurable (fun x : ℝ => f x * exp (-(x * s * Q))) := by
  have h := (Integrable.aestronglyMeasurable hu).mul (g := fun x : ℝ => exp (x * (u - s) * Q))
    (Continuous.aestronglyMeasurable (by fun_prop))
  refine h.congr (.of_forall fun x => ?_)
  simp only [Pi.mul_apply, mul_assoc (f x), ← exp_add]
  ring_nf

/-- The Laplace transform is bounded between two points of convergence. -/
theorem exists_norm_laplace_le (hQ : 0 < Q) (hu : LaplaceIntegrable f Q u)
    (hv : LaplaceIntegrable f Q v) : ∃ K : ℝ, ∀ s : ℂ, u ≤ s.re → s.re ≤ v → ‖laplace f Q s‖ ≤ K :=
  ⟨_, fun _ h1 h2 => norm_integral_le_of_norm_le (Integrable.add hu.norm hv.norm)
    (.of_forall fun x => norm_mul_exp_le hQ h1 h2 x)⟩

/-- The integrand is integrable between two points of convergence. -/
theorem LaplaceIntegrable.of_mem_Icc (hQ : 0 < Q) (hu : LaplaceIntegrable f Q u)
    (hv : LaplaceIntegrable f Q v) {s : ℝ} (h1 : u ≤ s) (h2 : s ≤ v) : LaplaceIntegrable f Q s :=
  (Integrable.add hu.norm hv.norm).mono' (hu.aestronglyMeasurable s)
    (.of_forall fun x => norm_mul_exp_le hQ (by simpa using h1) (by simpa using h2) x)

/-- The Laplace transform is holomorphic between two points of convergence. -/
theorem differentiableAt_laplace (hQ : 0 < Q) (hu : LaplaceIntegrable f Q u)
    (hv : LaplaceIntegrable f Q v) {s : ℂ} (h1 : u < s.re) (h2 : s.re < v) :
    DifferentiableAt ℂ (laplace f Q) s := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((continuous_re.continuousAt.eventually (lt_mem_nhds h1)).and
      (continuous_re.continuousAt.eventually (gt_mem_nhds h2)))
  exact AndersenKashaev.differentiableAt_integral_of_dominated hr
    (fun z _ => hu.aestronglyMeasurable z) (Integrable.add hu.norm hv.norm) fun x z hz =>
      ⟨by fun_prop, norm_mul_exp_le hQ (hball z hz).1.le (hball z hz).2.le x⟩

/-- The Laplace transform of an even function is even. -/
theorem laplace_neg (hf : ∀ x, f (-x) = f x) (s : ℂ) : laplace f Q (-s) = laplace f Q s := by
  rw [laplace, laplace, ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [hf, ofReal_neg]
  ring_nf

/-- Holomorphic functions on a strip that agree at real points agree. -/
theorem eqOn_strip {F G : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hF : DifferentiableOn ℂ F {z | |z.re| < r})
    (hG : DifferentiableOn ℂ G {z | |z.re| < r}) (h : ∀ s : ℝ, |s| < r → F s = G s) :
    Set.EqOn F G {z | |z.re| < r} := by
  have hS : IsOpen {z : ℂ | |z.re| < r} := isOpen_lt (by fun_prop) continuous_const
  have hSc : IsPreconnected {z : ℂ | |z.re| < r} := by
    have e : {z : ℂ | |z.re| < r} = re ⁻¹' Set.Ioo (-r) r := Set.ext fun z => by simp [abs_lt]
    rw [e]
    exact ((convex_Ioo (-r) r).is_linear_preimage (f := re) ⟨fun _ _ => rfl, fun c z => by simp⟩
      ).isPreconnected
  refine (hF.analyticOnNhd hS).eqOn_of_preconnected_of_frequently_eq (hG.analyticOnNhd hS) hSc
    (z₀ := 0) (by simpa using hr) ?_
  have h' : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun s hs => by simpa using hs⟩
  refine h'.frequently (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr)] with s hs
  exact h s (by simpa using hs)

end FurtherProofs.CassonInequality

end
