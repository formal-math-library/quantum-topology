/-
Complex differentiable functions on the unit disk: the Cauchy–Riemann equation for the standard
complex structure of the plane and its conjugate, and the rigidity of holomorphic functions with
real boundary values.
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Holomorphic functions on the unit disk

A map of the open unit disk into the complex plane is a holomorphic disk for the standard complex
structure of the plane (multiplication by `i` on every tangent space) when it is smooth and its
real derivative `df` satisfies `df (i) = i df (1)`; for the conjugate structure the equation is
`df (i) = -i df (1)`.  This file turns the two equations into complex differentiability and
proves the rigidity statements that determine the holomorphic disks with boundary on lines.

## Main results

* `HeegaardFloer.contDiffOn_and_fderiv_I_iff`, `HeegaardFloer.contDiffOn_and_fderiv_neg_I_iff`:
  the two Cauchy–Riemann equations on the open unit disk.
* `HeegaardFloer.eqOn_const_of_im_eq_zero_of_norm_eq_one`: a function continuous on the closed
  unit disk, complex differentiable inside and real on the unit circle is constant.
* `HeegaardFloer.eqOn_zero_of_im_eq_zero_of_re_eq_zero`: such a function that is real on the
  right half of the unit circle and imaginary on the left half vanishes.
* `HeegaardFloer.eqOn_const_of_differentiableOn_conj`: a function that is complex differentiable
  in the open disk together with its complex conjugate is constant.
-/

open scoped ContDiff
open Complex Metric

namespace HeegaardFloer

/-- A function on the open unit disk is complex differentiable exactly when it is infinitely
differentiable over the real numbers and its real derivative at every point sends `i` to `i`
times the image of `1` (the Cauchy–Riemann equation). -/
theorem contDiffOn_and_fderiv_I_iff {f : ℂ → ℂ} :
    (ContDiffOn ℝ ∞ f (ball 0 1) ∧
        ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ f z I = I * fderiv ℝ f z 1) ↔
      DifferentiableOn ℂ f (ball 0 1) := by
  constructor
  · rintro ⟨hs, hJ⟩ z hz
    have hd : DifferentiableAt ℝ f z :=
      (hs.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    exact (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hd, by simpa using hJ z hz⟩).differentiableWithinAt
  · intro h
    refine ⟨(h.contDiffOn isOpen_ball).restrict_scalars ℝ, fun z hz => ?_⟩
    have hd : DifferentiableAt ℂ f z := h.differentiableAt (isOpen_ball.mem_nhds hz)
    simpa using (differentiableAt_complex_iff_differentiableAt_real.1 hd).2

/-- The complex conjugate of a function on the open unit disk is complex differentiable exactly
when the function is infinitely differentiable over the real numbers and its real derivative at
every point sends `i` to `-i` times the image of `1` (the Cauchy–Riemann equation of the
conjugate complex structure). -/
theorem contDiffOn_and_fderiv_neg_I_iff {f : ℂ → ℂ} :
    (ContDiffOn ℝ ∞ f (ball 0 1) ∧
        ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ f z I = -I * fderiv ℝ f z 1) ↔
      DifferentiableOn ℂ (fun z => (starRingEnd ℂ) (f z)) (ball 0 1) := by
  have hcomp : (fun z => (starRingEnd ℂ) (f z)) = conjCLE ∘ f := rfl
  rw [← contDiffOn_and_fderiv_I_iff, hcomp, conjCLE.comp_contDiffOn_iff]
  refine and_congr_right fun _ => forall₂_congr fun z _ => ?_
  rw [conjCLE.comp_fderiv]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    conjCLE_apply]
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    have := congrArg (starRingEnd ℂ) h
    simpa using this

/-- A complex differentiable function on the open unit disk all of whose values are real is
constant. -/
theorem eqOn_const_of_im_eq_zero {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (him : ∀ z ∈ ball (0 : ℂ) 1, (f z).im = 0) : ∀ z ∈ ball (0 : ℂ) 1, f z = f 0 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball 0 1).isPreconnected
    with ⟨w, hw⟩ | hopen
  · intro z hz
    rw [hw z hz, hw 0 h0]
  · exfalso
    have ho : IsOpen (f '' ball 0 1) := hopen _ subset_rfl isOpen_ball
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 ho (f 0) ⟨0, h0, rfl⟩
    have hmem : f 0 + (ε / 2 : ℝ) * I ∈ ball (f 0) ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    obtain ⟨z, hz, hfz⟩ := hsub hmem
    have h1 := him z hz
    rw [hfz] at h1
    simp [him 0 h0] at h1
    exact hε.ne' h1

/-- A function that is continuous on the closed unit disk, complex differentiable in the open
disk and real at every point of the unit circle is constant on the closed disk. -/
theorem eqOn_const_of_im_eq_zero_of_norm_eq_one {f : ℂ → ℂ}
    (hc : ContinuousOn f (closedBall 0 1)) (hd : DifferentiableOn ℂ f (ball 0 1))
    (him : ∀ z : ℂ, ‖z‖ = 1 → (f z).im = 0) : ∀ z ∈ closedBall (0 : ℂ) 1, f z = f 0 := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball 0 one_ne_zero
  -- the two exponentials `exp (± i f)` have modulus one on the circle, hence at most one inside
  have key : ∀ c : ℂ, c.re = 0 → ∀ z ∈ closedBall (0 : ℂ) 1, -(c.im * (f z).im) ≤ 0 := by
    intro c hcre z hz
    have hdc : DiffContOnCl ℂ (fun z => exp (c * f z)) (ball 0 1) :=
      ⟨(hd.const_mul c).cexp, by
        rw [hcl]
        exact (continuous_exp.comp_continuousOn (continuousOn_const.mul hc))⟩
    have hle := norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc (C := 1)
      (fun w hw => by
        rw [hfr, mem_sphere_iff_norm, sub_zero] at hw
        rw [norm_exp, mul_re, hcre, him w hw]
        simp) (z := z) (by rwa [hcl])
    rw [norm_exp, mul_re, hcre, zero_mul, zero_sub] at hle
    simpa using hle
  have him' : ∀ z ∈ closedBall (0 : ℂ) 1, (f z).im = 0 := by
    intro z hz
    have h1 := key I (by simp) z hz
    have h2 := key (-I) (by simp) z hz
    simp only [I_im, one_mul, neg_im, neg_mul, neg_neg] at h1 h2
    linarith
  have hball := eqOn_const_of_im_eq_zero hd fun z hz => him' z (ball_subset_closedBall hz)
  have heq : Set.EqOn f (fun _ => f 0) (closedBall 0 1) :=
    Set.EqOn.of_subset_closure (s := ball 0 1) hball hc continuousOn_const ball_subset_closedBall
      hcl.ge
  exact heq

/-- A function that is continuous on the closed unit disk, complex differentiable in the open
disk, real on the half of the unit circle of non-negative real part and imaginary on the half of
non-positive real part vanishes on the closed disk: its square is real on the unit circle, and
its value at `-i` is both real and imaginary. -/
theorem eqOn_zero_of_im_eq_zero_of_re_eq_zero {f : ℂ → ℂ}
    (hc : ContinuousOn f (closedBall 0 1)) (hd : DifferentiableOn ℂ f (ball 0 1))
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (f z).im = 0)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (f z).re = 0) : ∀ z ∈ closedBall (0 : ℂ) 1, f z = 0 := by
  have hI : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have key := eqOn_const_of_im_eq_zero_of_norm_eq_one (f := fun z => f z ^ 2)
    (hc.pow 2) (hd.pow 2) (fun z hz => by
      rw [sq, mul_im]
      rcases le_total 0 z.re with hre | hre
      · rw [hα z hz hre]
        ring
      · rw [hβ z hz hre]
        ring)
  have hx : f (-I) = 0 :=
    Complex.ext (hβ (-I) (by simp) (by simp)) (hα (-I) (by simp) (by simp))
  have h0 : f 0 ^ 2 = 0 := by
    have := key (-I) hI
    rw [← this, hx]
    simp
  intro z hz
  have := key z hz
  rw [h0] at this
  simpa using this

/-- A function that is continuous on the closed unit disk and complex differentiable in the
open disk together with its complex conjugate is constant on the closed disk. -/
theorem eqOn_const_of_differentiableOn_conj {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1))
    (hd : DifferentiableOn ℂ f (ball 0 1))
    (hd' : DifferentiableOn ℂ (fun z => (starRingEnd ℂ) (f z)) (ball 0 1)) :
    ∀ z ∈ closedBall (0 : ℂ) 1, f z = f 0 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  -- the sum and the difference (times `i`) of the function and its conjugate are real
  have hre : ∀ z ∈ ball (0 : ℂ) 1, (f z).re = (f 0).re := by
    intro z hz
    have h := eqOn_const_of_im_eq_zero (f := fun z => f z + (starRingEnd ℂ) (f z)) (hd.add hd')
      (fun w _ => by simp) z hz
    have := congrArg Complex.re h
    simp only [add_re, conj_re] at this
    linarith
  have him : ∀ z ∈ ball (0 : ℂ) 1, (f z).im = (f 0).im := by
    intro z hz
    have h := eqOn_const_of_im_eq_zero (f := fun z => I * (f z - (starRingEnd ℂ) (f z)))
      ((hd.sub hd').const_mul I) (fun w _ => by simp) z hz
    have := congrArg Complex.re h
    simp only [mul_re, I_re, zero_mul, sub_im, conj_im, I_im, one_mul, zero_sub] at this
    linarith
  have hball : Set.EqOn f (fun _ => f 0) (ball 0 1) := fun z hz =>
    Complex.ext (hre z hz) (him z hz)
  exact Set.EqOn.of_subset_closure (s := ball 0 1) hball hc continuousOn_const
    ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge

end HeegaardFloer
