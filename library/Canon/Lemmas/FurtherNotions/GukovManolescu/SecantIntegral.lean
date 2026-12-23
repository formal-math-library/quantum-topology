/-
Gaussian integrals of the secant along rays, and their sum as a partial theta series.
-/
import Canon.Lemmas.FurtherNotions.GukovManolescu.RayRotation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Gaussian integrals of the secant

The function `exp (-z²) / cos (c z)` has poles on the real axis.  Its integrals along the rays from
`0` between this axis and the diagonal agree, and likewise below the axis.  The sum of the integrals
above and below is that along a path above the axis, as the function is even, and there the secant
is a geometric series of exponentials: the sum is a partial theta series.

* `FurtherNotions.BorelRay.secantIntegral`: the integral along a ray.
* `FurtherNotions.BorelRay.secantIntegral_eq`: the integrals along the rays above the axis agree.
* `FurtherNotions.BorelRay.tendsto_sum_partialTheta`: the sum of the integrals above and below.
-/

open Complex Filter MeasureTheory Set
open scoped Topology Interval ComplexConjugate

namespace FurtherNotions.BorelRay

/-- The squared norm of the hyperbolic cosine. -/
theorem normSq_cosh (z : ℂ) : normSq (cosh z) = Real.sinh z.re ^ 2 + Real.cos z.im ^ 2 := by
  conv_lhs => rw [← re_add_im z, cosh_add, cosh_mul_I, sinh_mul_I, normSq_apply]
  simp [← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
  nlinarith [Real.cosh_sq z.re, Real.sin_sq_add_cos_sq z.im]

/-- The cosine is bounded below outside a sector around the real axis. -/
theorem exists_le_norm_cos {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, κ * |z.re| ≤ |z.im| → δ ≤ ‖cos z‖ := by
  have h1 : 0 < Real.cos 1 := Real.cos_one_pos
  refine ⟨min (Real.cos 1) κ, lt_min h1 hκ, fun z hz => ?_⟩
  rw [← sq_le_sq₀ (lt_min h1 hκ).le (norm_nonneg _), Complex.sq_norm, ← cosh_mul_I, normSq_cosh]
  have h2 : (z * I).re = -z.im := by simp
  have h3 : (z * I).im = z.re := by simp
  rw [h2, h3, Real.sinh_neg, neg_sq]
  rcases le_total |z.re| 1 with h | h
  · have h4 : Real.cos 1 ≤ Real.cos z.re := by
      rw [← Real.cos_abs z.re]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) h
    have h5 : min (Real.cos 1) κ ^ 2 ≤ Real.cos z.re ^ 2 :=
      pow_le_pow_left₀ (lt_min h1 hκ).le ((min_le_left _ _).trans h4) 2
    nlinarith [sq_nonneg (Real.sinh z.im)]
  · have h4 : κ ≤ |Real.sinh z.im| := by
      rw [Real.abs_sinh]
      refine le_trans ?_ (Real.self_le_sinh_iff.2 (abs_nonneg _))
      nlinarith
    have h5 : min (Real.cos 1) κ ^ 2 ≤ Real.sinh z.im ^ 2 := by
      rw [← sq_abs (Real.sinh _)]
      exact pow_le_pow_left₀ (lt_min h1 hκ).le ((min_le_right _ _).trans h4) 2
    nlinarith [sq_nonneg (Real.cos z.re)]

/-- The secant with a Gaussian weight. -/
noncomputable def gaussSecant (c : ℝ) (z : ℂ) : ℂ := cexp (-z ^ 2) / cos (c * z)

/-- The integral of the weighted secant along the ray at the angle `φ`. -/
noncomputable def secantIntegral (c φ : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (Circle.exp φ : ℂ) * gaussSecant c (t * Circle.exp φ)

/-- The real part of a point on a ray. -/
theorem re_ray (t φ : ℝ) : ((t : ℂ) * Circle.exp φ).re = t * Real.cos φ := by
  rw [re_ofReal_mul, Circle.coe_exp, exp_ofReal_mul_I_re]

/-- The imaginary part of a point on a ray. -/
theorem im_ray (t φ : ℝ) : ((t : ℂ) * Circle.exp φ).im = t * Real.sin φ := by
  rw [im_ofReal_mul, Circle.coe_exp, exp_ofReal_mul_I_im]

/-- The real part of the square of a point on a ray. -/
theorem re_sq_ray (t φ : ℝ) : (((t : ℂ) * Circle.exp φ) ^ 2).re = t ^ 2 * Real.cos (2 * φ) := by
  rw [sq, mul_re, re_ray, im_ray, Real.cos_two_mul']
  ring

/-- The cosine is bounded below on the rays that are not close to the real axis. -/
theorem exists_le_norm_cos_ray {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t φ : ℝ, σ ≤ |Real.sin φ| → δ ≤ ‖cos (c * (t * Circle.exp φ))‖ := by
  obtain ⟨δ, hδ, h⟩ := exists_le_norm_cos hσ
  refine ⟨δ, hδ, fun t φ hφ => h _ ?_⟩
  rw [re_ofReal_mul, im_ofReal_mul, re_ray, im_ray, abs_mul, abs_mul, abs_mul, abs_mul]
  have h1 := Real.abs_cos_le_one φ
  have h2 : σ * |Real.cos φ| ≤ |Real.sin φ| := (mul_le_of_le_one_right hσ.le h1).trans hφ
  have h3 : 0 ≤ |c| * |t| := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

/-- The integrals along conjugate rays are conjugate. -/
theorem secantIntegral_neg (c φ : ℝ) : secantIntegral c (-φ) = conj (secantIntegral c φ) := by
  rw [secantIntegral, secantIntegral, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  beta_reduce
  have h : ((Circle.exp (-φ) : Circle) : ℂ) = conj (Circle.exp φ : ℂ) := by
    rw [Circle.exp_neg, Circle.coe_inv_eq_conj]
  rw [gaussSecant, gaussSecant, h, map_mul, map_div₀, ← exp_conj, ← cos_conj]
  simp

/-- The weighted secant decays on the rays near the diagonal. -/
theorem exists_norm_gaussSecant_le {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t φ : ℝ, σ ≤ |Real.sin φ| →
      ‖gaussSecant c (t * Circle.exp φ)‖ ≤ A * Real.exp (-(t ^ 2 * Real.cos (2 * φ))) := by
  obtain ⟨δ, hδ, h⟩ := exists_le_norm_cos_ray hσ c
  refine ⟨δ⁻¹, inv_pos.2 hδ, fun t φ hφ => ?_⟩
  rw [gaussSecant, norm_div, norm_exp, neg_re, re_sq_ray, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (h t φ hφ)) (Real.exp_pos _).le

/-- The weighted secant is continuous on every ray off the real axis. -/
theorem continuous_gaussSecant_ray {φ : ℝ} (hφ : Real.sin φ ≠ 0) (c : ℝ) :
    Continuous fun t : ℝ => gaussSecant c (t * Circle.exp φ) := by
  obtain ⟨δ, hδ, h⟩ := exists_le_norm_cos_ray (abs_pos.2 hφ) c
  refine Continuous.div (by fun_prop) (by fun_prop) fun t h0 => ?_
  have := h t φ le_rfl
  rw [h0, norm_zero] at this
  linarith

/-- The weighted secant is integrable on every ray off the real axis near it. -/
theorem integrable_gaussSecant_ray {φ : ℝ} (hφ : Real.sin φ ≠ 0) (hφ' : |φ| < Real.pi / 4)
    (c : ℝ) : Integrable fun t : ℝ => (Circle.exp φ : ℂ) * gaussSecant c (t * Circle.exp φ) := by
  obtain ⟨A, -, h⟩ := exists_norm_gaussSecant_le (abs_pos.2 hφ) c
  have hcos : 0 < Real.cos (2 * φ) := by
    have := abs_lt.1 hφ'
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine Integrable.const_mul (Integrable.mono' ((integrable_exp_neg_mul_sq hcos).const_mul A)
    (continuous_gaussSecant_ray hφ c).aestronglyMeasurable (Eventually.of_forall fun t => ?_)) _
  refine (h t φ le_rfl).trans_eq ?_
  rw [neg_mul, mul_comm (t ^ 2)]

/-- The point `i` times a point of a ray lies on the ray turned by a right angle. -/
theorem I_mul_ray (t φ : ℝ) :
    I * ((t : ℂ) * Circle.exp (φ - Real.pi / 2)) = t * Circle.exp φ := by
  rw [Circle.coe_exp, Circle.coe_exp]
  push_cast
  rw [sub_mul, exp_sub, exp_pi_div_two_mul_I]
  field_simp

/-- A Gaussian decays faster than an exponential grows. -/
theorem tendsto_mul_gaussian (A B : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun R : ℝ => R * (A * Real.exp (B * R - R ^ 2 * b))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun R : ℝ => R * Real.exp (-(b / 2 * R ^ 2))) atTop (𝓝 0) := by
    have h1 := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (half_pos hb) 1
    have h2 : Tendsto (fun x : ℝ => Real.exp (-(1 / 2) * x)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact tendsto_id.const_mul_atTop_of_neg (by norm_num)
    simpa using h1.tendsto_zero_of_tendsto h2
  have h1 := h0.const_mul (|A| * Real.exp (B ^ 2 / (2 * b)))
  rw [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hR, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.abs_exp]
  have h2 : B * R - R ^ 2 * b ≤ B ^ 2 / (2 * b) + -(b / 2 * R ^ 2) := by
    have h3 : 0 ≤ (B - b * R) ^ 2 / (2 * b) := by positivity
    have h4 : (B - b * R) ^ 2 / (2 * b) = B ^ 2 / (2 * b) - B * R + b / 2 * R ^ 2 := by
      field_simp
      ring
    linarith
  have h5 := (Real.exp_le_exp.2 h2).trans_eq (Real.exp_add _ _)
  calc R * (|A| * Real.exp (B * R - R ^ 2 * b))
      ≤ R * (|A| * (Real.exp (B ^ 2 / (2 * b)) * Real.exp (-(b / 2 * R ^ 2)))) := by gcongr
    _ = _ := by ring

/-- **The integral does not depend on the ray** between the real axis and the diagonal. -/
theorem secantIntegral_eq {c α β : ℝ} (hc : 0 < c) (hα : α ∈ Ioo 0 (Real.pi / 4))
    (hβ : β ∈ Ioo 0 (Real.pi / 4)) : secantIntegral c α = secantIntegral c β := by
  wlog hαβ : α ≤ β generalizing α β
  · exact (this hβ hα (le_of_not_ge hαβ)).symm
  have hpi := Real.pi_pos
  have hsin : ∀ φ ∈ Icc α β, Real.sin α ≤ |Real.sin φ| := fun φ hφ =>
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hα.1]) (by linarith [hφ.2, hβ.2])
      hφ.1).trans (le_abs_self _)
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2])
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2])
  have hcos : 0 < Real.cos (2 * β) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  obtain ⟨A, hA, hb⟩ := exists_norm_gaussSecant_le hsα c
  set K : ℂ → ℂ := fun z => I * gaussSecant c (I * z) with hK
  have hray : ∀ t φ : ℝ, (Circle.exp (φ - Real.pi / 2) : ℂ) * K (t * Circle.exp (φ - Real.pi / 2)) =
      (Circle.exp φ : ℂ) * gaussSecant c (t * Circle.exp φ) := fun t φ => by
    rw [hK]
    beta_reduce
    have h1 := I_mul_ray 1 φ
    rw [ofReal_one, one_mul, one_mul] at h1
    rw [I_mul_ray, ← h1]
    ring
  have hdiff : ∀ z : ℂ, 0 < z.re ∨ ‖z‖ < 1 / c → DifferentiableAt ℂ K z := by
    intro z hz
    have h0 : cos (c * (I * z)) ≠ 0 := by
      intro h
      have h1 := congrArg normSq h
      rw [map_zero, ← cosh_mul_I, normSq_cosh] at h1
      have h2 : ((c : ℂ) * (I * z) * I).re = -(c * z.re) := by simp
      have h3 : ((c : ℂ) * (I * z) * I).im = -(c * z.im) := by simp
      rw [h2, h3, Real.sinh_neg, Real.cos_neg, neg_sq] at h1
      obtain ⟨h4, h5⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h1
      have h6 : z.re = 0 :=
        (mul_eq_zero.1 (Real.sinh_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))).resolve_left
          hc.ne'
      rcases hz with hz | hz
      · exact hz.ne' h6
      · have h7 : |c * z.im| < 1 := by
          rw [abs_mul, abs_of_pos hc]
          have := (abs_im_le_norm z).trans_lt hz
          rwa [lt_div_iff₀ hc, mul_comm] at this
        have h8 := Real.cos_pos_of_mem_Ioo (x := c * z.im)
          ⟨by linarith [(abs_lt.1 h7).1, Real.pi_gt_three],
            by linarith [(abs_lt.1 h7).2, Real.pi_gt_three]⟩
        exact h8.ne' (pow_eq_zero_iff two_ne_zero |>.1 h5)
    have h1 : DifferentiableAt ℂ (fun z : ℂ => cexp (-(I * z) ^ 2)) z := by fun_prop
    have h2 : DifferentiableAt ℂ (fun z : ℂ => cos (c * (I * z))) z := by fun_prop
    exact (h1.div h2 h0).const_mul I
  have hmain := integral_ray_eq (K := K) (r₀ := 1 / c) (α := α - Real.pi / 2)
    (β := β - Real.pi / 2) (C := fun R => A * Real.exp (-(R ^ 2 * Real.cos (2 * β))))
    (by positivity) hdiff (by rw [abs_lt]; constructor <;> linarith [hα.1, hα.2])
    (by rw [abs_lt]; constructor <;> linarith [hβ.1, hβ.2]) ?_ ?_ ?_ ?_
  · simpa only [hray, secantIntegral] using hmain
  · refine Eventually.of_forall fun R φ hφ => ?_
    rw [uIcc_of_le (by linarith)] at hφ
    obtain ⟨ψ, rfl⟩ : ∃ ψ, φ = ψ - Real.pi / 2 := ⟨φ + Real.pi / 2, by ring⟩
    have hψ : ψ ∈ Icc α β := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    rw [hK]
    beta_reduce
    rw [norm_mul, norm_I, one_mul, I_mul_ray]
    refine (hb R ψ (hsin ψ hψ)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA.le)
    refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ (sq_nonneg R))
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hψ.1, hα.1]) (by linarith [hβ.2])
      (by linarith [hψ.2])
  · simpa using tendsto_mul_gaussian A 0 hcos
  · simpa only [hray] using (integrable_gaussSecant_ray hsα.ne'
      (by rw [abs_of_pos hα.1]; exact hα.2) c).integrableOn
  · simpa only [hray] using (integrable_gaussSecant_ray hsβ.ne'
      (by rw [abs_of_pos hβ.1]; exact hβ.2) c).integrableOn

/-- The weighted exponential of frequency `b`. -/
noncomputable def gaussExp (b : ℝ) (z : ℂ) : ℂ := cexp (-z ^ 2 + b * I * z)

/-- The norm of the weighted exponential on a ray. -/
theorem norm_gaussExp_ray (b t φ : ℝ) :
    ‖gaussExp b (t * Circle.exp φ)‖ =
      Real.exp (-(b * (t * Real.sin φ)) - t ^ 2 * Real.cos (2 * φ)) := by
  have h : ((b : ℂ) * I * (t * Circle.exp φ)).re = -(b * (t * Real.sin φ)) := by
    rw [mul_assoc, re_ofReal_mul, I_mul_re, im_ray]
    ring
  rw [gaussExp, norm_exp, add_re, neg_re, re_sq_ray, h]
  ring_nf

/-- The weighted exponential is integrable on the rays near the real axis. -/
theorem integrable_gaussExp_ray (b : ℝ) {φ : ℝ} (hφ : |φ| < Real.pi / 4) :
    Integrable fun t : ℝ => (Circle.exp φ : ℂ) * gaussExp b (t * Circle.exp φ) := by
  have hcos : 0 < Real.cos (2 * φ) := by
    have := abs_lt.1 hφ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h := integrable_cexp_quadratic (b := (Circle.exp φ : ℂ) ^ 2)
    (by simpa using (re_sq_ray 1 φ).trans_gt (by simpa using hcos)) (b * I * Circle.exp φ) 0
  refine (h.congr (Eventually.of_forall fun t => ?_)).const_mul _
  rw [gaussExp]
  beta_reduce
  congr 1
  ring

/-- The integrals of the weighted exponential along the rays near the real axis agree. -/
theorem integral_gaussExp_ray (b : ℝ) {φ : ℝ} (hφ : |φ| < Real.pi / 4) :
    ∫ t in Ioi (0 : ℝ), (Circle.exp φ : ℂ) * gaussExp b (t * Circle.exp φ) =
      ∫ t in Ioi (0 : ℝ), gaussExp b t := by
  have hpi := Real.pi_pos
  have hcos : 0 < Real.cos (2 * φ) := by
    have := abs_lt.1 hφ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h0 := integrable_gaussExp_ray b (φ := 0) (by simp [hpi])
  have h := integral_ray_eq (K := gaussExp b) one_pos
    (fun z _ => by unfold gaussExp; fun_prop) (α := φ) (β := 0)
    (C := fun R => 1 * Real.exp (|b| * R - R ^ 2 * Real.cos (2 * φ)))
    (hφ.trans (by linarith)) (by simp [hpi]) ?_ (tendsto_mul_gaussian 1 |b| hcos)
    (integrable_gaussExp_ray b hφ).integrableOn h0.integrableOn
  · simpa using h
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR ψ hψ
    have hψ' : |ψ| ≤ |φ| := by
      rw [uIcc_comm] at hψ
      simpa using abs_sub_left_of_mem_uIcc hψ
    rw [norm_gaussExp_ray, one_mul]
    refine Real.exp_le_exp.2 (sub_le_sub ?_ (mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)))
    · refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hR]
      have := Real.abs_sin_le_one ψ
      have h1 : R * |Real.sin ψ| ≤ R := mul_le_of_le_one_right hR this
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg b)
    · rw [← Real.cos_abs (2 * φ), ← Real.cos_abs (2 * ψ), abs_mul, abs_mul, abs_two]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)

/-- The secant as a geometric series of exponentials. -/
theorem sum_gaussExp {c : ℝ} {z : ℂ} (hz : cos (c * z) ≠ 0) (N : ℕ) :
    ∑ n ∈ Finset.range N, 2 * (-1) ^ n * gaussExp ((2 * n + 1) * c) z =
      gaussSecant c z * (1 - (-cexp (2 * (c * z * I))) ^ N) := by
  set q := cexp (c * z * I) with hq
  have hq0 : q ≠ 0 := exp_ne_zero _
  have h2 : cexp (2 * (c * z * I)) = q ^ 2 := by rw [hq, ← exp_nat_mul]; norm_num
  have hcos : cos (c * z) * (2 * q) = 1 + q ^ 2 := by
    rw [cos, neg_mul, exp_neg, ← hq]
    field_simp
    ring
  have hne : 1 + q ^ 2 ≠ 0 := by rw [← hcos]; exact mul_ne_zero hz (mul_ne_zero two_ne_zero hq0)
  have hterm : ∀ n : ℕ, 2 * (-1) ^ n * gaussExp ((2 * n + 1) * c) z =
      cexp (-z ^ 2) * (2 * q) * (-q ^ 2) ^ n := fun n => by
    have h3 : cexp (((((2 * n + 1) * c : ℝ)) : ℂ) * I * z) = q * (q ^ 2) ^ n := by
      rw [hq, ← pow_mul, ← exp_nat_mul, ← exp_add]
      push_cast
      congr 1
      ring
    rw [gaussExp, exp_add, h3, neg_pow (q ^ 2)]
    ring
  rw [Finset.sum_congr rfl fun n _ => hterm n, ← Finset.mul_sum, gaussSecant, h2,
    div_mul_eq_mul_div, eq_div_iff hz]
  have hgeom := geom_sum_mul (-q ^ 2) N
  linear_combination (-cexp (-z ^ 2)) * hgeom +
    cexp (-z ^ 2) * (∑ i ∈ Finset.range N, (-q ^ 2) ^ i) * hcos

/-- **The integral along a ray as a series.** -/
theorem tendsto_secantIntegral {c φ : ℝ} (hc : 0 < c * Real.sin φ) (hφ : |φ| < Real.pi / 4) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        2 * (-1) ^ n * ∫ t in Ioi (0 : ℝ), gaussExp ((2 * n + 1) * c) t)
      atTop (𝓝 (secantIntegral c φ)) := by
  have hs : Real.sin φ ≠ 0 := fun h => by rw [h, mul_zero] at hc; exact hc.false
  obtain ⟨δ, hδ, hcos⟩ := exists_le_norm_cos_ray (abs_pos.2 hs) c
  have hne : ∀ t : ℝ, cos (c * (t * Circle.exp φ)) ≠ 0 := fun t h0 => by
    have := hcos t φ le_rfl
    rw [h0, norm_zero] at this
    linarith
  have hint := integrable_gaussSecant_ray hs hφ c
  have hq : ∀ t : ℝ, ‖-cexp (2 * (c * (t * Circle.exp φ) * I))‖ =
      Real.exp (-(2 * (t * (c * Real.sin φ)))) := fun t => by
    have h : (2 * ((c : ℂ) * (t * Circle.exp φ) * I)).re = -(2 * (t * (c * Real.sin φ))) := by
      rw [← ofReal_ofNat, re_ofReal_mul, mul_I_re, im_ofReal_mul, im_ray]
      ring
    rw [norm_neg, norm_exp, h]
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N,
      2 * (-1) ^ n * ∫ t in Ioi (0 : ℝ), gaussExp ((2 * n + 1) * c) t =
        ∫ t in Ioi (0 : ℝ), (Circle.exp φ : ℂ) * gaussSecant c (t * Circle.exp φ) *
          (1 - (-cexp (2 * (c * (t * Circle.exp φ) * I))) ^ N) := fun N => by
    have h1 : ∀ t : ℝ, (Circle.exp φ : ℂ) * gaussSecant c (t * Circle.exp φ) *
        (1 - (-cexp (2 * (c * (t * Circle.exp φ) * I))) ^ N) = ∑ n ∈ Finset.range N,
          2 * (-1) ^ n * ((Circle.exp φ : ℂ) * gaussExp ((2 * n + 1) * c) (t * Circle.exp φ)) :=
      fun t => by
        rw [mul_assoc, ← sum_gaussExp (hne t), Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
    simp only [h1]
    rw [integral_finsetSum _ fun n _ =>
      (integrable_gaussExp_ray _ hφ).integrableOn.const_mul _]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, integral_gaussExp_ray _ hφ]
  simp only [hsum, secantIntegral]
  refine tendsto_integral_of_dominated_convergence
    (fun t => 2 * ‖(Circle.exp φ : ℂ) * gaussSecant c (t * Circle.exp φ)‖) (fun N => ?_)
    (hint.norm.const_mul 2).integrableOn (fun N => ?_) ?_
  · exact (hint.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))).restrict
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_one, norm_pow, hq]
    have h1 : Real.exp (-(2 * (t * (c * Real.sin φ)))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := mul_pos (show (0 : ℝ) < t from ht) hc
      linarith
    linarith [pow_le_one₀ (n := N) (Real.exp_pos _).le h1]
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have h1 : ‖-cexp (2 * (c * (t * Circle.exp φ) * I))‖ < 1 := by
      rw [hq, Real.exp_lt_one_iff]
      have := mul_pos (show (0 : ℝ) < t from ht) hc
      linarith
    have h2 := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1).const_sub 1
    simpa using h2.const_mul ((Circle.exp φ : ℂ) * gaussSecant c (t * Circle.exp φ))

/-- The integral of the weighted exponential over the line. -/
theorem integral_gaussExp (b : ℝ) :
    (∫ t in Ioi (0 : ℝ), gaussExp b t) + ∫ t in Ioi (0 : ℝ), gaussExp (-b) t =
      (√Real.pi * Real.exp (-(b ^ 2 / 4)) : ℝ) := by
  have hint : Integrable fun t : ℝ => gaussExp b t := by
    simpa using integrable_gaussExp_ray b (φ := 0) (by simp [Real.pi_pos])
  have h1 : ∫ t in Ioi (0 : ℝ), gaussExp (-b) t = ∫ t in Iic (0 : ℝ), gaussExp b t := by
    rw [← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [gaussExp]
    push_cast
    congr 1
    ring
  rw [h1, add_comm, intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn]
  have h2 := integral_cexp_quadratic (b := -1) (by simp) (b * I) 0
  have h3 : ∀ t : ℝ, gaussExp b t = cexp (-1 * (t : ℂ) ^ 2 + b * I * t + 0) := fun t => by
    rw [gaussExp]
    congr 1
    ring
  simp only [h3]
  rw [h2]
  have h4 : ((Real.pi : ℂ) / - -1) ^ (1 / 2 : ℂ) = (√Real.pi : ℝ) := by
    rw [neg_neg, div_one, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
    norm_num
  rw [h4, ofReal_mul, ofReal_exp]
  congr 2
  push_cast
  rw [mul_pow, I_sq]
  ring

/-- **The mean of the integrals along two conjugate rays is a partial theta series.** -/
theorem tendsto_sum_partialTheta {c φ : ℝ} (hc : 0 < c) (hφ : φ ∈ Ioo 0 (Real.pi / 4)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        2 * (-1) ^ n * ((√Real.pi * Real.exp (-(((2 * n + 1) * c) ^ 2 / 4)) : ℝ) : ℂ))
      atTop (𝓝 (secantIntegral c φ + secantIntegral c (-φ))) := by
  have hs : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
  have h1 := tendsto_secantIntegral (mul_pos hc hs) (by rw [abs_of_pos hφ.1]; exact hφ.2)
  have h2 := tendsto_secantIntegral (c := -c) (φ := -φ)
    (by rw [Real.sin_neg, neg_mul_neg]; exact mul_pos hc hs)
    (by rw [abs_neg, abs_of_pos hφ.1]; exact hφ.2)
  have h3 : secantIntegral (-c) (-φ) = secantIntegral c (-φ) := by
    simp only [secantIntegral, gaussSecant]
    push_cast
    simp only [neg_mul, cos_neg]
  rw [h3] at h2
  refine (h1.add h2).congr fun N => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← mul_add, mul_neg, integral_gaussExp]

end FurtherNotions.BorelRay
