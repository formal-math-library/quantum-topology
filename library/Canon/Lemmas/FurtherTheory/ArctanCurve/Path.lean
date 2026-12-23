/-
A path from a ramification point of a spectral curve on the sphere.
-/
import Canon.Lemmas.FurtherTheory.ArctanCurve
import Canon.Lemmas.FurtherTheory.ArctanCurve.Forms
import Canon.Lemmas.FurtherTheory.FinitePart.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The path from `0` to a real number on the curve `u = i arctan s²`, `v = -2i arctan s`

## Main results

* `FurtherTheory.ArctanCurve.isLogBranch_path`: the branch of `v` along the path.
* `FurtherTheory.ArctanCurve.coordinate_sq`: the coordinate `√(u - u(0))` along the path.
* `FurtherTheory.ArctanCurve.hasFinitePart_inv_pow`: finite parts of powers in this coordinate.
-/

noncomputable section

open Filter Set TopologicalRecursion EynardOrantin
open scoped Topology Manifold ContDiff Real

namespace FurtherTheory.ArctanCurve

open Canon.Models.RiemannSphereOnePoint SphereForms

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The path from `0` to the real number `p`. -/
def path (p t : ℝ) : OnePoint ℂ := ((p * t : ℝ) : ℂ)

/-- The branch of `v` along the path. -/
def branch (p t : ℝ) : ℂ := (π / 2 - 2 * Real.arctan (p * t) : ℝ) * Complex.I

/-- The coordinate `√(u - u(0))` along the path. -/
def coordinate (p t : ℝ) : ℂ := Complex.exp (π / 4 * Complex.I) * √(Real.arctan ((p * t) ^ 2))

/-- The derivative of `arctan (p t)²`. -/
def speed (p t : ℝ) : ℝ := 2 * p ^ 2 * t / (1 + (p * t) ^ 4)

/-- It is continuous. -/
theorem continuous_speed (p : ℝ) : Continuous (speed p) :=
  Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity

/-- Forms along the path. -/
theorem formAlong_path (η : OnePoint ℂ → ℂ) (p t : ℝ) :
    formAlong η (path p) t = η ((p * t : ℝ) : ℂ) * p := by
  have h : extChartAt 𝓘(ℂ) (path p t) ∘ path p = fun t : ℝ => ((p * t : ℝ) : ℂ) :=
    funext fun r => chartZero_coe _
  have h1 : HasDerivAt (fun t : ℝ => ((p * t : ℝ) : ℂ)) p t :=
    (((hasDerivAt_id t).const_mul p).ofReal_comp).congr_deriv (by simp)
  rw [formAlong, velocity, h, h1.deriv]
  rfl

/-- Forms along the image of the path under the inversion. -/
theorem formAlong_inv_path (η : OnePoint ℂ → ℂ) {p t : ℝ} (hp : p ≠ 0) (ht : t ≠ 0) :
    formAlong η (sphereInv ∘ path p) t = η (((p * t)⁻¹ : ℝ) : ℂ) * (-(p * t ^ 2)⁻¹ : ℝ) := by
  have h0 : ∀ r : ℝ, r ≠ 0 → (sphereInv ∘ path p) r = (((p * r)⁻¹ : ℝ) : ℂ) := fun r hr => by
    have : ((p * r : ℝ) : ℂ) ≠ 0 := by simp [hp, hr]
    rw [Function.comp_apply, path, sphereInv_coe_of_ne this, Complex.ofReal_inv]
  have h : extChartAt 𝓘(ℂ) ((sphereInv ∘ path p) t) ∘ sphereInv ∘ path p =ᶠ[𝓝 t]
      fun t : ℝ => (((p * t)⁻¹ : ℝ) : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds ht] with r hr
    rw [h0 t ht, Function.comp_apply, h0 r hr]
    exact chartZero_coe _
  have h1 : HasDerivAt (fun t : ℝ => (((p * t)⁻¹ : ℝ) : ℂ)) (-(p * t ^ 2)⁻¹ : ℝ) t := by
    refine HasDerivAt.ofReal_comp
      ((((hasDerivAt_id t).const_mul p).fun_inv (by simp [hp, ht])).congr_deriv ?_)
    simp only [id]
    field_simp
  rw [formAlong, velocity, h.deriv_eq, h1.deriv, h0 t ht]

/-- The path is smooth. -/
theorem contMDiff_path (p : ℝ) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (path p) := fun t =>
  contMDiffAt_iff.2 ⟨(OnePoint.continuous_coe.comp (by fun_prop :
    Continuous fun t : ℝ => ((p * t : ℝ) : ℂ))).continuousAt, by
    have h : extChartAt 𝓘(ℝ, ℂ) (path p t) ∘ path p ∘ (extChartAt 𝓘(ℝ) t).symm =
        fun t : ℝ => ((p * t : ℝ) : ℂ) := funext fun r => chartZero_coe _
    rw [h]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).contDiffWithinAt⟩

/-- It starts at a ramification point and meets no other. -/
theorem path_mem_ramification {p : ℝ} (hp : p ≠ 0) (t : ℝ) :
    path p t ∈ curve.ramification ↔ t = 0 := by
  simp [mem_ramification, path, hp]

/-- The branch of `v` along the path. -/
theorem isLogBranch_path (p : ℝ) : IsLogBranch ℓ (path p) (branch p) := by
  refine ⟨Continuous.continuousOn (by unfold branch; fun_prop), fun t _ => ?_⟩
  show Complex.exp _ = (1 - Complex.I * ((p * t : ℝ) : ℂ)) / (((p * t : ℝ) : ℂ) - Complex.I)
  refine inv_injective ?_
  rw [branch, ← Complex.exp_neg, inv_div]
  generalize p * t = s
  have h1 : (1 - Complex.I * s : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have h2 : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have h3 : (√(1 + s ^ 2) : ℂ) ^ 2 = 1 + s ^ 2 := by exact_mod_cast Real.sq_sqrt h2.le
  have h4 : (√(1 + s ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 h2).ne'
  have h5 : Complex.exp (Real.arctan s * Complex.I) = (1 + s * Complex.I) / √(1 + s ^ 2) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan,
      Real.sin_arctan]
    push_cast
    ring
  rw [show -(((π / 2 - 2 * Real.arctan s : ℝ) : ℂ) * Complex.I) = Real.arctan s * Complex.I +
      Real.arctan s * Complex.I + -(π / 2 * Complex.I) by push_cast; ring, Complex.exp_add,
    Complex.exp_add, h5, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I,
    eq_div_iff h1, ← sq, div_pow, h3]
  have h6 : (1 + s ^ 2 : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  field_simp
  linear_combination (Complex.I * s ^ 2 - s + s ^ 3 * (Complex.I ^ 2 - 1)) * Complex.I_sq

/-- The differential of `u` along the path. -/
theorem formAlong_du (p t : ℝ) : formAlong curve.du (path p) t = Complex.I * speed p t := by
  rw [formAlong_path, speed, curve_du]
  show 2 * Complex.I * ((p * t : ℝ) : ℂ) / (1 + ((p * t : ℝ) : ℂ) ^ 4) * p = _
  push_cast
  ring

/-- The derivative of `arctan (p t)²`. -/
theorem hasDerivAt_arctan_sq (p t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.arctan ((p * t) ^ 2)) (speed p t) t := by
  refine (((hasDerivAt_id t).const_mul p).fun_pow 2).arctan.congr_deriv ?_
  simp only [id, speed]
  rw [← pow_mul]
  norm_num
  ring

/-- The integral of `du` along the path. -/
theorem integral_formAlong_du (p a b : ℝ) : ∫ t in a..b, formAlong curve.du (path p) t =
    Complex.I * (Real.arctan ((p * b) ^ 2) - Real.arctan ((p * a) ^ 2) : ℝ) := by
  simp only [formAlong_du]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_arctan_sq p t)
      ((continuous_speed p).intervalIntegrable _ _)]

/-- The coordinate `√(u - u(0))` along the path. -/
theorem coordinate_sq (p : ℝ) (s : ℝ) :
    coordinate p s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong curve.du (path p) t := by
  rw [integral_formAlong_du, coordinate, mul_pow, ← Complex.exp_nat_mul]
  have h1 : (√(Real.arctan ((p * s) ^ 2)) : ℂ) ^ 2 = Real.arctan ((p * s) ^ 2) := by
    exact_mod_cast Real.sq_sqrt (Real.arctan_nonneg.2 (sq_nonneg _))
  rw [h1, show ((2 : ℕ) : ℂ) * (π / 4 * Complex.I) = π / 2 * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]
  simp

/-- The first terms of `arctan`. -/
theorem arctan_bounds {y : ℝ} (hy : 0 ≤ y) : y - y ^ 3 / 3 ≤ Real.arctan y ∧ Real.arctan y ≤ y := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t => Real.arctan t - t + t ^ 3 / 3) (t ^ 4 / (1 + t ^ 2)) t :=
    fun t => by
      refine (((Real.hasDerivAt_arctan t).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv ?_
      have : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp
      ring
  have h2 : ∀ t : ℝ, HasDerivAt (fun t => t - Real.arctan t) (t ^ 2 / (1 + t ^ 2)) t := fun t => by
    refine ((hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)).congr_deriv ?_
    have : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have h3 := monotone_of_deriv_nonneg (fun t => (h1 t).differentiableAt)
    (fun t => by rw [(h1 t).deriv]; positivity) hy
  have h4 := monotone_of_deriv_nonneg (fun t => (h2 t).differentiableAt)
    (fun t => by rw [(h2 t).deriv]; positivity) hy
  simp only [Real.arctan_zero] at h3 h4
  constructor <;> linarith

/-- The inverse powers of the parameter and of the coordinate. -/
theorem abs_sub_le {p s θ : ℝ} (hp : 0 < p) (hs : 0 < s) (hps : p * s ≤ 1) (hθ : 0 < θ)
    (h : θ ^ 2 = Real.arctan ((p * s) ^ 2)) :
    |1 / s - p / θ| ≤ p ^ 4 * s ^ 3 ∧ |1 / s ^ 3 - (p / θ) ^ 3| ≤ 7 * p ^ 4 * s := by
  obtain ⟨h1, h2⟩ := arctan_bounds (sq_nonneg (p * s))
  rw [← h] at h1 h2
  set q := p * s with hq
  have hq0 : 0 < q := mul_pos hp hs
  have h3 : θ ≤ q := le_of_sq_le_sq h2 hq0.le
  have h4 : q ≤ 2 * θ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [pow_le_one₀ hq0.le hps (n := 4), sq_nonneg q]
  have h5 : q - θ ≤ q ^ 5 / 3 := by
    have : (q - θ) * q ≤ q ^ 5 / 3 * q := by nlinarith
    exact le_of_mul_le_mul_right this hq0
  have h6 : p / θ - 1 / s = (q - θ) / (s * θ) := by
    rw [hq]
    field_simp
  have h7 : 0 ≤ p / θ - 1 / s := by
    rw [h6]
    exact div_nonneg (sub_nonneg.2 h3) (by positivity)
  have h8 : p / θ - 1 / s ≤ p ^ 4 * s ^ 3 := by
    rw [h6, div_le_iff₀ (by positivity)]
    have : q ^ 5 / 3 ≤ p ^ 4 * s ^ 3 * (s * θ) := by
      rw [show p ^ 4 * s ^ 3 * (s * θ) = q ^ 4 * θ by rw [hq]; ring]
      have := pow_pos hq0 4
      nlinarith
    exact h5.trans this
  have h9 : p / θ ≤ 2 * (1 / s) := by
    rw [div_le_iff₀ hθ, show 2 * (1 / s) * θ = 2 * θ / s by ring, le_div_iff₀ hs]
    exact h4
  have h10 : 0 < 1 / s := by positivity
  refine ⟨by rw [abs_sub_comm, abs_of_nonneg h7]; exact h8, ?_⟩
  have h11 : (p / θ) ^ 3 - 1 / s ^ 3 =
      (p / θ - 1 / s) * ((p / θ) ^ 2 + p / θ * (1 / s) + (1 / s) ^ 2) := by
    rw [← one_div_pow]
    ring
  have h12 : 0 < p / θ := by positivity
  have h13 : (p / θ) ^ 2 + p / θ * (1 / s) + (1 / s) ^ 2 ≤ 7 * (1 / s) ^ 2 := by nlinarith
  rw [abs_sub_comm, h11, abs_of_nonneg (mul_nonneg h7 (by positivity))]
  refine (mul_le_mul h8 h13 (by positivity) (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- The coordinate is continuous. -/
theorem continuous_coordinate (p : ℝ) : Continuous (coordinate p) := by
  unfold coordinate
  fun_prop

/-- Off `0` it is not zero. -/
theorem sqrt_arctan_pos {p s : ℝ} (hp : 0 < p) (hs : 0 < s) : 0 < √(Real.arctan ((p * s) ^ 2)) :=
  Real.sqrt_pos.2 (Real.arctan_pos.2 (by positivity))

/-- It is a coordinate at `0`. -/
theorem tendsto_coordinate {p : ℝ} (hp : 0 < p) : Tendsto (coordinate p) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (continuous_coordinate p).tendsto 0
    rw [show coordinate p 0 = 0 by simp [coordinate]] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact mul_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast (sqrt_arctan_pos hp hs).ne')

/-- The inverse powers of the parameter in terms of the coordinate. -/
theorem tendsto_inv_pow_sub {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : k = 1 ∨ k = 3) :
    Tendsto (fun s : ℝ => 1 / (s : ℂ) ^ k - (p * Complex.exp (π / 4 * Complex.I)) ^ k *
      (coordinate p s)⁻¹ ^ k) (𝓝[>] 0) (𝓝 0) := by
  have h0 : ∀ s : ℝ, 1 / (s : ℂ) ^ k - (p * Complex.exp (π / 4 * Complex.I)) ^ k *
      (coordinate p s)⁻¹ ^ k = ((1 / s ^ k - (p / √(Real.arctan ((p * s) ^ 2))) ^ k : ℝ) : ℂ) :=
    fun s => by
      have he := Complex.exp_ne_zero (π / 4 * Complex.I)
      rw [← mul_pow, coordinate, mul_inv, mul_assoc, mul_inv_cancel_left₀ he]
      push_cast
      rfl
  simp only [h0]
  rw [← Complex.ofReal_zero]
  refine (Complex.continuous_ofReal.tendsto 0).comp ?_
  have h1 : Tendsto (fun s : ℝ => 7 * p ^ 4 * s + p ^ 4 * s ^ 3) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / p by positivity)] with s hs
  have h2 := abs_sub_le hp hs.1 (by rw [mul_comm]; exact ((lt_div_iff₀ hp).1 hs.2).le)
    (sqrt_arctan_pos hp hs.1) (Real.sq_sqrt (Real.arctan_nonneg.2 (sq_nonneg _)))
  have h3 : 0 < p ^ 4 * s := mul_pos (by positivity) hs.1
  have h4 : 0 < p ^ 4 * s ^ 3 := mul_pos (by positivity) (pow_pos hs.1 3)
  rw [Real.norm_eq_abs]
  rcases hk with rfl | rfl
  · rw [pow_one, pow_one]
    linarith [h2.1]
  · linarith [h2.2]

/-- The finite part of the integral of an inverse power. -/
theorem hasFinitePart_inv_pow {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : k = 1 ∨ k = 3) :
    HasFinitePart (coordinate p) (fun t => 1 / (t : ℂ) ^ (k + 1)) (-1 / k) := by
  have hk0 : (k : ℂ) ≠ 0 := by rcases hk with rfl | rfl <;> norm_num
  have h := hasFinitePart_of_hasDerivAt (F := fun t : ℝ => -1 / k * (1 / (t : ℂ) ^ k)) (d := 0)
    (f := fun t => 1 / (t : ℂ) ^ (k + 1))
    (tendsto_coordinate hp) (fun t ht => ?_) ?_
    (Polynomial.C (-1 / k * (p * Complex.exp (π / 4 * Complex.I)) ^ k) * Polynomial.X ^ k)
    (by rcases hk with rfl | rfl <;> simp) ?_
  · simpa using h
  · have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    have h1 := ((hasDerivAt_pow k (t : ℂ)).fun_inv
      (pow_ne_zero k ht0)).comp_ofReal.const_mul (-1 / k : ℂ)
    simp only [one_div]
    refine h1.congr_deriv ?_
    rcases hk with rfl | rfl
    · field_simp
      norm_num
    · field_simp
      norm_num
      ring
  · refine continuousOn_const.div (by fun_prop) fun t ht => pow_ne_zero _ ?_
    exact_mod_cast ht.1.ne'
  · have h1 := (tendsto_inv_pow_sub hp hk).const_mul (-1 / k : ℂ)
    rw [mul_zero] at h1
    refine h1.congr fun s => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring

end FurtherTheory.ArctanCurve

end
