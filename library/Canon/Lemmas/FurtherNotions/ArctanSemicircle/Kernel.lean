/-
The kernel of a semicircle on a spectral curve on the sphere.
-/
import Canon.Lemmas.FurtherTheory.FinitePart.GenusZero
import Canon.Lemmas.FurtherTheory.PrimeForm
import Canon.Lemmas.FurtherNotions.ArctanSemicircle

/-!
# The kernel of the semicircle from `a` to `-a` on the curve `u = i arctan s²`

## Main results

* `FurtherNotions.ArctanSemicircle.tendsto_inversePrimeForm`: the factor made of prime forms.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold ContDiff OnePoint Real

namespace FurtherNotions.ArctanSemicircle

open Canon.Models.RiemannSphereOnePoint FurtherTheory

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The points depend analytically on the time. -/
theorem contDiff_arc (a : ℝ) : ContDiff ℝ ω (arc a) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

variable {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
include ha

/-- Equal squares have times that differ by an integer. -/
theorem eq_of_arc_sq_eq {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : arc a s ^ 2 = arc a t ^ 2) : s = t := by
  have ha0 : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast ha.ne')
  rw [arc, arc, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ ha0 h)
  have h1 : (s : ℂ) = t + n := by
    refine mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_
    push_cast at hn
    linear_combination hn
  have h2 : s = t + n := by exact_mod_cast h1
  have h3 : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  have h4 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [h2, h4, Int.cast_zero, add_zero]

/-- The points are a coordinate. -/
theorem isCoordinate_arc : IsCoordinate (arc a) (Ioo 0 1) := by
  refine ⟨(contDiff_omega_iff_analyticOnNhd.1 (contDiff_arc a)).mono (subset_univ _),
    fun t _ => ?_, fun s hs t ht h => eq_of_arc_sq_eq ha hs ht (congrArg (· ^ 2) h)⟩
  rw [(hasDerivAt_arc a t).deriv]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero)
    (arc_ne_zero ha t)

include ha1

/-- So is `u` on the open semicircle. -/
theorem isCoordinate_potential : IsCoordinate (potential a) (Ioo 0 1) := by
  have hc := contDiff_arc a
  have h1 := fun t => mem_slitPlane ha ha1 (c := Complex.I) (by simp) two_ne_zero t
  have h2 := fun t => mem_slitPlane ha ha1 (c := -Complex.I) (by simp) two_ne_zero t
  simp only [neg_mul, ← sub_eq_add_neg] at h2
  have hp : ContDiff ℝ ω (potential a) := contDiff_iff_contDiffAt.2 fun t =>
    ((((Complex.contDiffAt_log (h1 t)).restrict_scalars ℝ).comp t
      (f := fun t => 1 + Complex.I * arc a t ^ 2) (by fun_prop)).sub
        (((Complex.contDiffAt_log (h2 t)).restrict_scalars ℝ).comp t
          (f := fun t => 1 - Complex.I * arc a t ^ 2) (by fun_prop))).div_const 2
  refine ⟨(contDiff_omega_iff_analyticOnNhd.1 hp).mono (subset_univ _), fun t _ => ?_,
    fun s hs t ht h => eq_of_arc_sq_eq ha hs ht ?_⟩
  · have h3 := Complex.slitPlane_ne_zero (mem_slitPlane ha ha1 (c := 1) (by simp) four_ne_zero t)
    rw [one_mul] at h3
    rw [(hasDerivAt_potential ha ha1 t).deriv, velocity_path, ArctanCurve.curve_du]
    show 2 * Complex.I * arc a t / (1 + arc a t ^ 4) * _ ≠ 0
    have h4 := arc_ne_zero ha t
    have h5 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [h3, h4, h5]
  · have h3 := congrArg (fun c => Complex.exp (2 * c)) h
    have e : ∀ r, Complex.exp (2 * potential a r) =
        (1 + Complex.I * arc a r ^ 2) / (1 - Complex.I * arc a r ^ 2) := fun r => by
      rw [potential, mul_div_cancel₀ _ two_ne_zero, Complex.exp_sub,
        Complex.exp_log (Complex.slitPlane_ne_zero (h1 r)),
        Complex.exp_log (Complex.slitPlane_ne_zero (h2 r))]
    simp only [e] at h3
    rw [div_eq_div_iff (Complex.slitPlane_ne_zero (h2 s)) (Complex.slitPlane_ne_zero (h2 t))] at h3
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) ?_
    linear_combination h3

/-- The factor made of prime forms. -/
theorem tendsto_inversePrimeForm : Tendsto
    (fun ε => inversePrimeForm ArctanCurve.curve (path a) ε (1 - ε)) (𝓝[>] 0)
      (𝓝 ((1 + a ^ 4) / (4 * a ^ 2) : ℝ)) := by
  have hc : Continuous (arc a) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_arc a t).continuousAt
  have h1 := fun t => mem_slitPlane ha ha1 (c := 1) (by simp) four_ne_zero t
  simp only [one_mul] at h1
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h2 : 2 * Complex.I * a ≠ 0 := by simp [ha0]
  have h3 := FurtherTheory.tendsto_inversePrimeForm (S := ArctanCurve.curve) (γ := path a)
    (φ := potential a) (σ := arc a) (M := fun _ _ => 0) (K := Ioo 0 1)
    (ρ := fun t => Complex.log (1 + arc a t ^ 4) - (Complex.log (2 * Complex.I * a) +
      t * (π * Complex.I)))
    (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_one_sub eventually_Icc_subset
    Ioo_subset_Icc_self (isCoordinate_potential ha ha1) (isCoordinate_arc ha) hc.continuousOn
    (by simp [arc, Complex.exp_pi_mul_I, eq_neg_iff_add_eq_zero, ← two_mul, ha0])
    continuous_const (fun t _ => (hasDerivAt_potential ha ha1 t).deriv.symm)
    (fun s _ t _ _ => by
      show ArctanCurve.curve.bergman (path a s) (path a t) * velocity (path a) t *
        velocity (path a) s = _
      rw [velocity_path, velocity_path, (hasDerivAt_arc a s).deriv, (hasDerivAt_arc a t).deriv]
      show 1 / (arc a s - arc a t) ^ 2 * _ * _ = _
      ring)
    (Continuous.continuousOn (Continuous.sub (Continuous.clog (by fun_prop) h1) (by fun_prop)))
    fun t _ => by
      have h4 := Complex.slitPlane_ne_zero (h1 t)
      have h5 := arc_ne_zero ha t
      have h6 : 2 * Complex.I * a * Complex.exp (t * (π * Complex.I)) =
        2 * Complex.I * arc a t := by rw [arc, mul_assoc]
      rw [(hasDerivAt_potential ha ha1 t).deriv, (hasDerivAt_arc a t).deriv, velocity_path,
        ArctanCurve.curve_du, Complex.exp_sub, Complex.exp_add, Complex.exp_log h4,
        Complex.exp_log h2, h6]
      show _ * (2 * Complex.I * arc a t / (1 + arc a t ^ 4) * _) = _
      have := Complex.I_ne_zero
      field_simp
  refine h3.trans_eq (congrArg 𝓝 ?_)
  have h4 : arc a 0 = a := by simp [arc]
  have h5 : arc a 1 = -a := by simp [arc, Complex.exp_pi_mul_I]
  have h6 : (1 + a ^ 4 : ℂ) ≠ 0 := by
    have := Complex.slitPlane_ne_zero (h1 0)
    rwa [h4] at this
  have h7 : ∀ c d : ℂ, (0 + (c - (d + (0 : ℝ) * (π * Complex.I))) +
      (c - (d + (1 : ℝ) * (π * Complex.I)))) / 2 = c - d - π / 2 * Complex.I := fun c d => by
    push_cast
    ring
  simp only [intervalIntegral.integral_zero]
  rw [h4, h5, show (-a : ℂ) ^ 4 = a ^ 4 by ring, h7, Complex.exp_sub, Complex.exp_sub,
    Complex.exp_log h6, Complex.exp_log h2, Complex.exp_pi_div_two_mul_I]
  push_cast
  have := Complex.I_ne_zero
  field_simp
  rw [Complex.I_sq]
  ring

end FurtherNotions.ArctanSemicircle

end
