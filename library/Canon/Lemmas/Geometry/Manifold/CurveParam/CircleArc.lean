import Canon.Lemmas.Geometry.Manifold.CurveParam.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The arcs `t ↦ x * exp (i t)` of the unit circle of the complex plane

For a point `x` of the unit circle of `ℂ` the curve `t ↦ x * exp (i t)` runs counterclockwise on
the circle at unit angular speed and passes through `x` at the parameter `0`. Its velocity at `t`
is `i` times its value, and on the open interval from `-1` to `1` it is a local parametrisation of
the circle: a smooth embedded arc whose image is the part of the circle where the real part of
`z / x` is larger than `cos 1`.

## Main results

* `Manifold.velocity_mul_exp`: the velocity of `t ↦ x * exp (i t)`.
* `Manifold.isLocalParam_mul_exp`: for `x` on the unit circle, this curve is a local
  parametrisation of the unit circle.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Manifold

/-- The derivative of the curve `t ↦ x * exp (i t)` at `s` is `i` times its value. -/
theorem hasDerivAt_unitCircleArc (x : ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => x * Complex.exp (t * Complex.I))
      (Complex.I * (x * Complex.exp (s * Complex.I))) s := by
  have h := (((hasDerivAt_id s).ofReal_comp.mul_const Complex.I).cexp).const_mul x
  have e : x * (Complex.exp (((id s : ℝ) : ℂ) * Complex.I) * (((1 : ℝ) : ℂ) * Complex.I)) =
      Complex.I * (x * Complex.exp (s * Complex.I)) := by
    simp only [id, Complex.ofReal_one, one_mul]
    ring
  rw [e] at h
  exact h

/-- The velocity of the curve `t ↦ x * exp (i t)` at `s` is `i` times its value. -/
theorem velocity_mul_exp (x : ℂ) (s : ℝ) :
    velocity 𝓘(ℝ, ℂ) (fun t : ℝ => x * Complex.exp (t * Complex.I)) s =
      Complex.I * (x * Complex.exp (s * Complex.I)) := by
  have h : velocity 𝓘(ℝ, ℂ) (fun t : ℝ => x * Complex.exp (t * Complex.I)) s =
      deriv (fun t : ℝ => x * Complex.exp (t * Complex.I)) s := by
    rw [velocity, mfderiv_eq_fderiv]
    rfl
  rw [h, (hasDerivAt_unitCircleArc x s).deriv]

/-- The curve `t ↦ x * exp (i t)` is smooth. -/
theorem contDiff_unitCircleArc (x : ℂ) :
    ContDiff ℝ ∞ fun t : ℝ => x * Complex.exp (t * Complex.I) :=
  contDiff_const.mul ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)

/-- For `x` on the unit circle the curve `t ↦ x * exp (i t)` is a smooth embedded arc on the open
interval from `-1` to `1`: there the parameter is the arcsine of the imaginary part of the
quotient of the value by `x`. -/
theorem isSmoothArcOn_unitCircleArc {x : ℂ} (hx : ‖x‖ = 1) :
    IsSmoothArcOn 𝓘(ℝ, ℂ) (fun t : ℝ => x * Complex.exp (t * Complex.I)) (Ioo (-1) 1) := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => x * Complex.exp (t * Complex.I))
      (Ioo (-1) 1) := (contMDiff_iff_contDiff.2 (contDiff_unitCircleArc x)).contMDiffOn
  refine ⟨hsm, fun t ht h0 => ?_, ?_⟩
  · rw [mfderivWithin_of_isOpen isOpen_Ioo ht] at h0
    have hv : velocity 𝓘(ℝ, ℂ) (fun t : ℝ => x * Complex.exp (t * Complex.I)) t = 0 := by
      rw [velocity, h0]
      rfl
    rw [velocity_mul_exp] at hv
    have hn := congrArg norm hv
    rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hx,
      norm_zero] at hn
    exact one_ne_zero hn
  · have hg : Continuous fun z : ℂ => Real.arcsin (z / x).im :=
      Real.continuous_arcsin.comp (Complex.continuous_im.comp (continuous_id.div_const x))
    refine IsEmbedding.of_comp hsm.continuousOn.domRestrict hg ?_
    have : (fun z : ℂ => Real.arcsin (z / x).im) ∘
        (Ioo (-1 : ℝ) 1).domRestrict (fun t : ℝ => x * Complex.exp (t * Complex.I)) =
          Subtype.val := by
      funext t
      have hpi := Real.two_le_pi
      change Real.arcsin (x * Complex.exp ((t : ℝ) * Complex.I) / x).im = t
      rw [mul_div_cancel_left₀ _ hx0, Complex.exp_ofReal_mul_I_im]
      exact Real.arcsin_sin (by linarith [t.2.1]) (by linarith [t.2.2])
    rw [this]
    exact IsEmbedding.subtypeVal

/-- For `x` on the unit circle the curve `t ↦ x * exp (i t)` maps the open interval from `-1` to
`1` onto the part of the unit circle where the real part of `z / x` is larger than `cos 1`. -/
theorem image_unitCircleArc_Ioo {x : ℂ} (hx : ‖x‖ = 1) :
    Metric.sphere (0 : ℂ) 1 ∩ {z | Real.cos 1 < (z / x).re} =
      (fun t : ℝ => x * Complex.exp (t * Complex.I)) '' Ioo (-1) 1 := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hpi := Real.two_le_pi
  ext z
  constructor
  · rintro ⟨hz, hre⟩
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hw : ‖z / x‖ = 1 := by rw [norm_div, hz1, hx, div_one]
    have hexp : Complex.exp ((z / x).arg * Complex.I) = z / x := by
      have := Complex.norm_mul_exp_arg_mul_I (z / x)
      rwa [hw, Complex.ofReal_one, one_mul] at this
    have hcos : Real.cos 1 < Real.cos (z / x).arg := by
      have : (z / x).re = Real.cos (z / x).arg := by
        rw [← Complex.exp_ofReal_mul_I_re, hexp]
      have hre' : Real.cos 1 < (z / x).re := hre
      rwa [this] at hre'
    have habs : |(z / x).arg| < 1 := by
      by_contra hcon
      rw [not_lt] at hcon
      have := Real.cos_le_cos_of_nonneg_of_le_pi zero_le_one (Complex.abs_arg_le_pi (z / x)) hcon
      rw [Real.cos_abs] at this
      linarith
    refine ⟨(z / x).arg, abs_lt.1 habs, ?_⟩
    change x * Complex.exp ((z / x).arg * Complex.I) = z
    rw [hexp, mul_div_cancel₀ _ hx0]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨mem_sphere_zero_iff_norm.2 ?_, ?_⟩
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hx]
    · change Real.cos 1 < (x * Complex.exp (t * Complex.I) / x).re
      rw [mul_div_cancel_left₀ _ hx0, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs t]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith) (abs_lt.2 ht)

/-- For `x` on the unit circle the curve `t ↦ x * exp (i t)` is a local parametrisation of the
unit circle of the complex plane. -/
theorem isLocalParam_mul_exp {x : ℂ} (hx : ‖x‖ = 1) :
    IsLocalParam 𝓘(ℝ, ℂ) (Metric.sphere (0 : ℂ) 1) fun t : ℝ => x * Complex.exp (t * Complex.I) :=
  ⟨isSmoothArcOn_unitCircleArc hx, {z | Real.cos 1 < (z / x).re},
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.div_const x)),
    image_unitCircleArc_Ioo hx⟩

end Manifold
