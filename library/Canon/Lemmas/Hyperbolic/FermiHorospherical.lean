/-
Fermi coordinates about the vertical axis of hyperbolic 3-space, read in horospherical coordinates:
the derivative, the pull-back of the metric tensor and smooth local inverses.
-/
import Canon.Lemmas.Hyperbolic.ConeModel
import Canon.Lemmas.Hyperbolic.Horospherical
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The hyperbolic metric in Fermi coordinates

In cylindrical (Fermi) coordinates `(r, θ, ζ)` about a geodesic of hyperbolic 3-space, with `r` the
distance from the geodesic, `θ` the angle around it and `ζ` the arc length along it, the hyperbolic
metric is `dr² + sinh² r dθ² + cosh² r dζ²`. This file proves it for the vertical axis of the upper
half-space and for the rescaled coordinates `(r, x, y)` with `θ = c x` and `ζ = c y`, in which a
tube about the axis with a prescribed length of its meridian is described. The metric is read in
horospherical coordinates `Hyperbolic.UpperHalfSpace.horo`, where it is
`Riemannian.warpedMetric Real.exp Real.exp`, that is `dr² + e^{2r} (dx² + dy²)`.

* `Hyperbolic.fermiHoro c`: the map that sends the coordinates `(r, x, y)` of a point to its
  horospherical coordinates; `Hyperbolic.fermiHoro_zero`, `fermiHoro_one`, `fermiHoro_two` give its
  three components `log cosh r - c y`, `e^{cy} tanh r cos (c x)` and `e^{cy} tanh r sin (c x)`.
* `Hyperbolic.fermiHoroDeriv`, `Hyperbolic.hasFDerivAt_fermiHoro`, `Hyperbolic.contDiff_fermiHoro`:
  its derivative and its smoothness.
* `Hyperbolic.warpedMetric_fermiHoro`: the pull-back of `dr² + e^{2r} (dx² + dy²)` by this map is
  `dr² + c² sinh² r dx² + c² cosh² r dy²`.
* `Hyperbolic.exists_contDiffAt_leftInverse_fermiHoro`: off the axis, and for `c ≠ 0`, the map has
  smooth local inverses.
-/

open scoped ContDiff Topology
open Real

noncomputable section

namespace Hyperbolic

open Riemannian

/-- Fermi coordinates `(r, x, y)` about the vertical axis, with angle `c x` and height `c y`,
read in horospherical coordinates. -/
def fermiHoro (c : ℝ) (y : E3) : E3 :=
  UpperHalfSpace.horo (ConeModel.fermiPolar (y 0) (c * y 1) (c * y 2))

/-- The first horospherical coordinate of the point with Fermi coordinates `(r, x, y)` is
`log cosh r - c y`. -/
theorem fermiHoro_zero (c : ℝ) (y : E3) : fermiHoro c y 0 = log (cosh (y 0)) - c * y 2 := by
  change -log (ConeModel.fermiPolar (y 0) (c * y 1) (c * y 2)).t = log (cosh (y 0)) - c * y 2
  rw [ConeModel.fermiPolar_t, log_div (exp_pos _).ne' (cosh_pos _).ne', log_exp]
  ring

/-- The second horospherical coordinate of the point with Fermi coordinates `(r, x, y)` is
`e^{cy} tanh r cos (c x)`. -/
theorem fermiHoro_one (c : ℝ) (y : E3) :
    fermiHoro c y 1 = exp (c * y 2) * (sinh (y 0) / cosh (y 0)) * cos (c * y 1) := by
  change (ConeModel.fermiPolar (y 0) (c * y 1) (c * y 2)).z.re =
    exp (c * y 2) * (sinh (y 0) / cosh (y 0)) * cos (c * y 1)
  rw [ConeModel.fermiPolar_z, Complex.re_ofReal_mul, Complex.exp_mul_I, tanh_eq_sinh_div_cosh,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

/-- The third horospherical coordinate of the point with Fermi coordinates `(r, x, y)` is
`e^{cy} tanh r sin (c x)`. -/
theorem fermiHoro_two (c : ℝ) (y : E3) :
    fermiHoro c y 2 = exp (c * y 2) * (sinh (y 0) / cosh (y 0)) * sin (c * y 1) := by
  change (ConeModel.fermiPolar (y 0) (c * y 1) (c * y 2)).z.im =
    exp (c * y 2) * (sinh (y 0) / cosh (y 0)) * sin (c * y 1)
  rw [ConeModel.fermiPolar_z, Complex.im_ofReal_mul, Complex.exp_mul_I, tanh_eq_sinh_div_cosh,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im, Complex.ofReal_im,
    Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

/-- The point of the upper half-space with Fermi coordinates `(r, x, y)`. -/
theorem horo_symm_fermiHoro (c : ℝ) (y : E3) :
    UpperHalfSpace.horo.symm (fermiHoro c y) = ConeModel.fermiPolar (y 0) (c * y 1) (c * y 2) :=
  UpperHalfSpace.horo.symm_apply_apply _

/-- The derivative of the change of coordinates `fermiHoro c` at `y = (r, x, y)`, as a linear map:
its three components are `tanh r dr - c dy`,
`e^{cy} (cos (c x) / cosh² r dr - c tanh r sin (c x) dx + c tanh r cos (c x) dy)` and
`e^{cy} (sin (c x) / cosh² r dr + c tanh r cos (c x) dx + c tanh r sin (c x) dy)`. -/
def fermiHoroDeriv (c : ℝ) (y : E3) : E3 →L[ℝ] E3 :=
  ((sinh (y 0) / cosh (y 0)) • coord 0 - c • coord 2).smulRight (EuclideanSpace.single 0 1)
  + (exp (c * y 2) • ((cos (c * y 1) / cosh (y 0) ^ 2) • coord 0
      - (c * (sinh (y 0) / cosh (y 0)) * sin (c * y 1)) • coord 1
      + (c * (sinh (y 0) / cosh (y 0)) * cos (c * y 1)) • coord 2)).smulRight
        (EuclideanSpace.single 1 1)
  + (exp (c * y 2) • ((sin (c * y 1) / cosh (y 0) ^ 2) • coord 0
      + (c * (sinh (y 0) / cosh (y 0)) * cos (c * y 1)) • coord 1
      + (c * (sinh (y 0) / cosh (y 0)) * sin (c * y 1)) • coord 2)).smulRight
        (EuclideanSpace.single 2 1)

/-- The first component of the derivative of `fermiHoro c`. -/
theorem fermiHoroDeriv_zero (c : ℝ) (y u : E3) :
    fermiHoroDeriv c y u 0 = sinh (y 0) / cosh (y 0) * u 0 - c * u 2 := by
  simp [fermiHoroDeriv]

/-- The second component of the derivative of `fermiHoro c`. -/
theorem fermiHoroDeriv_one (c : ℝ) (y u : E3) :
    fermiHoroDeriv c y u 1 = exp (c * y 2) * (cos (c * y 1) / cosh (y 0) ^ 2 * u 0
      - c * (sinh (y 0) / cosh (y 0)) * sin (c * y 1) * u 1
      + c * (sinh (y 0) / cosh (y 0)) * cos (c * y 1) * u 2) := by
  simp [fermiHoroDeriv]
  ring

/-- The third component of the derivative of `fermiHoro c`. -/
theorem fermiHoroDeriv_two (c : ℝ) (y u : E3) :
    fermiHoroDeriv c y u 2 = exp (c * y 2) * (sin (c * y 1) / cosh (y 0) ^ 2 * u 0
      + c * (sinh (y 0) / cosh (y 0)) * cos (c * y 1) * u 1
      + c * (sinh (y 0) / cosh (y 0)) * sin (c * y 1) * u 2) := by
  simp [fermiHoroDeriv]
  ring

/-- The derivative of `tanh r = sinh r / cosh r` as a function of the first coordinate of `ℝ³`
is `dr / cosh² r`. -/
theorem hasFDerivAt_sinh_div_cosh (y : E3) :
    HasFDerivAt (fun z : E3 => sinh (z 0) / cosh (z 0)) ((1 / cosh (y 0) ^ 2) • coord 0) y := by
  have h0 : HasFDerivAt (fun z : E3 => z 0) (coord 0) y := (coord 0).hasFDerivAt
  have hc := (cosh_pos (y 0)).ne'
  have hd : HasDerivAt (fun r : ℝ => sinh r / cosh r) (1 / cosh (y 0) ^ 2) (y 0) := by
    refine ((hasDerivAt_sinh (y 0)).div (hasDerivAt_cosh (y 0)) hc).congr_deriv ?_
    have h1 := cosh_sq (y 0)
    field_simp
    linear_combination h1
  exact hd.comp_hasFDerivAt y h0

/-- The change of coordinates `fermiHoro c` written with its three components. -/
theorem fermiHoro_eq (c : ℝ) :
    fermiHoro c = fun y : E3 => !₂[log (cosh (y 0)) - c * y 2,
      exp (c * y 2) * (sinh (y 0) / cosh (y 0)) * cos (c * y 1),
      exp (c * y 2) * (sinh (y 0) / cosh (y 0)) * sin (c * y 1)] := by
  funext y
  ext i
  fin_cases i
  · exact fermiHoro_zero c y
  · exact fermiHoro_one c y
  · exact fermiHoro_two c y

/-- The change of coordinates `fermiHoro c` has the derivative `fermiHoroDeriv c y` at `y`. -/
theorem hasFDerivAt_fermiHoro (c : ℝ) (y : E3) :
    HasFDerivAt (fermiHoro c) (fermiHoroDeriv c y) y := by
  have h0 : HasFDerivAt (fun z : E3 => z 0) (coord 0) y := (coord 0).hasFDerivAt
  have h1 : HasFDerivAt (fun z : E3 => c * z 1) (c • coord 1) y :=
    (coord 1).hasFDerivAt.const_mul c
  have h2 : HasFDerivAt (fun z : E3 => c * z 2) (c • coord 2) y :=
    (coord 2).hasFDerivAt.const_mul c
  have hT := hasFDerivAt_sinh_div_cosh y
  have hc := (cosh_pos (y 0)).ne'
  rw [fermiHoro_eq, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine ((h0.cosh.log hc).sub h2).congr_fderiv ?_
    ext u
    simp [fermiHoroDeriv]
    ring
  · refine ((h2.exp.mul hT).mul h1.cos).congr_fderiv ?_
    ext u
    simp [fermiHoroDeriv]
    field_simp
    ring
  · refine ((h2.exp.mul hT).mul h1.sin).congr_fderiv ?_
    ext u
    simp [fermiHoroDeriv]
    field_simp
    ring

/-- The derivative of the change of coordinates `fermiHoro c`. -/
theorem fderiv_fermiHoro (c : ℝ) (y : E3) : fderiv ℝ (fermiHoro c) y = fermiHoroDeriv c y :=
  (hasFDerivAt_fermiHoro c y).fderiv

/-- The change of coordinates `fermiHoro c` is smooth. -/
theorem contDiff_fermiHoro (c : ℝ) : ContDiff ℝ ∞ (fermiHoro c) := by
  have h0 : ContDiff ℝ ∞ fun z : E3 => z 0 := (coord 0).contDiff
  have h1 : ContDiff ℝ ∞ fun z : E3 => c * z 1 := contDiff_const.mul (coord 1).contDiff
  have h2 : ContDiff ℝ ∞ fun z : E3 => c * z 2 := contDiff_const.mul (coord 2).contDiff
  have hT : ContDiff ℝ ∞ fun z : E3 => sinh (z 0) / cosh (z 0) :=
    h0.sinh.div h0.cosh fun z => (cosh_pos _).ne'
  rw [fermiHoro_eq, contDiff_euclidean]
  intro i
  fin_cases i
  · exact (h0.cosh.log fun z => (cosh_pos _).ne').sub h2
  · exact (h2.exp.mul hT).mul h1.cos
  · exact (h2.exp.mul hT).mul h1.sin

/-- The pull-back of the hyperbolic metric `dr² + e^{2r} (dx² + dy²)` of horospherical coordinates
by the change of coordinates `fermiHoro c`, with the derivative written out: it is
`dr² + c² sinh² r dx² + c² cosh² r dy²`. -/
theorem warpedMetric_fermiHoroDeriv (c : ℝ) (y u v : E3) :
    warpedMetric exp exp (fermiHoro c y) (fermiHoroDeriv c y u) (fermiHoroDeriv c y v) =
      warpedMetric (fun r => c * sinh r) (fun r => c * cosh r) y u v := by
  have hc := (cosh_pos (y 0)).ne'
  have he := (exp_pos (c * y 2)).ne'
  have hexp : exp (fermiHoro c y 0) = cosh (y 0) / exp (c * y 2) := by
    rw [fermiHoro_zero, exp_sub, exp_log (cosh_pos _)]
  rw [warpedMetric_apply, warpedMetric_apply, hexp, fermiHoroDeriv_zero, fermiHoroDeriv_zero,
    fermiHoroDeriv_one, fermiHoroDeriv_one, fermiHoroDeriv_two, fermiHoroDeriv_two]
  have h1 := cosh_sq (y 0)
  have h2 := sin_sq_add_cos_sq (c * y 1)
  field_simp
  linear_combination ((u 0 + sinh (y 0) * cosh (y 0) * (c * u 2))
      * (v 0 + sinh (y 0) * cosh (y 0) * (c * v 2))
    + sinh (y 0) ^ 2 * cosh (y 0) ^ 2 * (c * u 1) * (c * v 1)) * h2
    - (u 0 * v 0 + cosh (y 0) ^ 2 * (c * u 2) * (c * v 2)) * h1

/-- **The hyperbolic metric in Fermi coordinates.** The pull-back of the hyperbolic metric
`dr² + e^{2r} (dx² + dy²)` of horospherical coordinates by the change of coordinates `fermiHoro c`
is the metric `dr² + c² sinh² r dx² + c² cosh² r dy²`. -/
theorem warpedMetric_fermiHoro (c : ℝ) (y u v : E3) :
    warpedMetric Real.exp Real.exp (fermiHoro c y) (fderiv ℝ (fermiHoro c) y u)
        (fderiv ℝ (fermiHoro c) y v) =
      warpedMetric (fun r => c * Real.sinh r) (fun r => c * Real.cosh r) y u v := by
  rw [fderiv_fermiHoro, warpedMetric_fermiHoroDeriv]

/-- Off the axis `r = 0` and for `c ≠ 0` the metric `dr² + c² sinh² r dx² + c² cosh² r dy²` is
definite: it vanishes on `(u, u)` only for `u = 0`. -/
theorem eq_zero_of_warpedMetric_sinh_cosh_eq_zero {c : ℝ} (hc : c ≠ 0) {y : E3} (hy : y 0 ≠ 0)
    {u : E3} (h : warpedMetric (fun r => c * sinh r) (fun r => c * cosh r) y u u = 0) : u = 0 := by
  rw [warpedMetric_apply] at h
  have hs : c * sinh (y 0) ≠ 0 := mul_ne_zero hc (sinh_eq_zero.not.2 hy)
  have hch : c * cosh (y 0) ≠ 0 := mul_ne_zero hc (cosh_pos _).ne'
  have h0 := mul_self_nonneg (u 0)
  have h1 := mul_nonneg (sq_nonneg (c * sinh (y 0))) (mul_self_nonneg (u 1))
  have h2 := mul_nonneg (sq_nonneg (c * cosh (y 0))) (mul_self_nonneg (u 2))
  have e0 : u 0 * u 0 = 0 := by linarith
  have e1 : (c * sinh (y 0)) ^ 2 * (u 1 * u 1) = 0 := by linarith
  have e2 : (c * cosh (y 0)) ^ 2 * (u 2 * u 2) = 0 := by linarith
  ext i
  fin_cases i
  · exact mul_self_eq_zero.1 e0
  · exact mul_self_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left (pow_ne_zero 2 hs))
  · exact mul_self_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left (pow_ne_zero 2 hch))

/-- Off the axis `r = 0` and for `c ≠ 0` the derivative of `fermiHoro c` is injective. -/
theorem fermiHoroDeriv_injective {c : ℝ} (hc : c ≠ 0) {y : E3} (hy : y 0 ≠ 0) :
    Function.Injective (fermiHoroDeriv c y) := by
  intro u v huv
  have h0 : fermiHoroDeriv c y (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have h1 := warpedMetric_fermiHoroDeriv c y (u - v) (u - v)
  rw [h0] at h1
  have h2 : warpedMetric (fun r => c * sinh r) (fun r => c * cosh r) y (u - v) (u - v) = 0 := by
    rw [← h1]
    simp
  exact sub_eq_zero.1 (eq_zero_of_warpedMetric_sinh_cosh_eq_zero hc hy h2)

/-- Off the axis `r = 0` and for `c ≠ 0`, the derivative of `fermiHoro c` as a linear
equivalence. -/
def fermiHoroDerivEquiv {c : ℝ} (hc : c ≠ 0) {y : E3} (hy : y 0 ≠ 0) : E3 ≃L[ℝ] E3 :=
  (LinearEquiv.ofInjectiveEndo (fermiHoroDeriv c y : E3 →ₗ[ℝ] E3)
    (fermiHoroDeriv_injective hc hy)).toContinuousLinearEquiv

/-- The linear equivalence `fermiHoroDerivEquiv` is the derivative `fermiHoroDeriv`. -/
theorem coe_fermiHoroDerivEquiv {c : ℝ} (hc : c ≠ 0) {y : E3} (hy : y 0 ≠ 0) :
    (fermiHoroDerivEquiv hc hy : E3 →L[ℝ] E3) = fermiHoroDeriv c y := by
  ext u : 1
  exact congrFun (LinearEquiv.coe_ofInjectiveEndo (fermiHoroDeriv c y : E3 →ₗ[ℝ] E3)
    (fermiHoroDeriv_injective hc hy)) u

/-- Off the axis the Fermi coordinates have smooth local inverses. -/
theorem exists_contDiffAt_leftInverse_fermiHoro {c : ℝ} (hc : c ≠ 0) {y : E3} (hy : y 0 ≠ 0) :
    ∃ σ : E3 → E3, ContDiffAt ℝ ∞ σ (fermiHoro c y) ∧ σ (fermiHoro c y) = y ∧
      (∀ᶠ z in 𝓝 (fermiHoro c y), fermiHoro c (σ z) = z) ∧
      ∀ᶠ z in 𝓝 y, σ (fermiHoro c z) = z := by
  have hf : ContDiffAt ℝ ∞ (fermiHoro c) y := (contDiff_fermiHoro c).contDiffAt
  have hf' : HasFDerivAt (fermiHoro c) (fermiHoroDerivEquiv hc hy : E3 →L[ℝ] E3) y := by
    rw [coe_fermiHoroDerivEquiv]
    exact hasFDerivAt_fermiHoro c y
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hf.hasStrictFDerivAt' hf' hn
  exact ⟨hf.localInverse hf' hn, hf.to_localInverse hf' hn, hf.localInverse_apply_image hf' hn,
    hs.eventually_right_inverse, hs.eventually_left_inverse⟩

end Hyperbolic
