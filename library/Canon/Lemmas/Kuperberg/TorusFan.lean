/-
A fan of a solid torus.
-/
import Canon.Kuperberg.Presentation
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A fan of a solid torus

The solid torus of revolution in `ℝ³`, cut along a meridian disc, is spread out by a half space
in such a way that the vertical lines of the half space go around the axis. The direction of the
axis is orthogonal to these lines, so this is a fan for the constant frame whose first vector is
the direction of the axis.

## Main results

* `Kuperberg.isFan_torusFan`: the map `Kuperberg.torusFan` is a fan
  (`Kuperberg.IsPresentedFraming.IsFan`) of the solid torus `Kuperberg.solidTorus` for the
  constant frame `Kuperberg.axisFrame`, with the one disc `Kuperberg.meridianDisc`.
* `Kuperberg.not_isFan_torusFan_tangentFrame`: the same map is not a fan for the constant frame
  `Kuperberg.tangentFrame`, whose first vector has the direction in which the vertical line
  through the point `(0, 0, 1)` goes around the axis.

## Implementation notes

The map `torusFan` is inverted on the open half space by an explicit map: the position in the
meridian disc is read from the distance to the axis and from the height, and the angle about the
axis is the argument of the complex number made of the first two coordinates. This gives the
injectivity of the fan, the invertibility of its differential and its image.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace Kuperberg

/-- The solid torus of revolution about the third axis of `ℝ³`: the points at distance at most
`1` from the circle of radius `2` in the plane of the first two coordinates. -/
def solidTorus : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (√(p 0 ^ 2 + p 1 ^ 2) - 2) ^ 2 + p 2 ^ 2 ≤ 1}

/-- The closure of the complement of the solid torus `Kuperberg.solidTorus`: the points at
distance at least `1` from the circle of radius `2`. -/
def solidTorusExterior : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 1 ≤ (√(p 0 ^ 2 + p 1 ^ 2) - 2) ^ 2 + p 2 ^ 2}

/-- The meridian disc of the solid torus `Kuperberg.solidTorus` in the half plane `p₁ = 0`,
`p₀ < 0`, as a map of the closed unit disc. -/
def meridianDisc (z : closedBall (0 : ℂ) 1) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(2 + (z : ℂ).re), 0, (z : ℂ).im]

/-- The meridian circle of the solid torus `Kuperberg.solidTorus` which bounds the disc
`Kuperberg.meridianDisc`. -/
def meridianCircle (u : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(2 + (u : ℂ).re), 0, (u : ℂ).im]

/-- The map of `ℝ³` which takes the point `(x, y, z)` to the point of the solid torus with the
angle `π (z - 1) / (z + 1)` about the axis and with the position `(x, y) / √(1 + x² + y²)` in
the meridian disc. It takes the half space `z > 0` onto the interior of the solid torus
without the meridian disc at the angle `π`, and its vertical lines to circles about the axis. -/
noncomputable def torusFan (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + v 0 / √(1 + v 0 ^ 2 + v 1 ^ 2)) * Real.cos (Real.pi * (v 2 - 1) / (v 2 + 1)),
    (2 + v 0 / √(1 + v 0 ^ 2 + v 1 ^ 2)) * Real.sin (Real.pi * (v 2 - 1) / (v 2 + 1)),
    v 1 / √(1 + v 0 ^ 2 + v 1 ^ 2)]

/-- The constant frame of `ℝ³` whose vectors are the third, the first and the second vector of
the standard basis: its first vector field is the direction of the axis of the solid torus. -/
noncomputable def axisFrame : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3).symm).toLinearEquiv

/-- The first vector of the frame `Kuperberg.axisFrame` is the third vector of the standard
basis, the direction of the axis. -/
theorem axisFrame_single_zero :
    axisFrame (EuclideanSpace.single 0 1) = EuclideanSpace.single 2 1 :=
  LinearIsometryEquiv.piLpCongrLeft_single (finRotate 3).symm 0 1

/-- The first coordinate of a vector in the frame `Kuperberg.axisFrame` is its third coordinate. -/
theorem axisFrame_symm_apply_zero (w : EuclideanSpace ℝ (Fin 3)) : axisFrame.symm w 0 = w 2 :=
  rfl

/-- The square root of one plus two squares is positive. -/
private lemma sqrt_one_add_pos (x y : ℝ) : 0 < √(1 + x ^ 2 + y ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

/-- The normalised point lies in the open unit disc. -/
private lemma sq_div_sqrt_add_lt_one (x y : ℝ) :
    (x / √(1 + x ^ 2 + y ^ 2)) ^ 2 + (y / √(1 + x ^ 2 + y ^ 2)) ^ 2 < 1 := by
  have h : 0 < 1 + x ^ 2 + y ^ 2 := by positivity
  rw [div_pow, div_pow, Real.sq_sqrt h.le, ← add_div, div_lt_one h]
  linarith

/-- A normalised coordinate is less than one in absolute value. -/
private lemma abs_div_sqrt_lt_one (x y : ℝ) : |x / √(1 + x ^ 2 + y ^ 2)| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one]
  nlinarith [sq_div_sqrt_add_lt_one x y, sq_nonneg (y / √(1 + x ^ 2 + y ^ 2))]

/-- The angle of a positive height is strictly between `-π` and `π`. -/
private lemma angle_mem {t : ℝ} (ht : 0 < t) :
    Real.pi * (t - 1) / (t + 1) ∈ Ioo (-Real.pi) Real.pi := by
  have hπ := Real.pi_pos
  have h1 : 0 < t + 1 := by linarith
  constructor
  · rw [lt_div_iff₀ h1]; nlinarith
  · rw [div_lt_iff₀ h1]; nlinarith

/-- The first coordinate of the fan. -/
private lemma torusFan_apply_zero (v : EuclideanSpace ℝ (Fin 3)) :
    torusFan v 0 = (2 + v 0 / √(1 + v 0 ^ 2 + v 1 ^ 2)) *
      Real.cos (Real.pi * (v 2 - 1) / (v 2 + 1)) := by
  simp [torusFan]

/-- The second coordinate of the fan. -/
private lemma torusFan_apply_one (v : EuclideanSpace ℝ (Fin 3)) :
    torusFan v 1 = (2 + v 0 / √(1 + v 0 ^ 2 + v 1 ^ 2)) *
      Real.sin (Real.pi * (v 2 - 1) / (v 2 + 1)) := by
  simp [torusFan]

/-- The third coordinate of the fan. -/
private lemma torusFan_apply_two (v : EuclideanSpace ℝ (Fin 3)) :
    torusFan v 2 = v 1 / √(1 + v 0 ^ 2 + v 1 ^ 2) := by
  simp [torusFan]

/-- The distance of the fan from the axis. -/
private lemma sqrt_torusFan (v : EuclideanSpace ℝ (Fin 3)) :
    √(torusFan v 0 ^ 2 + torusFan v 1 ^ 2) = 2 + v 0 / √(1 + v 0 ^ 2 + v 1 ^ 2) := by
  have ha := abs_lt.1 (abs_div_sqrt_lt_one (v 0) (v 1))
  rw [torusFan_apply_zero, torusFan_apply_one, mul_pow, mul_pow, ← mul_add,
    Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq (by linarith)]

/-- A left inverse of `Kuperberg.torusFan` on the open half space `v₂ > 0`. -/
private noncomputable def torusFanInv (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(√(p 0 ^ 2 + p 1 ^ 2) - 2) / √(1 - (√(p 0 ^ 2 + p 1 ^ 2) - 2) ^ 2 - p 2 ^ 2),
    p 2 / √(1 - (√(p 0 ^ 2 + p 1 ^ 2) - 2) ^ 2 - p 2 ^ 2),
    (Real.pi + Complex.arg ⟨p 0, p 1⟩) / (Real.pi - Complex.arg ⟨p 0, p 1⟩)]

/-- The first coordinate of the inverse. -/
private lemma torusFanInv_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    torusFanInv p 0 =
      (√(p 0 ^ 2 + p 1 ^ 2) - 2) / √(1 - (√(p 0 ^ 2 + p 1 ^ 2) - 2) ^ 2 - p 2 ^ 2) := by
  simp [torusFanInv]

/-- The second coordinate of the inverse. -/
private lemma torusFanInv_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    torusFanInv p 1 = p 2 / √(1 - (√(p 0 ^ 2 + p 1 ^ 2) - 2) ^ 2 - p 2 ^ 2) := by
  simp [torusFanInv]

/-- The third coordinate of the inverse. -/
private lemma torusFanInv_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    torusFanInv p 2 =
      (Real.pi + Complex.arg ⟨p 0, p 1⟩) / (Real.pi - Complex.arg ⟨p 0, p 1⟩) := by
  simp [torusFanInv]

/-- The radial factor at a point of the fan. -/
private lemma sqrt_one_sub_torusFan (v : EuclideanSpace ℝ (Fin 3)) :
    √(1 - (√(torusFan v 0 ^ 2 + torusFan v 1 ^ 2) - 2) ^ 2 - torusFan v 2 ^ 2) =
      (√(1 + v 0 ^ 2 + v 1 ^ 2))⁻¹ := by
  have hρ := sqrt_one_add_pos (v 0) (v 1)
  have hρ2 : √(1 + v 0 ^ 2 + v 1 ^ 2) ^ 2 = 1 + v 0 ^ 2 + v 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [sqrt_torusFan, torusFan_apply_two]
  have : 1 - (2 + v 0 / √(1 + v 0 ^ 2 + v 1 ^ 2) - 2) ^ 2 - (v 1 / √(1 + v 0 ^ 2 + v 1 ^ 2)) ^ 2 =
      ((√(1 + v 0 ^ 2 + v 1 ^ 2))⁻¹) ^ 2 := by
    field_simp
    rw [hρ2]
    ring
  rw [this, Real.sqrt_sq (inv_nonneg.2 hρ.le)]

/-- The argument of a point in polar form. -/
private lemma arg_mk_mul_cos_sin {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    Complex.arg ⟨r * Real.cos θ, r * Real.sin θ⟩ = θ := by
  have h : (⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ) =
      ↑r * (Complex.cos ↑θ + Complex.sin ↑θ * Complex.I) := by
    apply Complex.ext <;>
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_im]
  rw [h, Complex.arg_mul_cos_add_sin_mul_I hr hθ]

/-- The argument of the fan is the angle of the height. -/
private lemma arg_torusFan {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < v 2) :
    Complex.arg ⟨torusFan v 0, torusFan v 1⟩ = Real.pi * (v 2 - 1) / (v 2 + 1) := by
  have ha := abs_lt.1 (abs_div_sqrt_lt_one (v 0) (v 1))
  have hθ := angle_mem hv
  rw [torusFan_apply_zero, torusFan_apply_one]
  exact arg_mk_mul_cos_sin (by linarith) ⟨hθ.1, hθ.2.le⟩

/-- The inverse undoes the fan on the half space. -/
private lemma torusFanInv_torusFan {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < v 2) :
    torusFanInv (torusFan v) = v := by
  have hρ := sqrt_one_add_pos (v 0) (v 1)
  have hπ := Real.pi_pos
  ext i
  fin_cases i
  · simp only [torusFanInv, Fin.zero_eta, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero]
    rw [sqrt_one_sub_torusFan, sqrt_torusFan]
    field_simp
    ring
  · simp only [torusFanInv, Fin.mk_one, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [sqrt_one_sub_torusFan, torusFan_apply_two]
    field_simp
  · simp only [torusFanInv, Fin.reduceFinMk, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val]
    rw [arg_torusFan hv]
    have h1 : Real.pi + Real.pi * (v 2 - 1) / (v 2 + 1) = 2 * Real.pi * v 2 / (v 2 + 1) := by
      field_simp
      ring
    have h2 : Real.pi - Real.pi * (v 2 - 1) / (v 2 + 1) = 2 * Real.pi / (v 2 + 1) := by
      field_simp
      ring
    rw [h1, h2]
    field_simp

/-- The fan undoes the inverse on the cut open torus. -/
private lemma torusFan_torusFanInv {p : EuclideanSpace ℝ (Fin 3)}
    (hp : (√(p 0 ^ 2 + p 1 ^ 2) - 2) ^ 2 + p 2 ^ 2 < 1) (hslit : ¬(p 0 < 0 ∧ p 1 = 0)) :
    0 < torusFanInv p 2 ∧ torusFan (torusFanInv p) = p := by
  have hnorm : ‖(⟨p 0, p 1⟩ : ℂ)‖ = √(p 0 ^ 2 + p 1 ^ 2) := Complex.norm_eq_sqrt_sq_add_sq _
  have hcos : √(p 0 ^ 2 + p 1 ^ 2) * Real.cos (Complex.arg ⟨p 0, p 1⟩) = p 0 := by
    rw [← hnorm]
    exact Complex.norm_mul_cos_arg _
  have hsin : √(p 0 ^ 2 + p 1 ^ 2) * Real.sin (Complex.arg ⟨p 0, p 1⟩) = p 1 := by
    rw [← hnorm]
    exact Complex.norm_mul_sin_arg _
  clear hnorm
  have hθ1 : -Real.pi < Complex.arg ⟨p 0, p 1⟩ := Complex.neg_pi_lt_arg _
  have hθ2 : Complex.arg ⟨p 0, p 1⟩ < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hslit (Complex.arg_eq_pi_iff.1 h)
  have h0 : torusFanInv p 0 =
      (√(p 0 ^ 2 + p 1 ^ 2) - 2) / √(1 - (√(p 0 ^ 2 + p 1 ^ 2) - 2) ^ 2 - p 2 ^ 2) := by
    simp [torusFanInv]
  have h1 : torusFanInv p 1 = p 2 / √(1 - (√(p 0 ^ 2 + p 1 ^ 2) - 2) ^ 2 - p 2 ^ 2) := by
    simp [torusFanInv]
  have h2 : torusFanInv p 2 =
      (Real.pi + Complex.arg ⟨p 0, p 1⟩) / (Real.pi - Complex.arg ⟨p 0, p 1⟩) := by
    simp [torusFanInv]
  generalize Complex.arg ⟨p 0, p 1⟩ = θ at *
  generalize √(p 0 ^ 2 + p 1 ^ 2) = r at *
  have hρpos : 0 < √(1 - (r - 2) ^ 2 - p 2 ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hρ2 : √(1 - (r - 2) ^ 2 - p 2 ^ 2) ^ 2 = 1 - (r - 2) ^ 2 - p 2 ^ 2 :=
    Real.sq_sqrt (by linarith)
  generalize √(1 - (r - 2) ^ 2 - p 2 ^ 2) = ρ at *
  have hsq : √(1 + ((r - 2) / ρ) ^ 2 + (p 2 / ρ) ^ 2) = ρ⁻¹ := by
    have : 1 + ((r - 2) / ρ) ^ 2 + (p 2 / ρ) ^ 2 = ρ⁻¹ ^ 2 := by
      field_simp
      rw [hρ2]
      ring
    rw [this, Real.sqrt_sq (inv_nonneg.2 hρpos.le)]
  have hang : Real.pi * ((Real.pi + θ) / (Real.pi - θ) - 1) / ((Real.pi + θ) / (Real.pi - θ) + 1) =
      θ := by
    have : Real.pi - θ ≠ 0 := by linarith
    have hπ := Real.pi_pos
    field_simp
    ring
  refine ⟨by rw [h2]; exact div_pos (by linarith) (by linarith), ?_⟩
  ext i
  fin_cases i
  · show torusFan (torusFanInv p) 0 = p 0
    rw [torusFan_apply_zero, h0, h1, h2, hsq, hang, ← hcos]
    field_simp
    ring
  · show torusFan (torusFanInv p) 1 = p 1
    rw [torusFan_apply_one, h0, h1, h2, hsq, hang, ← hsin]
    field_simp
    ring
  · show torusFan (torusFanInv p) 2 = p 2
    rw [torusFan_apply_two, h0, h1, hsq]
    field_simp

/-- The fan is smooth above height minus one. -/
private lemma contDiffOn_torusFan : ContDiffOn ℝ ∞ torusFan {v | -1 < v 2} := by
  intro v hv
  have hv' : v 2 + 1 ≠ 0 := by
    have : -1 < v 2 := hv
    linarith
  have hρ : (1 : ℝ) + v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by positivity
  have hρ' : √(1 + v 0 ^ 2 + v 1 ^ 2) ≠ 0 := (sqrt_one_add_pos _ _).ne'
  refine ContDiffAt.contDiffWithinAt (contDiffAt_euclidean.2 fun i => ?_)
  fin_cases i
  · show ContDiffAt ℝ ∞ (fun x => torusFan x 0) v
    simp only [torusFan_apply_zero]
    fun_prop (disch := assumption)
  · show ContDiffAt ℝ ∞ (fun x => torusFan x 1) v
    simp only [torusFan_apply_one]
    fun_prop (disch := assumption)
  · show ContDiffAt ℝ ∞ (fun x => torusFan x 2) v
    simp only [torusFan_apply_two]
    fun_prop (disch := assumption)

/-- The argument is differentiable off the slit. -/
private lemma differentiableAt_arg_mk {p : EuclideanSpace ℝ (Fin 3)}
    (hp : (⟨p 0, p 1⟩ : ℂ) ∈ Complex.slitPlane) :
    DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) => Complex.arg ⟨q 0, q 1⟩) p := by
  have h1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) => (⟨q 0, q 1⟩ : ℂ)) p := by
    have : (fun q : EuclideanSpace ℝ (Fin 3) => (⟨q 0, q 1⟩ : ℂ)) =
        fun q => Complex.equivRealProdCLM.symm (q 0, q 1) := rfl
    rw [this]
    fun_prop
  have h2 := Complex.imCLM.differentiableAt.comp p
    ((Complex.hasStrictFDerivAt_log_real hp).differentiableAt.comp p h1)
  simpa [Function.comp_def, Complex.log_im] using h2


/-- An upper half space is open. -/
private lemma isOpen_setOf_lt_apply_two (c : ℝ) :
    IsOpen {v : EuclideanSpace ℝ (Fin 3) | c < v 2} :=
  isOpen_lt continuous_const (by fun_prop)

/-- The fan is differentiable above height minus one. -/
private lemma differentiableAt_torusFan {v : EuclideanSpace ℝ (Fin 3)} (hv : -1 < v 2) :
    DifferentiableAt ℝ torusFan v :=
  (contDiffOn_torusFan.contDiffAt ((isOpen_setOf_lt_apply_two (-1)).mem_nhds hv)).differentiableAt
    (by simp)

/-- The inverse is differentiable on the image of the half space. -/
private lemma differentiableAt_torusFanInv {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < v 2) :
    DifferentiableAt ℝ torusFanInv (torusFan v) := by
  have ha := abs_lt.1 (abs_div_sqrt_lt_one (v 0) (v 1))
  have hθ := angle_mem hv
  have hρ := sqrt_one_add_pos (v 0) (v 1)
  have hr : torusFan v 0 ^ 2 + torusFan v 1 ^ 2 ≠ 0 := by
    intro h
    have := sqrt_torusFan v
    rw [h, Real.sqrt_zero] at this
    linarith
  have hden : √(1 - (√(torusFan v 0 ^ 2 + torusFan v 1 ^ 2) - 2) ^ 2 - torusFan v 2 ^ 2) ≠ 0 := by
    rw [sqrt_one_sub_torusFan]
    exact inv_ne_zero hρ.ne'
  have hden' : 1 - (√(torusFan v 0 ^ 2 + torusFan v 1 ^ 2) - 2) ^ 2 - torusFan v 2 ^ 2 ≠ 0 := by
    intro h
    rw [h, Real.sqrt_zero] at hden
    exact hden rfl
  have hslit : (⟨torusFan v 0, torusFan v 1⟩ : ℂ) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨by rw [arg_torusFan hv]; exact hθ.2.ne, fun h => hr ?_⟩
    have h0 : torusFan v 0 = 0 := congrArg Complex.re h
    have h1 : torusFan v 1 = 0 := congrArg Complex.im h
    rw [h0, h1]
    ring
  have harg := differentiableAt_arg_mk hslit
  have hπ : Real.pi - Complex.arg ⟨torusFan v 0, torusFan v 1⟩ ≠ 0 := by
    rw [arg_torusFan hv]
    linarith [hθ.2]
  refine differentiableAt_euclidean.2 fun i => ?_
  fin_cases i
  · show DifferentiableAt ℝ (fun p => torusFanInv p 0) (torusFan v)
    simp only [torusFanInv_apply_zero]
    fun_prop (disch := assumption)
  · show DifferentiableAt ℝ (fun p => torusFanInv p 1) (torusFan v)
    simp only [torusFanInv_apply_one]
    fun_prop (disch := assumption)
  · show DifferentiableAt ℝ (fun p => torusFanInv p 2) (torusFan v)
    simp only [torusFanInv_apply_two, div_eq_mul_inv]
    exact (harg.const_add Real.pi).mul ((harg.const_sub Real.pi).inv hπ)

/-- The derivative of the fan is bijective on the half space. -/
private lemma bijective_fderiv_torusFan {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < v 2) :
    Function.Bijective (fderiv ℝ torusFan v) := by
  have hcomp : fderiv ℝ (torusFanInv ∘ torusFan) v = ContinuousLinearMap.id ℝ _ := by
    have : torusFanInv ∘ torusFan =ᶠ[𝓝 v] id := by
      filter_upwards [(isOpen_setOf_lt_apply_two 0).mem_nhds hv] with w hw
        using torusFanInv_torusFan hw
    rw [this.fderiv_eq, fderiv_id]
  rw [fderiv_comp v (differentiableAt_torusFanInv hv)
    (differentiableAt_torusFan (by linarith))] at hcomp
  have hinj : Function.Injective (fderiv ℝ torusFan v) :=
    Function.LeftInverse.injective (g := fderiv ℝ torusFanInv (torusFan v)) fun x => by
      simpa using DFunLike.congr_fun hcomp x
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ torusFan v).toLinearMap)).1 hinj⟩

/-- The vertical direction has no component along the axis. -/
private lemma fderiv_torusFan_single_two {v : EuclideanSpace ℝ (Fin 3)} (hv : -1 < v 2) :
    fderiv ℝ torusFan v (EuclideanSpace.single 2 1) 2 = 0 := by
  have h1 : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) ∘ torusFan)
      ((EuclideanSpace.proj 2).comp (fderiv ℝ torusFan v)) v :=
    (EuclideanSpace.proj 2).hasFDerivAt.comp v
      (differentiableAt_torusFan hv).hasFDerivAt
  have h2 : HasDerivAt
      (fun t : ℝ => EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
        (torusFan (v + t • EuclideanSpace.single 2 1)))
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
        (fderiv ℝ torusFan v (EuclideanSpace.single 2 1))) 0 :=
    h1.hasLineDerivAt (EuclideanSpace.single 2 1)
  have h3 : (fun t : ℝ => EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
      (torusFan (v + t • EuclideanSpace.single 2 1))) = fun _ => torusFan v 2 := by
    funext t
    simp [torusFan_apply_two]
  rw [h3] at h2
  simpa using h2.unique (hasDerivAt_const _ _)


/-- The first coordinate of the meridian disc. -/
private lemma meridianDisc_apply_zero (z : closedBall (0 : ℂ) 1) :
    meridianDisc z 0 = -(2 + (z : ℂ).re) := by
  simp [meridianDisc]

/-- The meridian disc has second coordinate zero. -/
private lemma meridianDisc_apply_one (z : closedBall (0 : ℂ) 1) : meridianDisc z 1 = 0 := by
  simp [meridianDisc]

/-- The third coordinate of the meridian disc. -/
private lemma meridianDisc_apply_two (z : closedBall (0 : ℂ) 1) :
    meridianDisc z 2 = (z : ℂ).im := by
  simp [meridianDisc]

/-- Points of the closed disc have norm at most one. -/
private lemma norm_le_one_of_mem (z : closedBall (0 : ℂ) 1) : ‖(z : ℂ)‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 z.2

/-- The radius of a point of the meridian disc is positive. -/
private lemma two_add_re_pos (z : closedBall (0 : ℂ) 1) : 0 < 2 + (z : ℂ).re := by
  have := (abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans (norm_le_one_of_mem z))).1
  linarith

/-- The squared distance from the core is the squared norm. -/
private lemma radius_meridianDisc (z : closedBall (0 : ℂ) 1) :
    (√(meridianDisc z 0 ^ 2 + meridianDisc z 1 ^ 2) - 2) ^ 2 + meridianDisc z 2 ^ 2 =
      ‖(z : ℂ)‖ ^ 2 := by
  rw [meridianDisc_apply_zero, meridianDisc_apply_one, meridianDisc_apply_two,
    show (-(2 + (z : ℂ).re)) ^ 2 + 0 ^ 2 = (2 + (z : ℂ).re) ^ 2 by ring,
    Real.sqrt_sq (two_add_re_pos z).le, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The meridian disc is embedded. -/
private lemma isEmbedding_meridianDisc : Topology.IsEmbedding meridianDisc := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine (Continuous.isClosedEmbedding ?_ fun z w h => ?_).isEmbedding
  · unfold meridianDisc
    fun_prop
  · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simp only [meridianDisc_apply_zero, meridianDisc_apply_two] at h0 h2
    exact Subtype.ext (Complex.ext (by linarith) h2)

/-- The meridian disc lies in the solid torus. -/
private lemma range_meridianDisc_subset : range meridianDisc ⊆ solidTorus := by
  rintro _ ⟨z, rfl⟩
  show (√(meridianDisc z 0 ^ 2 + meridianDisc z 1 ^ 2) - 2) ^ 2 + meridianDisc z 2 ^ 2 ≤ 1
  rw [radius_meridianDisc]
  exact pow_le_one₀ (norm_nonneg _) (norm_le_one_of_mem z)

/-- Only the rim of the meridian disc lies in the exterior. -/
private lemma meridianDisc_mem_solidTorusExterior_iff (z : closedBall (0 : ℂ) 1) :
    meridianDisc z ∈ solidTorusExterior ↔ ‖(z : ℂ)‖ = 1 := by
  show 1 ≤ (√(meridianDisc z 0 ^ 2 + meridianDisc z 1 ^ 2) - 2) ^ 2 + meridianDisc z 2 ^ 2 ↔ _
  rw [radius_meridianDisc]
  have h1 := norm_le_one_of_mem z
  have h0 := norm_nonneg (z : ℂ)
  constructor
  · intro h
    nlinarith
  · intro h
    rw [h]
    norm_num

/-- The points of the solid torus in the half plane of the meridian disc are points of the disc. -/
private lemma mem_range_meridianDisc {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ solidTorus)
    (h0 : p 0 < 0) (h1 : p 1 = 0) : p ∈ range meridianDisc := by
  have hrad : (√(p 0 ^ 2 + p 1 ^ 2) - 2) ^ 2 + p 2 ^ 2 ≤ 1 := hp
  have hr : √(p 0 ^ 2 + p 1 ^ 2) = -p 0 := by
    rw [h1, show p 0 ^ 2 + 0 ^ 2 = (-p 0) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  rw [hr] at hrad
  refine ⟨⟨⟨-p 0 - 2, p 2⟩, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq]
    exact Real.sqrt_le_one.2 hrad
  · ext i
    fin_cases i
    · show meridianDisc _ 0 = p 0
      rw [meridianDisc_apply_zero]
      ring
    · show meridianDisc _ 1 = p 1
      rw [meridianDisc_apply_one, h1]
    · show meridianDisc _ 2 = p 2
      rw [meridianDisc_apply_two]

/-- The meridian disc is smooth and transverse to the boundary of the solid torus: rotations about
the axis move it. -/
private lemma isNeatAt_meridianDisc (z : closedBall (0 : ℂ) 1) :
    IsPresentedFraming.IsNeatAt (𝓡 3) solidTorus solidTorusExterior (range meridianDisc)
      (meridianDisc z) := by
  have hz0 : meridianDisc z 0 < 0 := by
    rw [meridianDisc_apply_zero]
    linarith [two_add_re_pos z]
  let π : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  refine ⟨π, π.contMDiff.contMDiffAt, fun h => ?_, ?_, fun hz => ⟨fun t => !₂[meridianDisc z 0 *
    Real.cos t, meridianDisc z 0 * Real.sin t, meridianDisc z 2], ?_, fun t => ?_, ?_, ?_⟩⟩
  · rw [mfderiv_eq_fderiv, π.fderiv] at h
    have h' : π (EuclideanSpace.single 1 1) = 0 :=
      congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => T (EuclideanSpace.single 1 1)) h
    simp [π] at h'
  · filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.eventually
      (Iio_mem_nhds hz0)] with q hq hqB
    refine ⟨?_, fun h => mem_range_meridianDisc hqB hq h⟩
    rintro ⟨w, rfl⟩
    exact meridianDisc_apply_one w
  · refine contMDiff_iff_contDiff.2 (contDiff_euclidean.2 fun i => ?_)
    fin_cases i
    exacts [contDiff_const.mul Real.contDiff_cos, contDiff_const.mul Real.contDiff_sin,
      contDiff_const]
  · have e : (meridianDisc z 0 * Real.cos t) ^ 2 + (meridianDisc z 0 * Real.sin t) ^ 2 =
        meridianDisc z 0 ^ 2 + meridianDisc z 1 ^ 2 := by
      rw [meridianDisc_apply_one]
      linear_combination meridianDisc z 0 ^ 2 * Real.cos_sq_add_sin_sq t
    have h : (√((meridianDisc z 0 * Real.cos t) ^ 2 + (meridianDisc z 0 * Real.sin t) ^ 2) -
        2) ^ 2 + meridianDisc z 2 ^ 2 = 1 := by
      rw [e, radius_meridianDisc, (meridianDisc_mem_solidTorusExterior_iff z).1 hz, one_pow]
    exact ⟨h.le, h.ge⟩
  · ext i
    fin_cases i <;> simp [meridianDisc_apply_one]
  · have h : HasDerivAt (π ∘ fun t => (!₂[meridianDisc z 0 * Real.cos t,
        meridianDisc z 0 * Real.sin t, meridianDisc z 2] : EuclideanSpace ℝ (Fin 3)))
        (meridianDisc z 0 * Real.cos 0) 0 := (Real.hasDerivAt_sin 0).const_mul _
    rw [h.deriv, Real.cos_zero, mul_one]
    exact hz0.ne

/-- The half space fills the solid torus off the exterior and the disc. -/
private lemma image_torusFan_pos :
    torusFan '' {v | 0 < v 2} = (solidTorus \ solidTorusExterior) \ range meridianDisc := by
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    have hrad : (√(torusFan v 0 ^ 2 + torusFan v 1 ^ 2) - 2) ^ 2 + torusFan v 2 ^ 2 < 1 := by
      rw [sqrt_torusFan, torusFan_apply_two, add_sub_cancel_left]
      exact sq_div_sqrt_add_lt_one _ _
    refine ⟨⟨hrad.le, not_le.2 hrad⟩, ?_⟩
    rintro ⟨z, hz⟩
    have hθ := angle_mem hv
    have ha := abs_lt.1 (abs_div_sqrt_lt_one (v 0) (v 1))
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hz
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hz
    simp only [torusFan_apply_zero, torusFan_apply_one, meridianDisc_apply_zero,
      meridianDisc_apply_one] at h0 h1
    have hsin : Real.sin (Real.pi * (v 2 - 1) / (v 2 + 1)) = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · linarith
      · exact h
    rw [(Real.sin_eq_zero_iff_of_lt_of_lt hθ.1 hθ.2).1 hsin, Real.cos_zero, mul_one] at h0
    have := two_add_re_pos z
    linarith
  · rintro p ⟨⟨hp1, hp2⟩, hp3⟩
    obtain ⟨hpos, heq⟩ := torusFan_torusFanInv (not_le.1 hp2) fun h : p 0 < 0 ∧ p 1 = 0 =>
      hp3 (mem_range_meridianDisc hp1 h.1 h.2)
    exact ⟨torusFanInv p, hpos, heq⟩

/-- The plane goes into the meridian disc. -/
private lemma image_torusFan_zero : torusFan '' {v | v 2 = 0} ⊆ range meridianDisc := by
  rintro _ ⟨v, hv, rfl⟩
  have hv' : v 2 = 0 := hv
  refine ⟨⟨⟨v 0 / √(1 + v 0 ^ 2 + v 1 ^ 2), v 1 / √(1 + v 0 ^ 2 + v 1 ^ 2)⟩, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq]
    exact Real.sqrt_le_one.2 (sq_div_sqrt_add_lt_one _ _).le
  · have hθ : Real.pi * (v 2 - 1) / (v 2 + 1) = -Real.pi := by
      rw [hv']
      ring
    ext i
    fin_cases i
    · show meridianDisc _ 0 = torusFan v 0
      rw [meridianDisc_apply_zero, torusFan_apply_zero, hθ, Real.cos_neg, Real.cos_pi]
      ring
    · show meridianDisc _ 1 = torusFan v 1
      rw [meridianDisc_apply_one, torusFan_apply_one, hθ, Real.sin_neg, Real.sin_pi]
      ring
    · show meridianDisc _ 2 = torusFan v 2
      rw [meridianDisc_apply_two, torusFan_apply_two]


/-- The inversion is an involution off zero. -/
private lemma fanInversion_fanInversion {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    IsPresentedFraming.fanInversion (IsPresentedFraming.fanInversion v) = v := by
  have happ : ∀ w : EuclideanSpace ℝ (Fin 3),
      IsPresentedFraming.fanInversion w 0 = (‖w‖ ^ 2)⁻¹ * -w 0 ∧
      IsPresentedFraming.fanInversion w 1 = (‖w‖ ^ 2)⁻¹ * w 1 ∧
      IsPresentedFraming.fanInversion w 2 = (‖w‖ ^ 2)⁻¹ * w 2 := fun w => by
    simp [IsPresentedFraming.fanInversion]
  have hsq : ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := fun w => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  have hnorm : ‖IsPresentedFraming.fanInversion v‖ ^ 2 = (‖v‖ ^ 2)⁻¹ := by
    rw [hsq (IsPresentedFraming.fanInversion v), (happ v).1, (happ v).2.1, (happ v).2.2]
    have h := hsq v
    field_simp
    linarith
  ext i
  fin_cases i
  · show IsPresentedFraming.fanInversion (IsPresentedFraming.fanInversion v) 0 = v 0
    rw [(happ _).1, hnorm, (happ v).1]
    field_simp
  · show IsPresentedFraming.fanInversion (IsPresentedFraming.fanInversion v) 1 = v 1
    rw [(happ _).2.1, hnorm, (happ v).2.1]
    field_simp
  · show IsPresentedFraming.fanInversion (IsPresentedFraming.fanInversion v) 2 = v 2
    rw [(happ _).2.2, hnorm, (happ v).2.2]
    field_simp

/-- The derivative along a vertical line. -/
private lemma hasDerivAt_torusFan_line {v : EuclideanSpace ℝ (Fin 3)} (hv : -1 < v 2)
    (i : Fin 3) :
    HasDerivAt (fun t : ℝ => torusFan (v + t • EuclideanSpace.single 2 1) i)
      (fderiv ℝ torusFan v (EuclideanSpace.single 2 1) i) 0 := by
  have h1 : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) i ∘ torusFan)
      ((EuclideanSpace.proj i).comp (fderiv ℝ torusFan v)) v :=
    (EuclideanSpace.proj i).hasFDerivAt.comp v (differentiableAt_torusFan hv).hasFDerivAt
  exact h1.hasLineDerivAt (EuclideanSpace.single 2 1)

/-- Points of the plane have height zero. -/
private lemma planeMap_apply_two (p : EuclideanSpace ℝ (Fin 2)) :
    (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by simp

/-- The inclusion of the plane is smooth. -/
private lemma contDiff_planeIncl :
    ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => (!₂[q 0, q 1, 0] : EuclideanSpace ℝ (Fin 3)) :=
  contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff,
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff,
      contDiff_const]

/-- At height zero the vertical direction moves across the disc. -/
private lemma fderiv_torusFan_single_two_one {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) :
    fderiv ℝ torusFan v (EuclideanSpace.single 2 1) 1 ≠ 0 := by
  have ha := abs_lt.1 (abs_div_sqrt_lt_one (v 0) (v 1))
  have hθ : HasDerivAt (fun t : ℝ => Real.pi * (t - 1) / (t + 1)) (2 * Real.pi) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).sub_const 1).const_mul Real.pi).fun_div
      ((hasDerivAt_id (0 : ℝ)).add_const 1) (by norm_num)).congr_deriv (by norm_num; ring)
  have h := hasDerivAt_torusFan_line (v := v) (by linarith) 1
  have h3 : (fun t : ℝ => torusFan (v + t • EuclideanSpace.single 2 1) 1) =
      fun t => (2 + v 0 / √(1 + v 0 ^ 2 + v 1 ^ 2)) *
        Real.sin (Real.pi * (t - 1) / (t + 1)) := by
    funext t
    simp [torusFan_apply_one, hv]
  rw [h3] at h
  rw [h.unique (hθ.sin.const_mul _)]
  norm_num [Real.pi_ne_zero]
  linarith

/-- The restriction to the plane has injective derivative. -/
private lemma planeInjective {p : EuclideanSpace ℝ (Fin 2)} {w : EuclideanSpace ℝ (Fin 2)}
    (h : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) => torusFan !₂[q 0, q 1, 0]) p w = 0) :
    w = 0 := by
  set P := fun q : EuclideanSpace ℝ (Fin 2) => torusFan !₂[q 0, q 1, 0] with hP
  set L := fun q : EuclideanSpace ℝ (Fin 3) => (!₂[(-q 0 - 2) / √(1 - (-q 0 - 2) ^ 2 - q 2 ^ 2),
    q 2 / √(1 - (-q 0 - 2) ^ 2 - q 2 ^ 2)] : EuclideanSpace ℝ (Fin 2)) with hL
  have h0 : ∀ q : EuclideanSpace ℝ (Fin 2),
      P q 0 = -(2 + q 0 / √(1 + q 0 ^ 2 + q 1 ^ 2)) := fun q => by
    simp [hP, torusFan_apply_zero]
  have h2 : ∀ q : EuclideanSpace ℝ (Fin 2), P q 2 = q 1 / √(1 + q 0 ^ 2 + q 1 ^ 2) := fun q => by
    simp [hP, torusFan_apply_two]
  have hden : ∀ q : EuclideanSpace ℝ (Fin 2),
      √(1 - (-P q 0 - 2) ^ 2 - P q 2 ^ 2) = (√(1 + q 0 ^ 2 + q 1 ^ 2))⁻¹ := fun q => by
    have hρ := sqrt_one_add_pos (q 0) (q 1)
    have hρ2 : √(1 + q 0 ^ 2 + q 1 ^ 2) ^ 2 = 1 + q 0 ^ 2 + q 1 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have : 1 - (-P q 0 - 2) ^ 2 - P q 2 ^ 2 = ((√(1 + q 0 ^ 2 + q 1 ^ 2))⁻¹) ^ 2 := by
      rw [h0, h2]
      field_simp
      rw [hρ2]
      ring
    rw [this, Real.sqrt_sq (inv_nonneg.2 hρ.le)]
  have hid : L ∘ P = id := by
    funext q
    have hρ := (sqrt_one_add_pos (q 0) (q 1)).ne'
    ext i
    fin_cases i
    · show (-P q 0 - 2) / √(1 - (-P q 0 - 2) ^ 2 - P q 2 ^ 2) = q 0
      rw [hden, h0]
      field_simp
      ring
    · show P q 2 / √(1 - (-P q 0 - 2) ^ 2 - P q 2 ^ 2) = q 1
      rw [hden, h2]
      field_simp
  have hd : √(1 - (-P p 0 - 2) ^ 2 - P p 2 ^ 2) ≠ 0 := by
    rw [hden]
    exact inv_ne_zero (sqrt_one_add_pos _ _).ne'
  have hd' : 1 - (-P p 0 - 2) ^ 2 - P p 2 ^ 2 ≠ 0 := fun h => hd (by rw [h, Real.sqrt_zero])
  have hLd : DifferentiableAt ℝ L (P p) := by
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i
    · show DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin 3) => (-q 0 - 2) / √(1 - (-q 0 - 2) ^ 2 - q 2 ^ 2)) (P p)
      fun_prop (disch := assumption)
    · show DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin 3) => q 2 / √(1 - (-q 0 - 2) ^ 2 - q 2 ^ 2)) (P p)
      fun_prop (disch := assumption)
  have hPd : DifferentiableAt ℝ P p :=
    (differentiableAt_torusFan (by rw [planeMap_apply_two]; norm_num)).comp p
      (contDiff_planeIncl.differentiable (by simp) p)
  have hc := fderiv_comp p hLd hPd
  rw [hid, fderiv_id] at hc
  have hw := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => T w) hc
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, h, map_zero] at hw
  exact hw

/-- The plane does not move in the second coordinate. -/
private lemma fderiv_planeMap_one (p w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) => torusFan !₂[q 0, q 1, 0]) p w 1 = 0 := by
  have hPd : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin 2) => torusFan !₂[q 0, q 1, 0]) p :=
    (differentiableAt_torusFan (by rw [planeMap_apply_two]; norm_num)).comp p
      (contDiff_planeIncl.differentiable (by simp) p)
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp p hPd.hasFDerivAt
  have h3 : (⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) ∘
      fun q : EuclideanSpace ℝ (Fin 2) => torusFan !₂[q 0, q 1, 0]) = fun _ => (0 : ℝ) := by
    funext q
    simp [torusFan_apply_one]
  rw [h3] at h2
  exact congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => T w)
    (h2.unique (hasFDerivAt_const (0 : ℝ) p))

/-- The velocity of the fan along its lines. -/
private lemma fanVelocity_torusFan (v : EuclideanSpace ℝ (Fin 3)) :
    IsPresentedFraming.fanVelocity (I := 𝓡 3)
        (M := EuclideanSpace ℝ (Fin 3)) (fun _ => axisFrame) torusFan v =
      axisFrame.symm (fderiv ℝ torusFan v (EuclideanSpace.single 2 1)) := by
  change axisFrame.symm (mfderiv (𝓡 3) (𝓡 3) torusFan v (EuclideanSpace.single 2 1)) = _
  rw [mfderiv_eq_fderiv]
  rfl

/-- The fan meets no point of the surface. -/
private lemma torusFan_notMem_solidTorusExterior (v : EuclideanSpace ℝ (Fin 3)) :
    torusFan v ∉ solidTorusExterior := by
  intro h
  have h1 : 1 ≤ (√(torusFan v 0 ^ 2 + torusFan v 1 ^ 2) - 2) ^ 2 + torusFan v 2 ^ 2 := h
  rw [sqrt_torusFan, torusFan_apply_two, add_sub_cancel_left] at h1
  linarith [sq_div_sqrt_add_lt_one (v 0) (v 1)]

/-- The map `Kuperberg.torusFan` is a fan of the solid torus, cut along its meridian disc, for
the constant frame `Kuperberg.axisFrame`. The map `torusFan ∘ fanInversion` stands in the place
of the chart around the point which the fan leaves. -/
theorem isFan_torusFan :
    IsPresentedFraming.IsFan (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
      (fun _ => axisFrame) solidTorus solidTorusExterior (fun _ : Fin 1 => meridianCircle) 1
      (fun w => torusFan (IsPresentedFraming.fanInversion w)) torusFan := by
  simp only [IsPresentedFraming.IsFan, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩
  · exact contDiffOn_torusFan.continuousOn.mono fun v (hv : 0 ≤ v 2) =>
      show -1 < v 2 by linarith
  · exact contMDiffOn_iff_contDiffOn.2 (contDiffOn_torusFan.mono fun v (hv : 0 < v 2) =>
      show -1 < v 2 by linarith)
  · intro v hv w hw h
    rw [← torusFanInv_torusFan hv, ← torusFanInv_torusFan hw, h]
  · intro v hv
    rw [mfderiv_eq_fderiv]
    exact bijective_fderiv_torusFan hv
  · refine ⟨fun _ => meridianDisc, fun _ => ⟨isEmbedding_meridianDisc, range_meridianDisc_subset,
      meridianDisc_mem_solidTorusExterior_iff, fun z u hzu => ?_, isNeatAt_meridianDisc⟩,
      Subsingleton.pairwise, ?_, ?_⟩
    · simp [meridianDisc, meridianCircle, hzu]
    · simpa only [iUnion_const] using image_torusFan_pos
    · simpa only [iUnion_const] using image_torusFan_zero.trans subset_union_right
  · intro v _ hv
    rw [fanInversion_fanInversion]
    rintro rfl
    norm_num at hv
  · intro v hv
    rw [fanVelocity_torusFan, axisFrame_symm_apply_zero,
      fderiv_torusFan_single_two (by linarith), norm_pos_iff]
    intro h
    have h' := (bijective_fderiv_torusFan hv).1
      ((LinearEquiv.map_eq_zero_iff _).1 h |>.trans (map_zero _).symm)
    have := congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a 2) h'
    simp at this
  · intro x hx _
    set a := fderiv ℝ torusFan x (EuclideanSpace.single 2 1) with ha
    have ha1 : a 1 ≠ 0 := fderiv_torusFan_single_two_one hx
    have ha0 : axisFrame.symm a ≠ 0 := fun h => by
      rw [LinearEquiv.map_eq_zero_iff] at h
      exact ha1 (by rw [h]; rfl)
    have hcd : ContinuousAt
        (fun v => fderiv ℝ torusFan v (EuclideanSpace.single 2 1)) x :=
      ((contDiffOn_torusFan.continuousOn_fderiv_of_isOpen (isOpen_setOf_lt_apply_two (-1))
        (by simp)).continuousAt ((isOpen_setOf_lt_apply_two (-1)).mem_nhds
          (show (-1 : ℝ) < x 2 by rw [hx]; norm_num))).clm_apply continuousAt_const
    have hvc : ContinuousAt (fun v => axisFrame.symm
        (fderiv ℝ torusFan v (EuclideanSpace.single 2 1))) x :=
      (LinearMap.continuous_of_finiteDimensional axisFrame.symm.toLinearMap).continuousAt.comp hcd
    refine ⟨‖axisFrame.symm a‖⁻¹ • axisFrame.symm a, ?_, ?_, fun c _ hmem hc0 => ?_,
      fun _ => ⟨?_, fun w r hw => ?_⟩⟩
    · simp only [fanVelocity_torusFan]
      exact ((hvc.norm.inv₀ (norm_ne_zero_iff.2 ha0)).smul hvc).tendsto.mono_left
        nhdsWithin_le_nhds
    · rw [PiLp.smul_apply, axisFrame_symm_apply_zero, ha,
        fderiv_torusFan_single_two (by rw [hx]; norm_num)]
      simp
    · exact absurd (hc0 ▸ (hmem 0).2) (torusFan_notMem_solidTorusExterior x)
    · exact contMDiffAt_iff_contDiffAt.2 (ContDiffAt.comp (g := torusFan) _
        ((contDiffOn_torusFan.contDiffAt ((isOpen_setOf_lt_apply_two (-1)).mem_nhds
          (by simp))).of_le (by simp)) (contDiff_planeIncl.of_le (by simp)).contDiffAt)
    · change axisFrame.symm (mfderiv (𝓡 2) (𝓡 3)
        (fun q : EuclideanSpace ℝ (Fin 2) => torusFan !₂[q 0, q 1, 0]) !₂[x 0, x 1] w) = _ at hw
      rw [mfderiv_eq_fderiv] at hw
      set b := fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) => torusFan !₂[q 0, q 1, 0])
        !₂[x 0, x 1] w with hb
      have h' : axisFrame.symm b = (r * ‖axisFrame.symm a‖⁻¹) • axisFrame.symm a := by
        rw [mul_smul]
        exact hw
      rw [← map_smul] at h'
      have e := axisFrame.symm.injective h'
      have e1 : b 1 = r * ‖axisFrame.symm a‖⁻¹ * a 1 := by rw [e]; rfl
      rw [hb, fderiv_planeMap_one] at e1
      have hr : r * ‖axisFrame.symm a‖⁻¹ = 0 := (mul_eq_zero.1 e1.symm).resolve_right ha1
      rw [hr, zero_smul] at e
      exact planeInjective e
  · have hf := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := meridianCircle 1)
    refine ⟨EuclideanSpace.proj 1, contMDiffAt_iff_contDiffAt.2
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt, fun h => ?_,
      .of_forall fun q hq hqΘ => ?_, fun x _ hx => ?_⟩
    · rw [mfderiv_eq_fderiv, hf.fderiv] at h
      have h1 : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) 1 = (0 : ℝ) :=
        congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (EuclideanSpace.single 1 1)) h
      simp at h1
    · simp only [one_mul, image_torusFan_pos] at hqΘ
      obtain ⟨z, rfl⟩ := not_not.1 fun h => hqΘ ⟨hq, h⟩
      exact meridianDisc_apply_one z
    · have h1 := (meridianDisc_mem_solidTorusExterior_iff ⟨1, by simp⟩).2 (by simp)
      refine absurd ?_ (torusFan_notMem_solidTorusExterior x)
      rw [hx]
      convert h1 using 1
      simp [meridianDisc, meridianCircle]

/-- The constant frame of `ℝ³` whose vectors are the second, the third and the first vector of
the standard basis. -/
noncomputable def tangentFrame : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)).toLinearEquiv

/-- The first vector of the frame `Kuperberg.tangentFrame` is the second vector of the standard
basis. -/
theorem tangentFrame_single_zero :
    tangentFrame (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 :=
  LinearIsometryEquiv.piLpCongrLeft_single (finRotate 3) 0 1

/-- The first coordinate of a vector in the frame `Kuperberg.tangentFrame` is its second
coordinate. -/
theorem tangentFrame_symm_apply_zero (w : EuclideanSpace ℝ (Fin 3)) :
    tangentFrame.symm w 0 = w 1 :=
  rfl

/-- The frame `Kuperberg.tangentFrame` is orthonormal. -/
theorem norm_tangentFrame_symm (w : EuclideanSpace ℝ (Fin 3)) : ‖tangentFrame.symm w‖ = ‖w‖ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)).symm.norm_map w

/-- The angle has derivative `π / 2` at height one. -/
private lemma hasDerivAt_angle :
    HasDerivAt (fun t : ℝ => Real.pi * (1 + t - 1) / (1 + t + 1)) (Real.pi / 2) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Real.pi * (1 + t - 1)) Real.pi 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).sub_const 1).const_mul Real.pi
  have h2 : HasDerivAt (fun t : ℝ => 1 + t + 1) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).add_const 1
  exact (h1.fun_div h2 (by norm_num)).congr_deriv (by norm_num; ring)

/-- At the point `(0, 0, 1)` the vertical line of the half space goes through `torusFan` with
the velocity `(0, π, 0)`. -/
theorem fderiv_torusFan_single_two_self :
    fderiv ℝ torusFan (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) =
      Real.pi • EuclideanSpace.single 1 1 := by
  have hv : (-1 : ℝ) < (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) 2 := by simp
  ext i
  fin_cases i
  · have h := hasDerivAt_torusFan_line hv 0
    have h3 : (fun t : ℝ => torusFan (EuclideanSpace.single 2 1 + t • EuclideanSpace.single 2 1) 0)
        = fun t => 2 * Real.cos (Real.pi * (1 + t - 1) / (1 + t + 1)) := by
      funext t
      simp [torusFan_apply_zero]
    rw [h3] at h
    have h4 := (hasDerivAt_angle.cos).const_mul 2
    have h5 := h.unique h4
    show fderiv ℝ torusFan (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) 0 =
      (Real.pi • EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) 0
    rw [h5]
    simp
  · have h := hasDerivAt_torusFan_line hv 1
    have h3 : (fun t : ℝ => torusFan (EuclideanSpace.single 2 1 + t • EuclideanSpace.single 2 1) 1)
        = fun t => 2 * Real.sin (Real.pi * (1 + t - 1) / (1 + t + 1)) := by
      funext t
      simp [torusFan_apply_one]
    rw [h3] at h
    have h4 := (hasDerivAt_angle.sin).const_mul 2
    have h5 := h.unique h4
    simp only [sub_self, add_zero, mul_zero, zero_div, Real.cos_zero, one_mul] at h5
    show fderiv ℝ torusFan (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) 1 =
      (Real.pi • EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) 1
    rw [h5]
    simp
    ring
  · show fderiv ℝ torusFan (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) 2 =
      (Real.pi • EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) 2
    rw [fderiv_torusFan_single_two (by simp)]
    simp

/-- The map `Kuperberg.torusFan` is not a fan of the solid torus for the constant frame
`Kuperberg.tangentFrame`, whatever the chart: at the point `(0, 0, 1)` the vertical line of the
half space goes through `torusFan` in the direction of the first vector of the frame. -/
theorem not_isFan_torusFan_tangentFrame
    (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ¬IsPresentedFraming.IsFan (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
      (fun _ => tangentFrame) solidTorus solidTorusExterior (fun _ : Fin 1 => meridianCircle) 1
      e torusFan := by
  intro h
  simp only [IsPresentedFraming.IsFan, one_mul] at h
  have hx := h.2.2.2.2.2.2.1 (EuclideanSpace.single 2 1) (by simp)
  change tangentFrame.symm (mfderiv (𝓡 3) (𝓡 3) torusFan (EuclideanSpace.single 2 1)
      (EuclideanSpace.single 2 1)) 0 < ‖tangentFrame.symm (mfderiv (𝓡 3) (𝓡 3) torusFan
      (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1))‖ at hx
  rw [mfderiv_eq_fderiv] at hx
  have e : tangentFrame.symm
      (fderiv ℝ torusFan (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1)) 0 <
      ‖tangentFrame.symm
        (fderiv ℝ torusFan (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1))‖ := hx
  rw [tangentFrame_symm_apply_zero, norm_tangentFrame_symm,
    fderiv_torusFan_single_two_self] at e
  simp [norm_smul, abs_of_pos Real.pi_pos] at e

end Kuperberg
