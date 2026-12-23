/-
An explicit solid torus around the figure-eight knot in the 3-sphere.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A solid torus around the figure-eight knot

The figure-eight knot is the closure of the 3-braid `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹`, the curve
`t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)` of Euclidean 3-space.  Thickening it by
`1 / 4` in the radial and in the vertical direction gives an injective continuous map of the
solid torus `Circle × D²` (`D²` the closed unit disc of `ℂ`), which is carried into the unit
sphere of Euclidean 4-space by
`(x, y, s) ↦ (x / 4, y / 4, s / 4, √(1 - (x² + y² + s²) / 16))`.

* `Knot.FigureEightSolidTorus.tubePoint`: the map of the solid torus into the 3-sphere.
* `Knot.FigureEightSolidTorus.continuous_tubePoint`,
  `Knot.FigureEightSolidTorus.tubePoint_injective`: it is continuous and injective.

The file does not depend on any definition of the library.
-/

noncomputable section

open Complex Metric

namespace Knot.FigureEightSolidTorus

/-- The radial coordinate `2 + Re z² + Re w / 4` of the tube point `(z, w)`. -/
def radial (x : Circle × closedBall (0 : ℂ) 1) : ℝ :=
  2 + ((x.1 : ℂ) ^ 2).re + (x.2 : ℂ).re / 4

/-- The height `Im z⁴ + Im w / 4` of the tube point `(z, w)`. -/
def height (x : Circle × closedBall (0 : ℂ) 1) : ℝ :=
  ((x.1 : ℂ) ^ 4).im + (x.2 : ℂ).im / 4

/-- The horizontal coordinate `(2 + Re z² + Re w / 4) z³ ∈ ℂ` of the tube point `(z, w)`. -/
def horizontal (x : Circle × closedBall (0 : ℂ) 1) : ℂ :=
  (radial x : ℂ) * (x.1 : ℂ) ^ 3

/-- The point `(h/4, t/4, √(1 - (|h|² + t²)/16))` of `ℝ⁴`, `h ∈ ℂ = ℝ²`. -/
def lift (h : ℂ) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[h.re / 4, h.im / 4, t / 4, √(1 - (h.re ^ 2 + h.im ^ 2 + t ^ 2) / 16)]

/-- The lift of a point of the ball of radius `4` lies on the unit sphere. -/
theorem norm_lift {h : ℂ} {t : ℝ} (hs : h.re ^ 2 + h.im ^ 2 + t ^ 2 ≤ 16) :
    ‖lift h t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp only [lift, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (by linarith)]
  ring

/-- The lift is injective. -/
theorem lift_injective {h h' : ℂ} {t t' : ℝ} (e : lift h t = lift h' t') :
    h = h' ∧ t = t' := by
  have e0 := congrArg (fun v => v 0) e
  have e1 := congrArg (fun v => v 1) e
  have e2 := congrArg (fun v => v 2) e
  simp only [lift, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at e0 e1 e2
  exact ⟨Complex.ext (by linarith) (by linarith), by linarith⟩

/-- The real part of a point of the closed unit disc has absolute value at most `1`. -/
theorem abs_re_le {w : ℂ} (hw : ‖w‖ ≤ 1) : |w.re| ≤ 1 := (abs_re_le_norm w).trans hw

/-- The imaginary part of a point of the closed unit disc has absolute value at most `1`. -/
theorem abs_im_le {w : ℂ} (hw : ‖w‖ ≤ 1) : |w.im| ≤ 1 := (abs_im_le_norm w).trans hw

/-- A power of a point of the unit circle has norm `1`. -/
theorem norm_pow_circle (z : Circle) (n : ℕ) : ‖(z : ℂ) ^ n‖ = 1 := by
  rw [norm_pow, Circle.norm_coe, one_pow]

/-- The radial coordinate lies between `3 / 4` and `13 / 4`. -/
theorem radial_bounds (x : Circle × closedBall (0 : ℂ) 1) :
    3 / 4 ≤ radial x ∧ radial x ≤ 13 / 4 := by
  have h1 := abs_re_le (norm_pow_circle x.1 2).le
  have h2 := abs_re_le (mem_closedBall_zero_iff.1 x.2.2)
  rw [abs_le] at h1 h2
  constructor <;> unfold radial <;> linarith

/-- The height has absolute value at most `5 / 4`. -/
theorem abs_height_le (x : Circle × closedBall (0 : ℂ) 1) : |height x| ≤ 5 / 4 := by
  have h1 := abs_im_le (norm_pow_circle x.1 4).le
  have h2 := abs_im_le (mem_closedBall_zero_iff.1 x.2.2)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> unfold height <;> linarith

/-- The horizontal coordinate has modulus the radial coordinate. -/
theorem horizontal_sq (x : Circle × closedBall (0 : ℂ) 1) :
    (horizontal x).re ^ 2 + (horizontal x).im ^ 2 = radial x ^ 2 := by
  have h : ‖horizontal x‖ = |radial x| := by
    rw [horizontal, norm_mul, norm_pow_circle, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h2 := congrArg (· ^ 2) h
  simp only [sq_abs] at h2
  rw [← h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- The points `(horizontal, height)` lie in the ball of radius `4`. -/
theorem sum_sq_le (x : Circle × closedBall (0 : ℂ) 1) :
    (horizontal x).re ^ 2 + (horizontal x).im ^ 2 + height x ^ 2 ≤ 16 := by
  rw [horizontal_sq]
  obtain ⟨h1, h2⟩ := radial_bounds x
  have h3 := abs_height_le x
  have h4 : height x ^ 2 ≤ (5 / 4) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  nlinarith

/-- The algebraic core of injectivity: two strands of the closed braid `(Re z², Im z⁴)` at the
same angle (`z' = ζ z`, `ζ` a primitive cube root of unity, `ζ = p + iq`) are at distance
`≥ √21/4`, so their `1/4`-thickenings do not meet. -/
theorem strands_apart (x y p q a b a' b' : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) (hp : p = -1 / 2)
    (hq : q ^ 2 = 3 / 4) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (ha' : |a'| ≤ 1) (hb' : |b'| ≤ 1)
    (hr : (x ^ 2 - y ^ 2) + a / 4 =
      ((p * x - q * y) ^ 2 - (p * y + q * x) ^ 2) + a' / 4)
    (hh : 2 * (x ^ 2 - y ^ 2) * (2 * x * y) + b / 4 =
      2 * ((p * x - q * y) ^ 2 - (p * y + q * x) ^ 2) * (2 * (p * x - q * y) * (p * y + q * x)) +
        b' / 4) : False := by
  subst hp
  have hc' : (-1 / 2 * x - q * y) ^ 2 - (-1 / 2 * y + q * x) ^ 2 =
      -(x ^ 2 - y ^ 2) / 2 + q * (2 * x * y) := by
    linear_combination (-(x ^ 2 - y ^ 2)) * hq
  have hs' : 2 * (-1 / 2 * x - q * y) * (-1 / 2 * y + q * x) =
      -(2 * x * y) / 2 - q * (x ^ 2 - y ^ 2) := by
    linear_combination (-(2 * x * y)) * hq
  have hcs : (x ^ 2 - y ^ 2) ^ 2 + (2 * x * y) ^ 2 = 1 := by
    linear_combination (x ^ 2 + y ^ 2 + 1) * hxy
  rw [hc'] at hr
  rw [hc', hs'] at hh
  generalize x ^ 2 - y ^ 2 = c at hr hh hcs
  generalize 2 * x * y = s at hr hh hcs
  have dx : (a' - a) / 4 = 2 * q * ((2 * q * c - s) / 2) := by
    linear_combination -hr - 2 * c * hq
  have dy : (b' - b) / 4 = -2 * q * (2 * ((2 * q * c - s) / 2) ^ 2 - 1) := by
    linear_combination -hh + (4 * q * c ^ 2 - 2 * c * s) * hq + 2 * q * hcs
  generalize (2 * q * c - s) / 2 = X at dx dy
  have hD : ((a' - a) / 4) ^ 2 + ((b' - b) / 4) ^ 2 = 3 * (4 * X ^ 4 - 3 * X ^ 2 + 1) := by
    rw [dx, dy]; linear_combination 4 * (4 * X ^ 4 - 3 * X ^ 2 + 1) * hq
  rw [abs_le] at ha hb ha' hb'
  have h1 : ((a' - a) / 4) ^ 2 ≤ 1 / 4 := by nlinarith
  have h2 : ((b' - b) / 4) ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith [sq_nonneg (X ^ 2 - 3 / 8)]

/-- The real part of a square. -/
theorem re_sq (A : ℂ) : (A ^ 2).re = A.re ^ 2 - A.im ^ 2 := by
  simp only [sq, Complex.mul_re]

/-- The imaginary part of a fourth power. -/
theorem im_pow_four (A : ℂ) : (A ^ 4).im = 2 * (A.re ^ 2 - A.im ^ 2) * (2 * A.re * A.im) := by
  have : A ^ 4 = (A ^ 2) ^ 2 := by ring
  rw [this]
  simp only [sq, Complex.mul_re, Complex.mul_im]
  ring

/-- The norm of the horizontal coordinate is the radial coordinate. -/
theorem norm_horizontal (x : Circle × closedBall (0 : ℂ) 1) :
    ‖horizontal x‖ = radial x := by
  rw [horizontal, norm_mul, norm_pow_circle, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith [(radial_bounds x).1])]

/-- The lift is continuous. -/
theorem continuous_lift : Continuous fun p : ℂ × ℝ => lift p.1 p.2 :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i => by
    fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      fun_prop

/-- The point `(z, w)` of the tube around the figure-eight knot. -/
def tubePoint (x : Circle × closedBall (0 : ℂ) 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨lift (horizontal x) (height x), mem_sphere_zero_iff_norm.2 (norm_lift (sum_sq_le x))⟩

/-- The solid torus around the figure-eight knot is continuous. -/
theorem continuous_tubePoint : Continuous tubePoint := by
  refine Continuous.subtype_mk (continuous_lift.comp (Continuous.prodMk ?_ ?_)) _
  · unfold radial; fun_prop
  · fun_prop

/-- The solid torus around the figure-eight knot is injective. -/
theorem tubePoint_injective : Function.Injective tubePoint := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ e
  obtain ⟨hH, hh⟩ := lift_injective (congrArg Subtype.val e)
  have hr : radial (z, w) = radial (z', w') := by
    rw [← norm_horizontal, ← norm_horizontal, hH]
  have h3 : (z : ℂ) ^ 3 = (z' : ℂ) ^ 3 := by
    have hr0 : (radial (z, w) : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith [(radial_bounds (z, w)).1] : radial (z, w) ≠ 0)
    unfold horizontal at hH
    rw [hr] at hH hr0
    exact mul_left_cancel₀ hr0 hH
  unfold radial at hr
  unfold height at hh
  simp only at hr hh
  by_cases hzz : (z : ℂ) = z'
  · have hz : z = z' := Circle.ext hzz
    subst hz
    have ha : (w : ℂ).re = (w' : ℂ).re := by linarith
    have hb : (w : ℂ).im = (w' : ℂ).im := by linarith
    exact Prod.ext rfl (Subtype.ext (Complex.ext ha hb))
  · exfalso
    have hA : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
    set ζ := (z' : ℂ) / z with hζ
    have hz' : (z' : ℂ) = ζ * z := by rw [hζ, div_mul_cancel₀ _ hA]
    have hζ3 : ζ ^ 3 = 1 := by
      rw [hζ, div_pow, ← h3, div_self (pow_ne_zero _ hA)]
    have hζ1 : ζ ≠ 1 := by
      intro h1; apply hzz; rw [hz', h1, one_mul]
    have hζ2 : ζ ^ 2 + ζ + 1 = 0 := by
      have : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hζ3
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hζ1)
    have hre := congrArg Complex.re hζ2
    have him := congrArg Complex.im hζ2
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re,
      Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im] at hre him
    have hp : ζ.re = -1 / 2 := by
      have : ζ.im * (2 * ζ.re + 1) = 0 := by linear_combination him
      rcases mul_eq_zero.1 this with h | h
      · rw [h] at hre; nlinarith [sq_nonneg (ζ.re + 1 / 2)]
      · linarith
    have hq : ζ.im ^ 2 = 3 / 4 := by rw [hp] at hre; linear_combination -hre
    have hxy : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq (z : ℂ)
      rw [Circle.norm_coe, Complex.normSq_apply] at this
      linear_combination this
    have hw := mem_closedBall_zero_iff.1 w.2
    have hw' := mem_closedBall_zero_iff.1 w'.2
    rw [re_sq, re_sq, hz', Complex.mul_re, Complex.mul_im] at hr
    rw [im_pow_four, im_pow_four, hz', Complex.mul_re, Complex.mul_im] at hh
    exact strands_apart _ _ _ _ _ _ _ _ hxy hp hq (abs_re_le hw) (abs_im_le hw)
      (abs_re_le hw') (abs_im_le hw') (by linarith) (by linarith)

end Knot.FigureEightSolidTorus
