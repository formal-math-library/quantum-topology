/-
The two sides of the tube of a torus knot lie in the two pieces of the complement.
-/
import Canon.Lemmas.Knot.TrefoilLongitude

/-!
# The two sides of the tube of a torus knot

The complement of the torus knot `T(p, q)` in the `3`-sphere is the union of two pieces
(`Canon.Lemmas.Knot.TorusKnotGroupModel`), the parts of the complement on the two sides of the
Clifford torus, slightly thickened.  The tube of the knot of `Canon.Lemmas.Knot.TorusKnotFraming`
is cut by the Clifford torus into two halves: the points of the tube whose bend has non-negative
imaginary part lie in the second piece, those whose bend has non-positive imaginary part in the
first piece.

## Main results

* `Knot.TorusKnotTube.complexCoordinates_tubeFun_mem_pieceU`,
  `Knot.TorusKnotTube.complexCoordinates_tubeFun_mem_pieceV`: the two sides of the tube of a
  torus knot lie in the two pieces of the complement.
* `Knot.TorusKnotTube.im_bend_zero_exp`: the imaginary part of the bend along the meridian
  circle.
-/

open scoped Manifold ContDiff
open Metric Real Set unitInterval

namespace Knot.TorusKnotTube

open TorusComplement

/-- The complex coordinates of a point of the tube of the torus knot. -/
theorem complexCoordinates_tubeFun (p q k : ℤ) (x : ℝ × ℂ) :
    complexCoordinates (tubeFun p q k x) =
      pt (cos (π / 4 - (bend p q k x).im)) (sin (π / 4 - (bend p q k x).im))
        (q * x.1 - p * (bend p q k x).re) (p * x.1 + q * (bend p q k x).re) :=
  complexCoordinates_torusPoint _ _ _ _

/-- The point of the circle of angle `m θ` is the `m`-th power of the point of angle `θ`. -/
theorem coe_exp_int_mul (m : ℤ) (θ : ℝ) :
    ((Circle.exp (m * θ) : Circle) : ℂ) = (Circle.exp θ : ℂ) ^ m := by
  rw [← zsmul_eq_mul, Circle.exp_zsmul, Circle.coe_zpow]

/-- The disc coordinate of a point of the tube off the core is not zero. -/
theorem bend_ne_zero (p q k : ℤ) {x : ℝ × ℂ} (hx : x.2 ≠ 0) : bend p q k x ≠ 0 := by
  rw [← norm_pos_iff, norm_bend]
  exact div_pos (mul_pos (eps_pos p q) (norm_pos_iff.2 hx)) (SphereTube.rho_pos x)

/-- On a point of the tube that lies in the Clifford torus, off the knot, the directions of the
two coordinates do not satisfy the equation of the knot. -/
theorem exp_ne_exp_of_im_bend_eq_zero {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) (k : ℤ) {x : ℝ × ℂ}
    (hx : x.2 ≠ 0) (hs : (bend p q k x).im = 0) :
    Circle.exp (p * (q * x.1 - p * (bend p q k x).re)) ≠
      Circle.exp (q * (p * x.1 + q * (bend p q k x).re)) := by
  have hc : (bend p q k x).re ≠ 0 := by
    intro hc
    exact bend_ne_zero p q k hx (Complex.ext hc hs)
  have hpos : 0 < (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by
    rcases hpq with hp | hq
    · have : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (q : ℝ)]
    · have : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (p : ℝ)]
  rw [Ne, Circle.exp_eq_exp]
  rintro ⟨j, hj⟩
  have h1 : ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * (bend p q k x).re = -(j * (2 * π)) := by
    linear_combination -hj
  have h2 : |((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * (bend p q k x).re| < 1 / 2 := by
    rw [abs_mul, abs_of_pos hpos]
    calc ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * |(bend p q k x).re|
        ≤ ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * eps p q :=
          mul_le_mul_of_nonneg_left (abs_re_bend_lt p q k x).le hpos.le
      _ < 1 / 2 := by rw [mul_comm]; exact eps_mul_lt_half p q
  rw [h1, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h2
  have hj0 : j = 0 := by
    by_contra hne
    have h3 : (1 : ℝ) ≤ |(j : ℝ)| := by
      have : (1 : ℤ) ≤ |j| := Int.one_le_abs hne
      exact_mod_cast this
    have h4 : (2 : ℝ) * π ≤ |(j : ℝ)| * (2 * π) := by nlinarith [Real.pi_pos]
    linarith [Real.two_le_pi]
  rw [hj0] at h1
  simp only [Int.cast_zero, zero_mul, neg_zero] at h1
  rcases mul_eq_zero.1 h1 with h5 | h5
  · exact hpos.ne' h5
  · exact hc h5

/-- The points of the tube of the torus knot `T(p, q)`, off the core, on the side of the
Clifford torus where the first coordinate is the larger, lie in the second piece of the
complement of the knot. -/
theorem complexCoordinates_tubeFun_mem_pieceV {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) (k : ℤ)
    {x : ℝ × ℂ} (hx : x.2 ≠ 0) (hs : 0 ≤ (bend p q k x).im) :
    complexCoordinates (tubeFun p q k x) ∈ pieceV p q := by
  have hcos := cos_angle_pos p q k x
  have hsin := sin_angle_pos p q k x
  rw [complexCoordinates_tubeFun, mem_pieceV_iff, norm_pt_fst hcos.le, norm_pt_snd hsin.le,
    dir_pt_fst hcos, dir_pt_snd hsin]
  refine ⟨Real.cos_sq_add_sin_sq _, smul_ne_zero hcos.ne' (Circle.coe_ne_zero _), fun hle h3 => ?_⟩
  -- the point is on the Clifford torus
  have hs0 : (bend p q k x).im = 0 := by
    by_contra hne
    have hpos : 0 < (bend p q k x).im := lt_of_le_of_ne hs (Ne.symm hne)
    have hlt := abs_lt.1 (abs_im_bend_lt p q k x)
    have he := eps_le_half p q
    have h4 : cos (π / 4) < cos (π / 4 - (bend p q k x).im) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by linarith [Real.two_le_pi])
        (by linarith [Real.pi_pos]) (by linarith)
    rw [Real.cos_pi_div_four] at h4
    have h5 : (√2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have h6 : (0 : ℝ) < √2 / 2 := by positivity
    nlinarith
  refine exp_ne_exp_of_im_bend_eq_zero hpq k hx hs0 (Circle.ext ?_)
  rw [coe_exp_int_mul, coe_exp_int_mul]
  exact h3

/-- The points of the tube of the torus knot `T(p, q)`, off the core, on the side of the
Clifford torus where the second coordinate is the larger, lie in the first piece of the
complement of the knot. -/
theorem complexCoordinates_tubeFun_mem_pieceU {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) (k : ℤ)
    {x : ℝ × ℂ} (hx : x.2 ≠ 0) (hs : (bend p q k x).im ≤ 0) :
    complexCoordinates (tubeFun p q k x) ∈ pieceU p q := by
  have hcos := cos_angle_pos p q k x
  have hsin := sin_angle_pos p q k x
  rw [complexCoordinates_tubeFun, mem_pieceU_iff, norm_pt_fst hcos.le, norm_pt_snd hsin.le,
    dir_pt_fst hcos, dir_pt_snd hsin]
  refine ⟨Real.cos_sq_add_sin_sq _, smul_ne_zero hsin.ne' (Circle.coe_ne_zero _), fun hle h3 => ?_⟩
  have hs0 : (bend p q k x).im = 0 := by
    by_contra hne
    have hneg : (bend p q k x).im < 0 := lt_of_le_of_ne hs hne
    have hlt := abs_lt.1 (abs_im_bend_lt p q k x)
    have he := eps_le_half p q
    have h4 : cos (π / 4 - (bend p q k x).im) < cos (π / 4) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.two_le_pi]) (by linarith)
    rw [Real.cos_pi_div_four] at h4
    have h5 : (√2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith
  refine exp_ne_exp_of_im_bend_eq_zero hpq k hx hs0 (Circle.ext ?_)
  rw [coe_exp_int_mul, coe_exp_int_mul]
  exact h3

/-- The imaginary part of the disc coordinate along the meridian of the untwisted tube. -/
theorem im_bend_zero_exp (p q : ℤ) (a : ℝ) :
    (bend p q 0 (0, Complex.exp (a * Complex.I))).im = eps p q / √2 * sin a := by
  have hρ : SphereTube.rho ((0 : ℝ), Complex.exp (a * Complex.I)) = √2 := by
    unfold SphereTube.rho
    rw [Complex.norm_exp_ofReal_mul_I]
    norm_num
  unfold bend SphereTube.twist
  rw [hρ]
  simp only [Int.cast_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

end Knot.TorusKnotTube
