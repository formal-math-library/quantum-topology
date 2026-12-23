/-
The Milnor function near the trefoil is close to a linear map of the disc coordinate.
-/
import Canon.Lemmas.Knot.TorusKnotWinding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The angle of the Milnor function near the trefoil

On the tube of the trefoil `T(2, 3)` the Milnor function is a phase times
`Knot.TorusKnotTube.coreFun 2 3` of the disc coordinate `ζ`.  On the disc of radius `1/28` this
function is within a right angle of `-i ζ`: its scalar product with `-i ζ` is positive.  So the
direction of the Milnor function can be turned continuously into the angle of the disc coordinate.

## Main results

* `Knot.TorusKnotTube.re_coreFun_div_pos`: the quotient `coreFun 2 3 ζ / (-i ζ)` has positive
  real part.
-/

open Real

noncomputable section

namespace Knot.TorusKnotTube

/-- The radius of the tube of the trefoil is `1/28`. -/
theorem eps_two_three : eps 2 3 = 1 / 28 := by
  norm_num [eps]

/-- `√2 cos (π/4 - s) = cos s + sin s`. -/
theorem sqrt_two_mul_cos_sub (s : ℝ) : √2 * cos (π / 4 - s) = cos s + sin s := by
  have h : √2 * √2 = (2 : ℝ) := mul_self_sqrt (by norm_num)
  rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  linear_combination ((cos s + sin s) / 2) * h

/-- `√2 sin (π/4 - s) = cos s - sin s`. -/
theorem sqrt_two_mul_sin_sub (s : ℝ) : √2 * sin (π / 4 - s) = cos s - sin s := by
  have h : √2 * √2 = (2 : ℝ) := mul_self_sqrt (by norm_num)
  rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  linear_combination ((cos s - sin s) / 2) * h

/-- Half of the square of a small number bounds its product with its sine from below. -/
theorem mul_sq_div_two_le_mul_sin {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 / 2 ≤ x * sin x := by
  have hπ := Real.pi_le_four
  have h1 : |x| / 2 ≤ |sin x| := by
    refine le_trans ?_ (Real.mul_abs_le_abs_sin (hx.trans (by linarith [Real.two_le_pi])))
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) Real.pi_pos]
    nlinarith [abs_nonneg x]
  have h2 : 0 ≤ x * sin x := by
    rcases le_total 0 x with h | h
    · exact mul_nonneg h (Real.sin_nonneg_of_nonneg_of_le_pi h
        (by linarith [abs_le.1 hx, Real.two_le_pi]))
    · exact mul_nonneg_of_nonpos_of_nonpos h (Real.sin_nonpos_of_nonpos_of_neg_pi_le h
        (by linarith [abs_le.1 hx, Real.two_le_pi]))
  calc x ^ 2 / 2 = |x| * (|x| / 2) := by rw [← sq_abs]; ring
    _ ≤ |x| * |sin x| := mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
    _ = x * sin x := by rw [← abs_mul, abs_of_nonneg h2]

/-- The difference of the two amplitudes of `coreFun 2 3` has the sign of the displacement `s`
across the torus and at least its size, and both amplitudes are close to `1`. -/
theorem amplitude_bounds {s : ℝ} (hs : |s| ≤ 1 / 28) :
    s ^ 2 ≤ s * ((cos s + sin s) ^ 2 - (cos s - sin s) ^ 3) ∧
      (cos s + sin s) ^ 2 ∈ Set.Icc (4 / 5 : ℝ) (6 / 5) ∧
      (cos s - sin s) ^ 3 ∈ Set.Icc (7 / 10 : ℝ) (6 / 5) := by
  have hs' := abs_le.1 hs
  have hs2 : s ^ 2 ≤ 1 / 784 := by nlinarith
  have hcs : 1 - s ^ 2 / 2 ≤ cos s := Real.one_sub_sq_div_two_le_cos
  have hcs1 := Real.cos_le_one s
  have hsin := abs_le.1 ((Real.abs_sin_le_abs (x := s)).trans hs)
  have hss : s ^ 2 / 2 ≤ s * sin s := mul_sq_div_two_le_mul_sin (by linarith)
  have hA : (cos s + sin s) ^ 2 = 1 + 2 * cos s * sin s := by
    linear_combination Real.cos_sq_add_sin_sq s
  have h1 : (9 / 10 : ℝ) ≤ cos s - sin s ∧ cos s - sin s ≤ 21 / 20 := by
    constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · have hq : 0 ≤ (cos s - sin s) ^ 2 + (cos s - sin s) + 1 ∧
        (cos s - sin s) ^ 2 + (cos s - sin s) + 1 ≤ 4 := by
      constructor <;> nlinarith [h1.1, h1.2]
    have hd : s ^ 2 / 3 ≤ s * (1 - (cos s - sin s)) := by
      have h2 : |s * (1 - cos s)| ≤ s ^ 2 / 56 := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - cos s)]
        calc |s| * (1 - cos s) ≤ 1 / 28 * (s ^ 2 / 2) :=
              mul_le_mul hs (by linarith) (by linarith) (by norm_num)
          _ = s ^ 2 / 56 := by ring
      nlinarith [abs_le.1 h2]
    have hB : 1 - (cos s - sin s) ^ 3 =
        (1 - (cos s - sin s)) * ((cos s - sin s) ^ 2 + (cos s - sin s) + 1) := by ring
    have hB' : 0 ≤ s * (1 - (cos s - sin s) ^ 3) := by
      rw [hB, ← mul_assoc]
      exact mul_nonneg (le_trans (by positivity) hd) hq.1
    have hc : (99 / 100 : ℝ) ≤ cos s := by linarith
    have hB'' : s ^ 2 / 10 ≤ s * (1 - (cos s - sin s) ^ 3) := by
      rw [hB, ← mul_assoc]
      have h5 : (1 : ℝ) ≤ (cos s - sin s) ^ 2 + (cos s - sin s) + 1 := by nlinarith [h1.1]
      nlinarith [mul_le_mul hd h5 zero_le_one (le_trans (by positivity) hd)]
    have hA' : 99 / 100 * s ^ 2 ≤ s * ((cos s + sin s) ^ 2 - 1) := by
      rw [hA]
      nlinarith [mul_le_mul hc hss (by positivity) (by linarith : (0 : ℝ) ≤ cos s)]
    nlinarith
  · rw [hA, Set.mem_Icc]
    constructor <;> nlinarith
  · refine ⟨le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1.1 3),
      le_trans (pow_le_pow_left₀ (by linarith [h1.1]) h1.2 3) (by norm_num)⟩

/-- The scalar product of `coreFun 2 3 ζ` with `-i ζ` is positive on the punctured disc of radius
`1/28`. -/
theorem re_mul_sub_im_mul_coreFun_pos {c s : ℝ} (hne : c ≠ 0 ∨ s ≠ 0) (hc : |c| ≤ 1 / 28)
    (hs : |s| ≤ 1 / 28) :
    0 < s * (coreFun 2 3 ⟨c, s⟩).re - c * (coreFun 2 3 ⟨c, s⟩).im := by
  have hre : (coreFun 2 3 ⟨c, s⟩).re =
      (cos s + sin s) ^ 2 * cos (4 * c) - (cos s - sin s) ^ 3 * cos (9 * c) := by
    unfold coreFun
    simp only [sqrt_two_mul_cos_sub, sqrt_two_mul_sin_sub]
    simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.exp_re, Complex.neg_re,
      Complex.neg_im, Complex.mul_I_re, Complex.mul_I_im]
    norm_num [Complex.mul_re, Complex.mul_im, pow_two]
  have him : (coreFun 2 3 ⟨c, s⟩).im =
      -((cos s + sin s) ^ 2 * sin (4 * c)) - (cos s - sin s) ^ 3 * sin (9 * c) := by
    unfold coreFun
    simp only [sqrt_two_mul_cos_sub, sqrt_two_mul_sin_sub]
    simp only [Complex.sub_im, Complex.im_ofReal_mul, Complex.exp_im, Complex.neg_re,
      Complex.neg_im, Complex.mul_I_re, Complex.mul_I_im]
    norm_num [Complex.mul_re, Complex.mul_im, pow_two]
  rw [hre, him]
  obtain ⟨hS, hA, hB⟩ := amplitude_bounds hs
  set A := (cos s + sin s) ^ 2
  set B := (cos s - sin s) ^ 3
  -- along the torus
  have h4 : 8 * c ^ 2 ≤ 4 * c * sin (4 * c) := by
    have := mul_sq_div_two_le_mul_sin (x := 4 * c) (by rw [abs_mul]; norm_num; linarith)
    linarith
  have h9 : 81 / 2 * c ^ 2 ≤ 9 * c * sin (9 * c) := by
    have := mul_sq_div_two_le_mul_sin (x := 9 * c) (by rw [abs_mul]; norm_num; linarith)
    linarith
  have hkey : 9 / 2 * c ^ 2 ≤ c * (A * sin (4 * c) + B * sin (9 * c)) := by
    have h4' : 4 / 5 * (2 * c ^ 2) ≤ A * (c * sin (4 * c)) :=
      mul_le_mul hA.1 (by linarith) (by positivity) (le_trans (by norm_num) hA.1)
    have h9' : 7 / 10 * (9 / 2 * c ^ 2) ≤ B * (c * sin (9 * c)) :=
      mul_le_mul hB.1 (by linarith) (by positivity) (le_trans (by norm_num) hB.1)
    linarith [sq_nonneg c]
  -- the mixed term is of third order
  have hX : |s * (A * (cos (4 * c) - 1) - B * (cos (9 * c) - 1))| ≤ 3 * c ^ 2 := by
    have e4 : |A * (cos (4 * c) - 1)| ≤ 6 / 5 * (8 * c ^ 2) := by
      rw [abs_mul, abs_of_nonneg (le_trans (by norm_num) hA.1)]
      refine mul_le_mul hA.2 ?_ (abs_nonneg _) (by norm_num)
      rw [abs_le]
      constructor <;> linarith [Real.one_sub_sq_div_two_le_cos (x := 4 * c),
        Real.cos_le_one (4 * c), sq_nonneg c]
    have e9 : |B * (cos (9 * c) - 1)| ≤ 6 / 5 * (81 / 2 * c ^ 2) := by
      rw [abs_mul, abs_of_nonneg (le_trans (by norm_num) hB.1)]
      refine mul_le_mul hB.2 ?_ (abs_nonneg _) (by norm_num)
      rw [abs_le]
      constructor <;> linarith [Real.one_sub_sq_div_two_le_cos (x := 9 * c),
        Real.cos_le_one (9 * c), sq_nonneg c]
    rw [abs_mul]
    calc |s| * |A * (cos (4 * c) - 1) - B * (cos (9 * c) - 1)|
        ≤ 1 / 28 * (6 / 5 * (8 * c ^ 2) + 6 / 5 * (81 / 2 * c ^ 2)) :=
          mul_le_mul hs (le_trans (abs_sub _ _) (add_le_add e4 e9)) (abs_nonneg _) (by norm_num)
      _ ≤ 3 * c ^ 2 := by linarith [sq_nonneg c]
  have hpos : 0 < s ^ 2 + c ^ 2 := by
    rcases hne with h | h <;> positivity
  linarith [abs_le.1 hX]

/-- **The direction of the Milnor function near the trefoil.**  On the punctured disc of radius
`1/28` the quotient of `coreFun 2 3 ζ` by `-i ζ` has positive real part. -/
theorem re_coreFun_div_pos {ζ : ℂ} (hζ : ζ ≠ 0) (h : ‖ζ‖ < eps 2 3) :
    0 < (coreFun 2 3 ζ / (-Complex.I * ζ)).re := by
  rw [eps_two_three] at h
  obtain ⟨c, s⟩ := ζ
  have hne : c ≠ 0 ∨ s ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hζ (Complex.ext hcon.1 hcon.2)
  have h1 := re_mul_sub_im_mul_coreFun_pos hne
    ((Complex.abs_re_le_norm ⟨c, s⟩).trans h.le) ((Complex.abs_im_le_norm ⟨c, s⟩).trans h.le)
  have h2 : (0 : ℝ) < Complex.normSq (-Complex.I * ⟨c, s⟩) :=
    Complex.normSq_pos.2 (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hζ)
  rw [Complex.div_re, ← add_div]
  refine div_pos ?_ h2
  simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im]
  linarith

end Knot.TorusKnotTube
