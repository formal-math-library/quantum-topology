import Canon.Lemmas.FurtherProofs.FigureEightGrowth.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# The recursion of the coloured Jones values of the figure-eight knot

With `θ = π/r` the products `sin (l θ) * J_l` of the coloured Jones values of the figure-eight knot
satisfy an inhomogeneous linear recursion of order two in the colour `l`.  Its smooth approximate
solution is `sin (l θ) / (3 - 2 cos (2 l θ))`, the contribution of the reducible connections.  The
difference, with alternating signs, satisfies the homogeneous recursion up to an error of size
`θ ^ 2`.

## Main definitions

* `FurtherProofs.FigureEight.sineProduct`: the terms of Habiro's sum as products of sines.
* `FurtherProofs.FigureEight.deviation`: the difference from the smooth solution.
* `FurtherProofs.FigureEight.turn`: the coefficient of the recursion, the cosine of the angle by
  which its solutions turn in one step.

## Main results

* `FurtherProofs.FigureEight.jonesSine_recursion`: the inhomogeneous recursion.
* `FurtherProofs.FigureEight.exists_deviation_error`: the homogeneous recursion with its error.
-/

open Finset Real

namespace FurtherProofs.FigureEight

/-- A difference of two cosines of doubled angles is a product of sines. -/
theorem two_cos_sub_two_cos (a b : ℝ) :
    2 * cos (2 * a) - 2 * cos (2 * b) = -4 * sin (a + b) * sin (a - b) := by
  rw [cos_two_mul, cos_two_mul, sin_add, sin_sub]
  linear_combination (4 * cos b ^ 2) * sin_sq_add_cos_sq a -
    (4 * cos a ^ 2) * sin_sq_add_cos_sq b

/-- The product of `(-4) ^ k` and the sines of `a + j θ` for the integers `j` from `-k` to `k`. -/
noncomputable def sineProduct (θ a : ℝ) : ℕ → ℝ
  | 0 => sin a
  | k + 1 => -4 * sin (a + (k + 1) * θ) * sin (a - (k + 1) * θ) * sineProduct θ a k

/-- A term of Habiro's sum, times the sine of the colour, is a product of sines. -/
theorem sin_mul_prod (θ a : ℝ) (k : ℕ) :
    sin a * ∏ j ∈ range k, (2 * cos (2 * a) - 2 * cos (2 * ((j + 1 : ℕ) * θ))) =
      sineProduct θ a k := by
  induction k with
  | zero => simp [sineProduct]
  | succ k ih =>
    rw [prod_range_succ, ← mul_assoc, ih, two_cos_sub_two_cos, sineProduct]
    push_cast
    ring

/-- The products of sines at neighbouring points differ in their outer factors. -/
theorem sin_sub_mul_sineProduct (θ a : ℝ) (k : ℕ) :
    sin (a - k * θ) * sineProduct θ (a + θ) k = sin (a + (k + 1) * θ) * sineProduct θ a k := by
  induction k with
  | zero => simp [sineProduct, mul_comm]
  | succ k ih =>
    have e1 : a + θ + ((k : ℝ) + 1) * θ = a + ((k + 1 : ℕ) + 1) * θ := by push_cast; ring
    have e2 : a + θ - ((k : ℝ) + 1) * θ = a - k * θ := by ring
    rw [sineProduct, sineProduct, e1, e2]
    push_cast
    linear_combination (-4 * sin (a - (k + 1) * θ) * sin (a + (k + 1 + 1) * θ)) * ih

/-- The product of sines is even in the step. -/
theorem sineProduct_neg (θ a : ℝ) (k : ℕ) : sineProduct (-θ) a k = sineProduct θ a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sineProduct, sineProduct, ih, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
    ring

/-- The product of sines at the next point. -/
theorem sineProduct_add (θ a : ℝ) (k : ℕ) :
    sineProduct θ (a + θ) (k + 1) =
      -4 * sin (a + (k + 1) * θ) * sin (a + (k + 1) * θ + θ) * sineProduct θ a k := by
  have e1 : a + θ + ((k : ℝ) + 1) * θ = a + (k + 1) * θ + θ := by ring
  have e2 : a + θ - ((k : ℝ) + 1) * θ = a - k * θ := by ring
  rw [sineProduct, e1, e2]
  linear_combination (-4 * sin (a + (k + 1) * θ + θ)) * sin_sub_mul_sineProduct θ a k

/-- The product of sines at the previous point. -/
theorem sineProduct_sub (θ a : ℝ) (k : ℕ) :
    sineProduct θ (a - θ) (k + 1) =
      -4 * sin (a - (k + 1) * θ) * sin (a - (k + 1) * θ - θ) * sineProduct θ a k := by
  have h := sineProduct_add (-θ) a k
  rwa [sineProduct_neg, sineProduct_neg, mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg,
    ← sub_eq_add_neg] at h

/-- The recursion operator takes every term of Habiro's sum to a difference of such terms. -/
theorem sineProduct_telescope (θ a : ℝ) (k : ℕ) :
    sin (2 * a - θ) * sineProduct θ (a + θ) (k + 1) +
        sin (2 * a + θ) * sineProduct θ (a - θ) (k + 1) -
        sin (2 * a) * (4 * cos (2 * a) ^ 2 - 2 * cos (2 * a) - 4 * cos θ ^ 2) *
          sineProduct θ a (k + 1) =
      -(sin (2 * a) * (4 * cos (2 * a) ^ 2 - 4 * cos θ ^ 2)) *
        (sineProduct θ a (k + 1) - sineProduct θ a k) := by
  rw [sineProduct_add, sineProduct_sub, sineProduct]
  generalize ((k : ℝ) + 1) * θ = κ
  have h1 : sin (a + κ) * sin (a + κ + θ) = (cos θ - cos (2 * a + (2 * κ + θ))) / 2 := by
    have e := cos_sub (a + κ + θ) (a + κ)
    have e' := cos_add (a + κ + θ) (a + κ)
    rw [show a + κ + θ - (a + κ) = θ by ring] at e
    rw [show a + κ + θ + (a + κ) = 2 * a + (2 * κ + θ) by ring] at e'
    rw [e, e']; ring
  have h2 : sin (a - κ) * sin (a - κ - θ) = (cos θ - cos (2 * a - (2 * κ + θ))) / 2 := by
    have e := cos_sub (a - κ) (a - κ - θ)
    have e' := cos_add (a - κ) (a - κ - θ)
    rw [show a - κ - (a - κ - θ) = θ by ring] at e
    rw [show a - κ + (a - κ - θ) = 2 * a - (2 * κ + θ) by ring] at e'
    rw [e, e']; ring
  have h3 : sin (a + κ) * sin (a - κ) = (cos (2 * κ) - cos (2 * a)) / 2 := by
    have e := two_cos_sub_two_cos a κ
    linarith
  have key : sin (2 * a - θ) * (sin (a + κ) * sin (a + κ + θ)) +
      sin (2 * a + θ) * (sin (a - κ) * sin (a - κ - θ)) -
      sin (2 * a) * (4 * cos (2 * a) ^ 2 - 2 * cos (2 * a) - 4 * cos θ ^ 2) *
        (sin (a + κ) * sin (a - κ)) =
      -(sin (2 * a) * (4 * cos (2 * a) ^ 2 - 4 * cos θ ^ 2)) *
        (sin (a + κ) * sin (a - κ) + 1 / 4) := by
    rw [h1, h2, h3, cos_add, cos_sub, cos_add, sin_add (2 * κ), sin_add (2 * a), sin_sub (2 * a)]
    linear_combination (-(sin (2 * a) * cos (2 * a) * cos (2 * κ))) * sin_sq_add_cos_sq θ
  linear_combination (-4 * sineProduct θ a k) * key

/-- The product of the sines of an angle and of its double. -/
theorem sin_mul_sin_two_mul (a : ℝ) : sin a * sin (2 * a) = (1 - cos (2 * a)) * cos a := by
  rw [sin_two_mul, cos_two_mul]
  linear_combination (2 * cos a) * sin_sq_add_cos_sq a

/-- The product of the sines of the two neighbouring phases. -/
theorem sin_add_mul_sin_sub (a θ : ℝ) :
    sin (2 * a + θ) * sin (2 * a - θ) = cos θ ^ 2 - cos (2 * a) ^ 2 := by
  rw [sin_add, sin_sub]
  linear_combination cos θ ^ 2 * sin_sq_add_cos_sq (2 * a) -
    cos (2 * a) ^ 2 * sin_sq_add_cos_sq θ

/-- The recursion operator on the first term of Habiro's sum. -/
theorem sin_two_mul_sub_mul (θ a : ℝ) :
    sin (2 * a - θ) * sin (a + θ) + sin (2 * a + θ) * sin (a - θ) =
      2 * cos a * sin (2 * a + θ) * sin (2 * a - θ) - 2 * cos (2 * a) * sin (2 * a) * sin a := by
  rw [sin_add (2 * a), sin_sub (2 * a), sin_add a, sin_sub a]
  linear_combination (2 * cos θ ^ 2 + 2 * cos (2 * a)) * sin_mul_sin_two_mul a +
    (2 * cos a * sin θ ^ 2 - 2 * cos a) * sin_sq_add_cos_sq (2 * a) +
    (2 * cos a - 2 * cos a * cos (2 * a) - 2 * cos a * sin (2 * a) ^ 2) * sin_sq_add_cos_sq θ

/-- The recursion of the partial sums, with the boundary term of the telescoping sum. -/
theorem sum_sineProduct_recursion (θ a : ℝ) (K : ℕ) :
    sin (2 * a - θ) * ∑ k ∈ range (K + 1), sineProduct θ (a + θ) k +
        sin (2 * a + θ) * ∑ k ∈ range (K + 1), sineProduct θ (a - θ) k =
      sin (2 * a) * (4 * cos (2 * a) ^ 2 - 2 * cos (2 * a) - 4 * cos θ ^ 2) *
          ∑ k ∈ range (K + 1), sineProduct θ a k +
        2 * cos a * sin (2 * a + θ) * sin (2 * a - θ) -
        sin (2 * a) * (4 * cos (2 * a) ^ 2 - 4 * cos θ ^ 2) * sineProduct θ a K := by
  induction K with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, sineProduct]
    linear_combination sin_two_mul_sub_mul θ a
  | succ K ih =>
    have h := sineProduct_telescope θ a K
    rw [sum_range_succ _ (K + 1), sum_range_succ _ (K + 1), sum_range_succ _ (K + 1)]
    linear_combination ih + h

/-- The product of sines at a multiple `l θ` vanishes from the index `l` on. -/
theorem sineProduct_eq_zero (θ : ℝ) {l k : ℕ} (h : l ≤ k) : sineProduct θ (l * θ) k = 0 := by
  induction k with
  | zero => simp [sineProduct, Nat.le_zero.1 h]
  | succ k ih =>
    rcases Nat.lt_or_ge k l with hk | hk
    · obtain rfl : l = k + 1 := le_antisymm h hk
      simp [sineProduct]
    · simp [sineProduct, ih hk]

/-- The coloured Jones value of the figure-eight knot, times the sine of its colour. -/
noncomputable def jonesSine (θ : ℝ) (l : ℕ) : ℝ := ∑ k ∈ range l, sineProduct θ (l * θ) k

/-- Habiro's sum may be continued beyond its last term. -/
theorem jonesSine_eq_sum (θ : ℝ) {l K : ℕ} (h : l ≤ K) :
    jonesSine θ l = ∑ k ∈ range K, sineProduct θ (l * θ) k := by
  refine sum_subset (range_mono h) fun k _ hk => sineProduct_eq_zero θ ?_
  simpa using hk

/-- The function `jonesSine` at `π/r` is the sine of the colour times the coloured Jones value. -/
theorem sin_mul_jonesValue (r l : ℕ) :
    sin (π * l / r) * jonesValue r l = jonesSine (π / r) l := by
  rw [jonesValue, jonesSine, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have e : π * l / r = l * (π / r) := by ring
  rw [← sin_mul_prod, e]
  refine congrArg _ (prod_congr rfl fun j _ => ?_)
  congr 3 <;> ring

/-- The inhomogeneous recursion of the coloured Jones values of the figure-eight knot. -/
theorem jonesSine_recursion (θ : ℝ) (l : ℕ) :
    sin (2 * ((l + 1 : ℕ) * θ) - θ) * jonesSine θ (l + 2) +
        sin (2 * ((l + 1 : ℕ) * θ) + θ) * jonesSine θ l =
      sin (2 * ((l + 1 : ℕ) * θ)) * (4 * cos (2 * ((l + 1 : ℕ) * θ)) ^ 2 -
          2 * cos (2 * ((l + 1 : ℕ) * θ)) - 4 * cos θ ^ 2) * jonesSine θ (l + 1) +
        2 * cos ((l + 1 : ℕ) * θ) * sin (2 * ((l + 1 : ℕ) * θ) + θ) *
          sin (2 * ((l + 1 : ℕ) * θ) - θ) := by
  have h := sum_sineProduct_recursion θ ((l + 1 : ℕ) * θ) (l + 1)
  rw [sineProduct_eq_zero θ le_rfl, mul_zero, sub_zero] at h
  rw [jonesSine, jonesSine_eq_sum θ (show l ≤ l + 1 + 1 by omega),
    jonesSine_eq_sum θ (show l + 1 ≤ l + 1 + 1 by omega)]
  have e1 : ((l + 1 : ℕ) : ℝ) * θ + θ = (l + 2 : ℕ) * θ := by push_cast; ring
  have e2 : ((l + 1 : ℕ) : ℝ) * θ - θ = l * θ := by push_cast; ring
  rwa [e1, e2] at h

/-- The smooth approximate solution of the recursion, from the reducible connections. -/
noncomputable def smoothPart (a : ℝ) : ℝ := sin a / (3 - 2 * cos (2 * a))

/-- The denominator of the smooth solution is at least `1`. -/
theorem one_le_three_sub (b : ℝ) : 1 ≤ 3 - 2 * cos b := by linarith [cos_le_one b]

/-- The smooth solution times its denominator. -/
theorem smoothPart_mul (a : ℝ) : smoothPart a * (3 - 2 * cos (2 * a)) = sin a :=
  div_mul_cancel₀ _ (zero_lt_one.trans_le (one_le_three_sub _)).ne'

/-- The smooth solution satisfies the inhomogeneous recursion up to a small error. -/
theorem smoothPart_recursion (θ a : ℝ) :
    sin (2 * a - θ) * smoothPart (a + θ) + sin (2 * a + θ) * smoothPart (a - θ) =
      sin (2 * a) * (4 * cos (2 * a) ^ 2 - 2 * cos (2 * a) - 4 * cos θ ^ 2) * smoothPart a +
        2 * cos a * sin (2 * a + θ) * sin (2 * a - θ) -
        sin (2 * a - θ) * sin (2 * a + θ) * (4 * sin θ / (3 - 2 * cos (2 * a))) *
          (smoothPart (a + θ) - smoothPart (a - θ)) := by
  have y0 := (zero_lt_one.trans_le (one_le_three_sub (2 * a))).ne'
  have hp := two_cos_sub_two_cos (a + θ) a
  have hm := two_cos_sub_two_cos (a - θ) a
  rw [show a + θ + a = 2 * a + θ by ring, show a + θ - a = θ by ring] at hp
  rw [show a - θ + a = 2 * a - θ by ring, show a - θ - a = -θ by ring, sin_neg] at hm
  have h4 : 4 * sin θ / (3 - 2 * cos (2 * a)) * (3 - 2 * cos (2 * a)) = 4 * sin θ :=
    div_mul_cancel₀ _ y0
  refine mul_right_cancel₀ y0 ?_
  generalize 4 * sin θ / (3 - 2 * cos (2 * a)) = q at *
  linear_combination sin (2 * a - θ) * smoothPart_mul (a + θ) +
    sin (2 * a + θ) * smoothPart_mul (a - θ) +
    sin (2 * a - θ) * smoothPart (a + θ) * hp + sin (2 * a + θ) * smoothPart (a - θ) * hm +
    sin_two_mul_sub_mul θ a +
    sin (2 * a - θ) * sin (2 * a + θ) * (smoothPart (a + θ) - smoothPart (a - θ)) * h4 -
    sin (2 * a) * (4 * cos (2 * a) ^ 2 - 2 * cos (2 * a) - 4 * cos θ ^ 2) * smoothPart_mul a -
    4 * cos a * (1 - cos (2 * a)) * sin_add_mul_sin_sub a θ +
    4 * (cos θ ^ 2 - cos (2 * a) ^ 2) * sin_mul_sin_two_mul a

/-- The difference of the smooth solution over two steps. -/
theorem smoothPart_sub (θ a : ℝ) :
    smoothPart (a + θ) - smoothPart (a - θ) =
      2 * sin θ * cos a * (4 * cos a ^ 2 - 3 + 4 * sin θ ^ 2) /
        ((3 - 2 * cos (2 * (a + θ))) * (3 - 2 * cos (2 * (a - θ)))) := by
  have y1 := (zero_lt_one.trans_le (one_le_three_sub (2 * (a + θ)))).ne'
  have y2 := (zero_lt_one.trans_le (one_le_three_sub (2 * (a - θ)))).ne'
  rw [smoothPart, smoothPart, div_sub_div _ _ y1 y2]
  congr 1
  rw [cos_two_mul, cos_two_mul, sin_add, sin_sub, cos_add, cos_sub]
  linear_combination (-8 * cos a * sin θ * (cos θ ^ 2 + 1)) * sin_sq_add_cos_sq a -
    (8 * cos a * sin θ * (sin a ^ 2 + 1)) * sin_sq_add_cos_sq θ

/-- The difference of the smooth solution over two steps is small. -/
theorem abs_smoothPart_sub_le {θ : ℝ} (hθ : 4 * sin θ ^ 2 ≤ 2) (a : ℝ) :
    |smoothPart (a + θ) - smoothPart (a - θ)| ≤ 6 * |sin θ| * |cos a| := by
  have y1 := one_le_three_sub (2 * (a + θ))
  have y2 := one_le_three_sub (2 * (a - θ))
  have y : 1 ≤ (3 - 2 * cos (2 * (a + θ))) * (3 - 2 * cos (2 * (a - θ))) :=
    one_le_mul_of_one_le_of_one_le y1 y2
  rw [smoothPart_sub, abs_div, abs_of_pos (zero_lt_one.trans_le y)]
  refine (div_le_self (abs_nonneg _) y).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_two]
  have h : |4 * cos a ^ 2 - 3 + 4 * sin θ ^ 2| ≤ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (cos a), sq_nonneg (sin θ), cos_sq_le_one a]
  nlinarith [mul_nonneg (abs_nonneg (sin θ)) (abs_nonneg (cos a))]

/-- The difference of the coloured Jones values from the smooth solution, with alternating signs
and multiplied by the sine of the colour. -/
noncomputable def deviation (θ : ℝ) (l : ℕ) : ℝ :=
  (-1) ^ l * (jonesSine θ l - smoothPart (l * θ))

/-- The coefficient of the homogeneous recursion at the phase `x`. -/
noncomputable def turn (θ x : ℝ) : ℝ := cos x + 2 / cos θ * sin x ^ 2

/-- The coefficients at two neighbouring phases add up to the coefficient of the recursion. -/
theorem turn_mul_sin_add {θ : ℝ} (hθ : cos θ ≠ 0) (a : ℝ) :
    turn θ (2 * a + θ) * sin (2 * a - θ) + turn θ (2 * a - θ) * sin (2 * a + θ) =
      -(sin (2 * a) * (4 * cos (2 * a) ^ 2 - 2 * cos (2 * a) - 4 * cos θ ^ 2)) := by
  have e3 : cos (2 * a + θ) * sin (2 * a - θ) + cos (2 * a - θ) * sin (2 * a + θ) =
      2 * sin (2 * a) * cos (2 * a) := by
    rw [cos_add, cos_sub, sin_add, sin_sub]
    linear_combination (2 * sin (2 * a) * cos (2 * a)) * sin_sq_add_cos_sq θ
  have e4 : sin (2 * a + θ) + sin (2 * a - θ) = 2 * sin (2 * a) * cos θ := by
    rw [sin_add, sin_sub]; ring
  have e6 : 2 / cos θ * cos θ = 2 := div_mul_cancel₀ _ hθ
  rw [turn, turn]
  linear_combination e3 + 2 / cos θ * sin (2 * a + θ) * sin (2 * a - θ) * e4 +
    2 * sin (2 * a) * sin (2 * a + θ) * sin (2 * a - θ) * e6 +
    4 * sin (2 * a) * sin_add_mul_sin_sub a θ

/-- The homogeneous recursion of the deviation, with its error term. -/
theorem deviation_recursion {θ : ℝ} (hθ : cos θ ≠ 0) (l : ℕ)
    (h0 : sin (2 * ((l + 1 : ℕ) * θ) - θ) ≠ 0) (h1 : sin (2 * ((l + 1 : ℕ) * θ) + θ) ≠ 0) :
    (deviation θ (l + 2) - turn θ (2 * ((l + 1 : ℕ) * θ) + θ) * deviation θ (l + 1)) /
        sin (2 * ((l + 1 : ℕ) * θ) + θ) =
      (turn θ (2 * ((l + 1 : ℕ) * θ) - θ) * deviation θ (l + 1) - deviation θ l) /
        sin (2 * ((l + 1 : ℕ) * θ) - θ) +
      (-1) ^ l * (4 * sin θ / (3 - 2 * cos (2 * ((l + 1 : ℕ) * θ))) *
        (smoothPart ((l + 2 : ℕ) * θ) - smoothPart (l * θ))) := by
  have hf := jonesSine_recursion θ l
  have hs := smoothPart_recursion θ ((l + 1 : ℕ) * θ)
  have e1 : ((l + 1 : ℕ) : ℝ) * θ + θ = (l + 2 : ℕ) * θ := by push_cast; ring
  have e2 : ((l + 1 : ℕ) : ℝ) * θ - θ = l * θ := by push_cast; ring
  rw [e1, e2] at hs
  obtain ⟨a, ha⟩ : ∃ a, ((l + 1 : ℕ) : ℝ) * θ = a := ⟨_, rfl⟩
  rw [ha] at hf hs h0 h1 ⊢
  have hk := turn_mul_sin_add hθ a
  rw [div_eq_iff h1, add_mul, div_mul_eq_mul_div, eq_comm, ← eq_sub_iff_add_eq, div_eq_iff h0]
  simp only [deviation, pow_succ, ha]
  generalize 4 * sin θ / (3 - 2 * cos (2 * a)) = q at *
  linear_combination -(-1) ^ l * (hf - hs + (jonesSine θ (l + 1) - smoothPart a) * hk)

/-- The homogeneous recursion of the deviation holds up to an error of size `θ ^ 2`. -/
theorem exists_deviation_error {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) (l : ℕ)
    (h0 : sin ((2 * l + 1) * θ) ≠ 0) (h1 : sin ((2 * (l + 1 : ℕ) + 1) * θ) ≠ 0) :
    ∃ η : ℝ, |η| ≤ 24 * θ ^ 2 * |cos ((l + 1 : ℕ) * θ)| ∧
      (deviation θ (l + 2) - turn θ ((2 * (l + 1 : ℕ) + 1) * θ) * deviation θ (l + 1)) /
          sin ((2 * (l + 1 : ℕ) + 1) * θ) =
        (turn θ ((2 * l + 1) * θ) * deviation θ (l + 1) - deviation θ l) /
          sin ((2 * l + 1) * θ) + η := by
  have hc := one_sub_sq_div_two_le_cos (x := θ)
  have hcos : 0 < cos θ := by nlinarith
  have e1 : 2 * ((l + 1 : ℕ) * θ) + θ = (2 * (l + 1 : ℕ) + 1) * θ := by ring
  have e2 : 2 * ((l + 1 : ℕ) * θ) - θ = (2 * l + 1) * θ := by push_cast; ring
  have h := deviation_recursion hcos.ne' l (by rwa [e2]) (by rwa [e1])
  rw [e1, e2] at h
  refine ⟨_, ?_, h⟩
  have e3 : ((l + 2 : ℕ) : ℝ) * θ = (l + 1 : ℕ) * θ + θ := by push_cast; ring
  have e4 : (l : ℝ) * θ = (l + 1 : ℕ) * θ - θ := by push_cast; ring
  have hs : |sin θ| ≤ θ := abs_sin_le_abs.trans_eq (abs_of_pos hθ)
  have hs2 : 4 * sin θ ^ 2 ≤ 2 := by
    have := sq_le_sq' (neg_le_of_abs_le hs) (le_of_abs_le hs)
    nlinarith
  have h2 := abs_smoothPart_sub_le hs2 ((l + 1 : ℕ) * θ)
  have y0 := one_le_three_sub (2 * ((l + 1 : ℕ) * θ))
  rw [e3, e4, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_div,
    abs_of_pos (zero_lt_one.trans_le y0), abs_mul]
  have h3 : |(4 : ℝ)| * |sin θ| / (3 - 2 * cos (2 * ((l + 1 : ℕ) * θ))) ≤ 4 * θ := by
    refine (div_le_self (by positivity) y0).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  calc _ ≤ 4 * θ * (6 * θ * |cos ((l + 1 : ℕ) * θ)|) := by
        refine mul_le_mul h3 (h2.trans ?_) (abs_nonneg _) (by positivity)
        gcongr
    _ = _ := by ring

end FurtherProofs.FigureEight
