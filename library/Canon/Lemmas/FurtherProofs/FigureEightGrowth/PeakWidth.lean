import Canon.Lemmas.FurtherProofs.FigureEightGrowth.AlternatingSum
import Canon.Lemmas.FurtherProofs.FigureEightGrowth.Decay
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.Theta

/-!
# The growth of the power sums of the figure-eight knot

The coloured Jones values of the figure-eight knot at `exp (2πi/(6n))` have a peak at the colour
`2n`, the turning point of their recursion.  Their alternating sum has a large exact value, so that
the peak is high, and its width is of the order of the cube root of `n`.  Hence the power sums with
the exponents `16` and `32` do not both grow like half-integral powers of the level.

## Main results

* `FurtherProofs.FigureEight.powerSum_isTheta`: the width of the peak in terms of the power sums.
-/

open Real Finset Filter Asymptotics

namespace FurtherProofs.FigureEight

/-- The coloured Jones value is the sum of the deviation and the smooth part. -/
theorem sin_mul_jonesValue_eq (r l : ℕ) :
    sin (π * l / r) * jonesValue r l =
      (-1) ^ l * deviation (π / r) l + smoothPart (l * (π / r)) := by
  rw [sin_mul_jonesValue, deviation, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
    sub_add_cancel]

/-- The smooth part is at most the sine. -/
theorem abs_smoothPart_le {a : ℝ} (h : 0 ≤ sin a) : |smoothPart a| ≤ sin a := by
  have h1 := one_le_three_sub (2 * a)
  rw [smoothPart, abs_of_nonneg (div_nonneg h (by linarith))]
  exact div_le_self h h1

/-- The deviation is small in the first third of the colours before the middle. -/
theorem abs_deviation_le {r l : ℕ} (hr : 0 < r) (h : 6 * l ≤ r) :
    |deviation (π / r) l| ≤ 1 / 2 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h' : 6 * (l : ℝ) ≤ r := by exact_mod_cast h
  have hpi := pi_pos
  have hx0 : 0 ≤ π * l / r := by positivity
  have hx1 : π * l / r ≤ π / 6 := by
    rw [div_le_div_iff₀ hr0 (by norm_num)]
    nlinarith
  have hs0 : 0 ≤ sin (π * l / r) := sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith)
  have hs1 : sin (π * l / r) ≤ 1 / 2 := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hx1
  have e := sin_mul_jonesValue_eq r l
  have e1 : (l : ℝ) * (π / r) = π * l / r := by ring
  obtain ⟨j0, j1⟩ := jonesValue_mem_Icc h
  have h1 := abs_smoothPart_le hs0
  have h2 : 0 ≤ smoothPart (π * l / r) :=
    div_nonneg hs0 (by linarith [one_le_three_sub (2 * (π * l / r))])
  rw [e1] at e
  have h3 : |deviation (π / r) l| = |(-1) ^ l * deviation (π / r) l| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have h4 := (le_abs_self _).trans h1
  have h5 := mul_nonneg hs0 j0
  have h6 := mul_le_mul_of_nonneg_left j1 hs0
  rw [h3, abs_le]
  constructor <;> linarith

/-- Away from the small colours the coloured Jones value and the deviation are comparable. -/
theorem abs_jonesValue_bounds {r l : ℕ} (hr : 0 < r) (h : r ≤ 6 * l) (h' : 2 * l ≤ r) :
    1 / 2 ≤ sin (π * l / r) ∧ |jonesValue r l| ≤ 2 * |deviation (π / r) l| + 1 ∧
      |deviation (π / r) l| - 1 ≤ |jonesValue r l| := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : (r : ℝ) ≤ 6 * l := by exact_mod_cast h
  have h2 : 2 * (l : ℝ) ≤ r := by exact_mod_cast h'
  have hpi := pi_pos
  have hx0 : π / 6 ≤ π * l / r := by
    rw [div_le_div_iff₀ (by norm_num) hr0]
    nlinarith
  have hx1 : π * l / r ≤ π / 2 := by
    rw [div_le_div_iff₀ hr0 (by norm_num)]
    nlinarith
  have hs0 : 1 / 2 ≤ sin (π * l / r) := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hx1 hx0
  have hs1 := sin_le_one (π * l / r)
  have e := sin_mul_jonesValue_eq r l
  have e1 : (l : ℝ) * (π / r) = π * l / r := by ring
  rw [e1] at e
  have h3 := abs_smoothPart_le (by linarith : 0 ≤ sin (π * l / r))
  have h4 : |(-1) ^ l * deviation (π / r) l| = |deviation (π / r) l| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have h5 : sin (π * l / r) * |jonesValue r l| = |sin (π * l / r) * jonesValue r l| := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ sin (π * l / r))]
  have h6 := abs_add_le ((-1) ^ l * deviation (π / r) l) (smoothPart (π * l / r))
  have h7 := abs_sub_abs_le_abs_sub ((-1) ^ l * deviation (π / r) l) (-smoothPart (π * l / r))
  rw [sub_neg_eq_add, abs_neg, ← e, ← h5, h4] at h7
  rw [← e, ← h5, h4] at h6
  have h8 := abs_nonneg (jonesValue r l)
  have h9 := abs_nonneg (deviation (π / r) l)
  refine ⟨hs0, ?_, ?_⟩ <;> nlinarith

/-- The sum of a symmetric nonnegative function is at most twice the sum over one half. -/
theorem sum_range_le_two_mul {F : ℕ → ℝ} {R : ℕ} (h0 : ∀ l, 0 ≤ F l)
    (hs : ∀ l, 0 < l → l < 2 * R → F (2 * R - l) = F l) :
    ∑ l ∈ range (2 * R), F l ≤ 2 * ∑ l ∈ range (R + 1), F l := by
  have e : ∑ j ∈ range R, F (R + j) ≤ ∑ l ∈ range (R + 1), F l := by
    rw [← sum_range_reflect, sum_range_succ']
    refine le_add_of_le_of_nonneg (le_of_eq (sum_congr rfl fun k hk => ?_)) (h0 0)
    have := mem_range.1 hk
    rw [← hs (k + 1) (by omega) (by omega)]
    congr 1
    omega
  have e' : ∑ l ∈ range R, F l ≤ ∑ l ∈ range (R + 1), F l := by
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (h0 R)
  rw [two_mul R, sum_range_add]
  linarith

/-- The terms of the power sums are symmetric in the colour. -/
theorem sin_sq_mul_jonesValue_sub {r l : ℕ} (p : ℕ) (h0 : 0 < l) (h : l < r) :
    sin (π * (r - l : ℕ) / r) ^ 2 * |jonesValue r (r - l)| ^ p =
      sin (π * l / r) ^ 2 * |jonesValue r l| ^ p := by
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [jonesValue_sub h0 h, show π * ((r - l : ℕ) : ℝ) / r = π - π * l / r by
    rw [Nat.cast_sub h.le]; field_simp, sin_pi_sub]

/-- The terms of the alternating sum are bounded by the deviation. -/
theorem sin_sq_mul_abs_jonesValue_le {r l : ℕ} (h : l ≤ r) :
    sin (π * l / r) ^ 2 * |jonesValue r l| ≤ |deviation (π / r) l| + 1 / 5 := by
  have h' : (l : ℝ) ≤ r := by exact_mod_cast h
  have hpi := pi_pos
  have hx0 : 0 ≤ π * l / r := by positivity
  have hx1 : π * l / r ≤ π := by
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right hpi.le (div_le_one_of_le₀ h' (by positivity))
  have hs0 : 0 ≤ sin (π * l / r) := sin_nonneg_of_nonneg_of_le_pi hx0 hx1
  have hs1 := sin_le_one (π * l / r)
  have e := sin_mul_jonesValue_eq r l
  have e1 : (l : ℝ) * (π / r) = π * l / r := by ring
  rw [e1] at e
  have h1 : sin (π * l / r) * |jonesValue r l| ≤
      |deviation (π / r) l| + |smoothPart (π * l / r)| := by
    rw [← abs_of_nonneg hs0, ← abs_mul, e]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have h2 : sin (π * l / r) * |smoothPart (π * l / r)| ≤ 1 / 5 := by
    have h3 : 3 - 2 * cos (2 * (π * l / r)) = 1 + 4 * sin (π * l / r) ^ 2 := by
      rw [cos_two_mul]
      linear_combination (-4) * sin_sq_add_cos_sq (π * l / r)
    rw [smoothPart, h3, abs_of_nonneg (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left h1 hs0
  have h4 := mul_le_mul_of_nonneg_right hs1 (abs_nonneg (deviation (π / r) l))
  nlinarith

/-- The deviation is not small on average: the alternating sum of the coloured Jones values has a
large exact value, of which the smooth part gives only a fraction. -/
theorem le_sum_abs_deviation {n : ℕ} (hn : 1 ≤ n) :
    1 / 5 * (n : ℝ) ≤ ∑ j ∈ range (2 * n + 1), |deviation (π / (2 * (3 * n) : ℕ)) (n + j)| := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := sum_neg_one_pow_mul_jonesValue (R := 3 * n) (by omega)
  have h2 : (3 * (n : ℝ)) ≤ 2 * ∑ l ∈ range (3 * n + 1),
      sin (π * l / (2 * (3 * n) : ℕ)) ^ 2 * |jonesValue (2 * (3 * n)) l| ^ 1 := by
    refine le_trans ?_ (sum_range_le_two_mul (R := 3 * n) (fun l => by positivity)
      (fun l h3 h4 => sin_sq_mul_jonesValue_sub 1 h3 h4))
    have h3 : |∑ l ∈ range (2 * (3 * n)), (-1 : ℝ) ^ l *
        (sin (π * l / (2 * (3 * n) : ℕ)) ^ 2 * jonesValue (2 * (3 * n)) l)| = 3 * n := by
      rw [h1, abs_neg, abs_of_nonneg (by positivity)]
      push_cast; ring
    rw [← h3]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun l _ => ?_))
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      pow_one]
  have h3 : ∀ l ≤ 3 * n, sin (π * l / (2 * (3 * n) : ℕ)) ^ 2 * |jonesValue (2 * (3 * n)) l| ^ 1 ≤
      |deviation (π / (2 * (3 * n) : ℕ)) l| + 1 / 5 := fun l hl => by
    rw [pow_one]
    exact sin_sq_mul_abs_jonesValue_le (by omega)
  have h4 : ∑ l ∈ range (3 * n + 1),
      sin (π * l / (2 * (3 * n) : ℕ)) ^ 2 * |jonesValue (2 * (3 * n)) l| ^ 1 ≤
        ∑ l ∈ range (3 * n + 1), |deviation (π / (2 * (3 * n) : ℕ)) l| + (3 * n + 1) * (1 / 5) := by
    refine (sum_le_sum fun l hl => h3 l (by have := mem_range.1 hl; omega)).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
  have h5 : ∑ l ∈ range n, |deviation (π / (2 * (3 * n) : ℕ)) l| ≤ n * (1 / 2) := by
    refine (sum_le_card_nsmul _ _ (1 / 2) fun l hl => abs_deviation_le (by omega) ?_).trans
      (le_of_eq ?_)
    · have := mem_range.1 hl
      omega
    · rw [card_range, nsmul_eq_mul]
  have h6 := sum_range_add (fun l => |deviation (π / (2 * (3 * n) : ℕ)) l|) n (2 * n + 1)
  rw [show n + (2 * n + 1) = 3 * n + 1 by ring] at h6
  linarith

/-- The step of the level `6 n`. -/
theorem mesh_eq {n : ℕ} (hn : 0 < n) : 6 * n * (π / (2 * (3 * n) : ℕ)) = π := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  field_simp
  ring

/-- A bound of the deviation is at least a power of the level. -/
theorem le_mul_pow {n N : ℕ} {B : ℝ} (hN : 64 ≤ N) (hNn : N ^ 3 ≤ n) (hnN : n ≤ 2 * N ^ 3)
    (hB1 : 1 ≤ B) (hB : ∀ j ≤ 3 * n, |deviation (π / (2 * (3 * n) : ℕ)) j| ≤ B) :
    (n : ℝ) ≤ 10 ^ 63 * (B ^ 16 * N) := by
  have hn : 64 ≤ n := hN.trans ((Nat.le_self_pow (by norm_num) N).trans hNn)
  have hn0 : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have h := mesh_eq (by omega : 0 < n)
  have hθ := mesh_pos (by omega) h
  have hθ1 : π / (2 * (3 * n) : ℕ) ≤ 1 / 2 := by
    have := mesh_lt h
    nlinarith
  have s1 := (isNearSolution_deviation hθ hθ1).sum_pow_le h hN hNn hnN hB1 hB
  have s2 := le_sum_abs_deviation (by omega : 1 ≤ n)
  have s3 := pow_sum_le_card_mul_sum_pow (s := range (2 * n + 1))
    (f := fun j => |deviation (π / (2 * (3 * n) : ℕ)) (n + j)|) (fun j _ => abs_nonneg _) 15
  simp only [Nat.reduceAdd, Even.pow_abs (show Even 16 by decide), card_range] at s3
  have s4 : (1 / 5 * (n : ℝ)) ^ 16 ≤ (3 * n) ^ 15 * (10 ^ 44 * B ^ 16 * N) := by
    refine (pow_le_pow_left₀ (by positivity) s2 16).trans (s3.trans ?_)
    have e : ((2 * n + 1 : ℕ) : ℝ) ≤ 3 * n := by push_cast; linarith
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) e 15) s1
      (sum_nonneg fun j _ => by positivity) (by positivity)
  have s5 : (n : ℝ) * n ^ 15 ≤ 5 ^ 16 * 3 ^ 15 * 10 ^ 44 * (B ^ 16 * N) * n ^ 15 := by
    have e : (1 / 5 * (n : ℝ)) ^ 16 = n * n ^ 15 / 5 ^ 16 := by ring
    rw [e, div_le_iff₀ (by positivity)] at s4
    refine s4.trans (le_of_eq ?_)
    ring
  have s6 := le_of_mul_le_mul_right s5 (by positivity)
  have hBN : 0 ≤ B ^ 16 * (N : ℝ) := by positivity
  norm_num at s6 ⊢
  linarith

/-- The sum of the `p`-th powers of the coloured Jones values is at most the contribution of `N`
colours near the maximum, up to a constant. -/
theorem powerSum_le {n N p : ℕ} {B : ℝ} (hN : 64 ≤ N) (hNn : N ^ 3 ≤ n) (hnN : n ≤ 2 * N ^ 3)
    (hB1 : 1 ≤ B) (hB : ∀ j ≤ 3 * n, |deviation (π / (2 * (3 * n) : ℕ)) j| ≤ B)
    (hp : 16 ≤ p) (hp' : Even p) :
    powerSum p (2 * (3 * n)) ≤ 2 ^ (2 * p) * 10 ^ 64 * (B ^ p * N) := by
  have hn : 64 ≤ n := hN.trans ((Nat.le_self_pow (by norm_num) N).trans hNn)
  have hn0 : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have h := mesh_eq (by omega : 0 < n)
  have hθ := mesh_pos (by omega) h
  have hθ1 : π / (2 * (3 * n) : ℕ) ≤ 1 / 2 := by
    have := mesh_lt h
    nlinarith
  have s1 := (isNearSolution_deviation hθ hθ1).sum_pow_le h hN hNn hnN hB1 hB
  have s2 := le_mul_pow hN hNn hnN hB1 hB
  have hpow : B ^ 16 ≤ B ^ p := pow_le_pow_right₀ hB1 hp
  have t1 : powerSum p (2 * (3 * n)) ≤ 2 * ∑ l ∈ range (3 * n + 1),
      sin (π * l / (2 * (3 * n) : ℕ)) ^ 2 * |jonesValue (2 * (3 * n)) l| ^ p := by
    refine le_trans (le_of_eq ?_) (sum_range_le_two_mul (R := 3 * n) (fun l => by positivity)
      (fun l h3 h4 => sin_sq_mul_jonesValue_sub p h3 h4))
    refine sum_congr rfl fun l _ => ?_
    rw [hp'.pow_abs]
  have t2 : ∑ l ∈ range n, sin (π * l / (2 * (3 * n) : ℕ)) ^ 2 * |jonesValue (2 * (3 * n)) l| ^ p ≤
      n * 1 := by
    refine (sum_le_card_nsmul _ _ 1 fun l hl => ?_).trans (le_of_eq ?_)
    · have := mem_range.1 hl
      obtain ⟨j0, j1⟩ := jonesValue_mem_Icc (by omega : 6 * l ≤ 2 * (3 * n))
      exact mul_le_one₀ (sin_sq_le_one _) (by positivity)
        (pow_le_one₀ (abs_nonneg _) (by rwa [abs_of_nonneg j0]))
    · rw [card_range, nsmul_eq_mul]
  have t3 : ∀ j ∈ range (2 * n + 1), sin (π * (n + j : ℕ) / (2 * (3 * n) : ℕ)) ^ 2 *
      |jonesValue (2 * (3 * n)) (n + j)| ^ p ≤
        2 ^ (2 * p - 1) * (B ^ (p - 16) * deviation (π / (2 * (3 * n) : ℕ)) (n + j) ^ 16) +
          2 ^ (p - 1) := by
    intro j hj
    have := mem_range.1 hj
    obtain ⟨_, j1, _⟩ := abs_jonesValue_bounds (r := 2 * (3 * n)) (l := n + j) (by omega) (by omega)
      (by omega)
    have hd := hB (n + j) (by omega)
    have e16 : deviation (π / (2 * (3 * n) : ℕ)) (n + j) ^ 16 =
      |deviation (π / (2 * (3 * n) : ℕ)) (n + j)| ^ 16 := (Even.pow_abs (by decide) _).symm
    rw [e16]
    have hd0 := abs_nonneg (deviation (π / (2 * (3 * n) : ℕ)) (n + j))
    generalize |deviation (π / (2 * (3 * n) : ℕ)) (n + j)| = x at *
    refine (mul_le_of_le_one_left (by positivity) (sin_sq_le_one _)).trans ?_
    refine (pow_le_pow_left₀ (abs_nonneg _) j1 p).trans ?_
    refine (add_pow_le (by positivity) zero_le_one p).trans ?_
    have e1 : x ^ p ≤ B ^ (p - 16) * x ^ 16 := by
      rw [← Nat.sub_add_cancel hp, pow_add, Nat.add_sub_cancel]
      gcongr
    have e2 : (2 : ℝ) ^ (2 * p - 1) = 2 ^ (p - 1) * 2 ^ p := by
      rw [← pow_add]
      congr 1
      omega
    rw [one_pow, mul_add, mul_one, mul_pow, e2]
    have := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 2 ^ (p - 1) * 2 ^ p)
    linarith
  have t4 : ∑ j ∈ range (2 * n + 1), sin (π * (n + j : ℕ) / (2 * (3 * n) : ℕ)) ^ 2 *
      |jonesValue (2 * (3 * n)) (n + j)| ^ p ≤
        2 ^ (2 * p - 1) * (10 ^ 44 * (B ^ p * N)) + (2 * n + 1) * 2 ^ (p - 1) := by
    refine (sum_le_sum t3).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    have e1 : B ^ p = B ^ (p - 16) * B ^ 16 := by rw [← pow_add, Nat.sub_add_cancel hp]
    have e2 := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ B ^ (p - 16))
    have e3 : B ^ (p - 16) * (10 ^ 44 * B ^ 16 * N) = 10 ^ 44 * (B ^ p * N) := by rw [e1]; ring
    rw [e3] at e2
    have e4 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 2 ^ (2 * p - 1))
    have e5 : ((2 * n + 1 : ℕ) : ℝ) = 2 * n + 1 := by push_cast; ring
    rw [e5]
    linarith
  have t5 := sum_range_add (fun l => sin (π * l / (2 * (3 * n) : ℕ)) ^ 2 *
    |jonesValue (2 * (3 * n)) l| ^ p) n (2 * n + 1)
  rw [show n + (2 * n + 1) = 3 * n + 1 by ring] at t5
  have p1 : (2 : ℝ) ^ (2 * p) = 2 * 2 ^ (2 * p - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have p2 : (2 : ℝ) ^ p = 2 * 2 ^ (p - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have p3 : (2 : ℝ) ^ (2 * p) = 2 ^ p * 2 ^ p := by rw [two_mul, pow_add]
  have p4 : (4 : ℝ) ≤ 2 ^ p := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ one_le_two (by omega)
  have s3 : (n : ℝ) ≤ 10 ^ 63 * (B ^ p * N) := s2.trans (by gcongr)
  have hX : 0 ≤ B ^ p * (N : ℝ) := by positivity
  generalize B ^ p * (N : ℝ) = X at *
  have t6 : powerSum p (2 * (3 * n)) ≤ 2 ^ (2 * p) * (10 ^ 44 * X) + (2 + 3 * 2 ^ p) * n := by
    have : (2 * (n : ℝ) + 1) * 2 ^ (p - 1) ≤ 3 * n * 2 ^ (p - 1) := by gcongr; linarith
    rw [p1, p2]
    linarith
  have t7 : (2 + 3 * 2 ^ p) * (n : ℝ) ≤ 2 ^ (2 * p) * (10 ^ 63 * X) := by
    have : (2 + 3 * 2 ^ p : ℝ) ≤ 2 ^ (2 * p) := by rw [p3]; nlinarith
    exact mul_le_mul this s3 (by positivity) (by positivity)
  have t8 : 0 ≤ (2 : ℝ) ^ (2 * p) * X := by positivity
  refine t6.trans ?_
  norm_num at t7 ⊢
  linarith

/-- The maximum of the deviation is large, and the sum of the `p`-th powers of the coloured Jones
values is at least the contribution of `N` colours near the maximum, up to a constant. -/
theorem le_powerSum {n N p l : ℕ} (hN : 10 ^ 40 ≤ N) (hNn : N ^ 3 ≤ n) (hnN : n ≤ 2 * N ^ 3)
    (hl : l ≤ 3 * n)
    (hmax : ∀ j ≤ 3 * n, |deviation (π / (2 * (3 * n) : ℕ)) j| ≤
      |deviation (π / (2 * (3 * n) : ℕ)) l|)
    (hp : Even p) :
    10 ≤ |deviation (π / (2 * (3 * n) : ℕ)) l| ∧
      |deviation (π / (2 * (3 * n) : ℕ)) l| ^ p * N ≤
        4 ^ (p + 1) * 10 ^ 13 * powerSum p (2 * (3 * n)) := by
  have hnN' : 10 ^ 80 * N ≤ n := by
    refine le_trans ?_ hNn
    have := Nat.mul_le_mul (Nat.mul_le_mul hN hN) (le_refl N)
    calc 10 ^ 80 * N = 10 ^ 40 * 10 ^ 40 * N := by ring
      _ ≤ N * N * N := this
      _ = N ^ 3 := by ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (10 : ℝ) ^ 40 ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN0
  have hNr : (N : ℝ) ^ 3 ≤ n := by exact_mod_cast hNn
  have h := mesh_eq (by omega : 0 < n)
  have hθ := mesh_pos (by omega) h
  have hθ1 : π / (2 * (3 * n) : ℕ) ≤ 1 / 2 := by
    have := mesh_lt h
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    nlinarith
  have hu := isNearSolution_deviation hθ hθ1
  -- the maximum is large
  have hB : 10 ≤ |deviation (π / (2 * (3 * n) : ℕ)) l| := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 := le_mul_pow (B := 10) (by omega) hNn hnN (by norm_num)
      (fun j hj => (hmax j hj).trans hlt.le)
    have h2 : (N : ℝ) ^ 2 * N ≤ 10 ^ 79 * N := by
      have e : (N : ℝ) ^ 2 * N = (N : ℝ) ^ 3 := by ring
      rw [e]
      refine hNr.trans (h1.trans (le_of_eq ?_))
      ring
    have h3 := le_of_mul_le_mul_right h2 hN1
    have h4 := pow_le_pow_left₀ (by positivity) hN0 2
    norm_num at h3 h4
    linarith
  refine ⟨hB, ?_⟩
  have hln : n ≤ l := by
    by_contra hlt
    have := abs_deviation_le (r := 2 * (3 * n)) (l := l) (by omega) (by omega)
    linarith
  -- the maximum is near the turning point
  have hdist : |(l : ℝ) - 2 * n| ≤ 10 ^ 22 * N := by
    have h1 := hu.decay h (by omega) hNn hnN (by linarith) hmax hln hl
    rw [← Even.pow_abs (show Even 16 by decide), mul_assoc, mul_comm (10 ^ 43 : ℝ), mul_assoc] at h1
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc ((l : ℝ) - 2 * n) ^ 2 ≤ (N : ℝ) ^ 2 * 10 ^ 43 := h2
      _ ≤ (N : ℝ) ^ 2 * 10 ^ 44 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (10 ^ 22 * (N : ℝ)) ^ 2 := by ring
  have h1 : 2 * n ≤ l + 10 ^ 22 * N := by
    have : 2 * (n : ℝ) ≤ l + 10 ^ 22 * N := by linarith [(abs_le.1 hdist).1]
    exact_mod_cast this
  have h2 : l ≤ 2 * n + 10 ^ 22 * N := by
    have : (l : ℝ) ≤ 2 * n + 10 ^ 22 * N := by linarith [(abs_le.1 hdist).2]
    exact_mod_cast this
  -- the values near the maximum
  have hnear : ∀ i, 10 ^ 13 * i ≤ N → |deviation (π / (2 * (3 * n) : ℕ)) l| / 2 ≤
      |deviation (π / (2 * (3 * n) : ℕ)) (l + i)| := by
    intro i hi
    rcases le_total 0 (deviation (π / (2 * (3 * n) : ℕ)) l) with h3 | h3
    · exact (hu.half_le_near_max h hN hNn (by linarith) hmax (abs_of_nonneg h3).symm h1 h2 hi).trans
        (le_abs_self _)
    · refine (hu.neg.half_le_near_max h hN hNn (by linarith) (fun j hj => ?_)
        (abs_of_nonpos h3).symm h1 h2 hi).trans ?_
      · rw [Pi.neg_apply, abs_neg]
        exact hmax j hj
      · exact neg_le_abs _
  obtain ⟨M, hM⟩ : ∃ M, |deviation (π / (2 * (3 * n) : ℕ)) l| = M := ⟨_, rfl⟩
  rw [hM] at hB hnear ⊢
  obtain ⟨k, hk⟩ : ∃ k, k = N / 10 ^ 13 + 1 := ⟨_, rfl⟩
  have hterm : ∀ j ∈ Ico l (l + k), 1 / 4 * (M / 4) ^ p ≤
      sin (π * j / (2 * (3 * n) : ℕ)) ^ 2 * jonesValue (2 * (3 * n)) j ^ p := by
    intro j hj
    rw [mem_Ico] at hj
    obtain ⟨i, rfl⟩ : ∃ i, j = l + i := ⟨j - l, by omega⟩
    obtain ⟨s0, _, j1⟩ := abs_jonesValue_bounds (r := 2 * (3 * n)) (l := l + i) (by omega)
      (by omega) (by omega)
    have h3 := hnear i (by omega)
    rw [← hp.pow_abs (jonesValue _ _)]
    have h4 : (1 / 4 : ℝ) ≤ sin (π * (l + i : ℕ) / (2 * (3 * n) : ℕ)) ^ 2 := by nlinarith
    have h5 : M / 4 ≤ |jonesValue (2 * (3 * n)) (l + i)| := by linarith
    gcongr
  have hsum : (k : ℝ) * (1 / 4 * (M / 4) ^ p) ≤ powerSum p (2 * (3 * n)) := by
    have h3 := card_nsmul_le_sum _ _ _ hterm
    rw [Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul] at h3
    refine h3.trans (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => ?_)
    · rw [mem_Ico] at hj
      rw [mem_range]
      omega
    · exact mul_nonneg (sq_nonneg _) (hp.pow_nonneg _)
  have hkN : (N : ℝ) ≤ 10 ^ 13 * k := by exact_mod_cast (by omega : N ≤ 10 ^ 13 * k)
  have h6 : M ^ p = 4 ^ p * (M / 4) ^ p := by rw [← mul_pow]; congr 1; ring
  rw [h6, pow_succ]
  have h7 : 4 ^ p * (M / 4) ^ p * (N : ℝ) ≤ 4 ^ p * (M / 4) ^ p * (10 ^ 13 * k) := by gcongr
  have h8 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 4 ^ p * 4 * 10 ^ 13)
  linarith

/-- The two power sums compare with each other through the number `N` of colours in the peak. -/
theorem powerSum_sq_bounds {n N : ℕ} (hN : 10 ^ 40 ≤ N) (hNn : N ^ 3 ≤ n) (hnN : n ≤ 2 * N ^ 3) :
    powerSum 16 (6 * n) ^ 2 ≤ 10 ^ 181 * (N * powerSum 32 (6 * n)) ∧
      N * powerSum 32 (6 * n) ≤ 10 ^ 181 * powerSum 16 (6 * n) ^ 2 := by
  obtain ⟨l, hl, hmax⟩ := exists_max_image (range (3 * n + 1))
    (fun j => |deviation (π / (2 * (3 * n) : ℕ)) j|) ⟨0, by simp⟩
  have hl' : l ≤ 3 * n := by have := mem_range.1 hl; omega
  have hmax' : ∀ j ≤ 3 * n, |deviation (π / (2 * (3 * n) : ℕ)) j| ≤
      |deviation (π / (2 * (3 * n) : ℕ)) l| := fun j hj => hmax j (mem_range.2 (by omega))
  obtain ⟨h0, l16⟩ := le_powerSum hN hNn hnN hl' hmax' (show Even 16 by decide)
  obtain ⟨_, l32⟩ := le_powerSum hN hNn hnN hl' hmax' (show Even 32 by decide)
  have h1 := h0.trans' (show (1 : ℝ) ≤ 10 by norm_num)
  have u16 := powerSum_le (by omega) hNn hnN h1 hmax' le_rfl (show Even 16 by decide)
  have u32 := powerSum_le (by omega) hNn hnN h1 hmax' (by norm_num) (show Even 32 by decide)
  rw [show 6 * n = 2 * (3 * n) by ring]
  generalize |deviation (π / (2 * (3 * n) : ℕ)) l| = M at *
  have n16 : 0 ≤ powerSum 16 (2 * (3 * n)) :=
    sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (Even.pow_nonneg (by decide) _)
  have n32 : 0 ≤ powerSum 32 (2 * (3 * n)) :=
    sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (Even.pow_nonneg (by decide) _)
  generalize powerSum 16 (2 * (3 * n)) = S at *
  generalize powerSum 32 (2 * (3 * n)) = T at *
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  constructor
  · have a1 := pow_le_pow_left₀ n16 u16 2
    have a2 := mul_le_mul_of_nonneg_left l32 hN0
    have a3 : (2 ^ (2 * 16) * 10 ^ 64 * (M ^ 16 * (N : ℝ))) ^ 2 =
        2 ^ 64 * 10 ^ 128 * (N * (M ^ 32 * N)) := by ring
    have a4 : 0 ≤ (N : ℝ) * T := by positivity
    rw [a3] at a1
    norm_num at a1 a2 ⊢
    linarith
  · have a1 := mul_le_mul_of_nonneg_left u32 hN0
    have a2 := pow_le_pow_left₀ (by positivity) l16 2
    have a3 : (N : ℝ) * (2 ^ (2 * 32) * 10 ^ 64 * (M ^ 32 * N)) =
        2 ^ 64 * 10 ^ 64 * (M ^ 16 * N) ^ 2 := by ring
    have a4 : (4 ^ (16 + 1) * 10 ^ 13 * S) ^ 2 = (4 ^ 17 * 10 ^ 13) ^ 2 * S ^ 2 := by ring
    have a5 : 0 ≤ S ^ 2 := sq_nonneg S
    rw [a3] at a1
    rw [a4] at a2
    norm_num at a1 a2 ⊢
    linarith

/-- **The width of the peak.**  At the level `6 n` the coloured Jones values of the figure-eight
knot have a peak at the colour `2 n` of a width of the order of the cube root of `n`: the square of
the sum of their sixteenth powers is comparable with the sum of the thirty-second powers times the
cube root. -/
theorem powerSum_isTheta : (fun n : ℕ => powerSum 16 (6 * n) ^ 2) =Θ[atTop]
    fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) * powerSum 32 (6 * n) := by
  have hN : Tendsto (fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  have key : ∀ᶠ n : ℕ in atTop, ∃ N : ℕ, (N : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) ∧
      (n : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * N ∧
      powerSum 16 (6 * n) ^ 2 ≤ 10 ^ 181 * (N * powerSum 32 (6 * n)) ∧
      N * powerSum 32 (6 * n) ≤ 10 ^ 181 * powerSum 16 (6 * n) ^ 2 := by
    filter_upwards [hN.eventually_ge_atTop (10 ^ 40)] with n hn
    have h1 := Nat.floor_le (rpow_nonneg n.cast_nonneg (1 / 3 : ℝ) : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ))
    have h2 := (Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 3 : ℝ))).le
    have h3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
      rw [← rpow_natCast, ← rpow_mul n.cast_nonneg]
      norm_num
    generalize ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ = N at *
    have hN4 : (10 : ℝ) ^ 40 ≤ N := by exact_mod_cast hn
    have hN5 : (10 : ℝ) ≤ N := le_trans (by norm_num) hN4
    refine ⟨N, h1, h2.trans (by linarith), powerSum_sq_bounds hn ?_ ?_⟩
    · have : (N : ℝ) ^ 3 ≤ n := by
        rw [← h3]
        exact pow_le_pow_left₀ (by positivity) h1 3
      exact_mod_cast this
    · have : (n : ℝ) ≤ 2 * (N : ℝ) ^ 3 := by
        rw [← h3]
        refine (pow_le_pow_left₀ (rpow_nonneg n.cast_nonneg _) h2 3).trans ?_
        nlinarith [sq_nonneg (N : ℝ), mul_nonneg (sub_nonneg.2 hN5) (sq_nonneg (N : ℝ))]
      exact_mod_cast this
  have n32 : ∀ n, 0 ≤ powerSum 32 (6 * n) := fun n =>
    sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (Even.pow_nonneg (by decide) _)
  constructor
  · refine IsBigO.of_bound (10 ^ 181) ?_
    filter_upwards [key] with n ⟨N, h1, h2, h3, h4⟩
    rw [norm_of_nonneg (sq_nonneg _), norm_of_nonneg (mul_nonneg (by positivity) (n32 n))]
    refine h3.trans ?_
    have := mul_le_mul_of_nonneg_right h1 (n32 n)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  · refine IsBigO.of_bound (2 * 10 ^ 181) ?_
    filter_upwards [key] with n ⟨N, h1, h2, h3, h4⟩
    rw [norm_of_nonneg (sq_nonneg _), norm_of_nonneg (mul_nonneg (by positivity) (n32 n))]
    have := mul_le_mul_of_nonneg_right h2 (n32 n)
    linarith

end FurtherProofs.FigureEight
