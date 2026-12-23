import Canon.Lemmas.FurtherProofs.FigureEightGrowth.Recursion
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The turning point of the recursion of the figure-eight knot

The recursion of the coloured Jones values of the figure-eight knot at `exp (2πi/(6n))` changes its
character at the colour `2n`: its solutions are exponential before and oscillate after it.  This
file contains the estimates of its coefficients on both sides.  The step `θ` satisfies
`6 n θ = π`, and the phase of the colour `l` is `(2 l + 1) θ`.

## Main definitions

* `FurtherProofs.FigureEight.stiffness`: the coefficient of the square in the energy.

## Main results

* `FurtherProofs.FigureEight.left_turn`: convexity before the turning point.
* `FurtherProofs.FigureEight.abs_turn_le`: small coefficients near the turning point.
* `FurtherProofs.FigureEight.stiffness_near`: linear growth of the stiffness after it.
-/

open Real

namespace FurtherProofs.FigureEight

/-- The stiffness at the phase `x`: the coefficient of the square in the energy. -/
noncomputable def stiffness (θ x : ℝ) : ℝ := (1 - 2 / cos θ * cos x) ^ 2 - (2 / cos θ) ^ 2

/-- The stiffness and the coefficient of the recursion belong to one turn. -/
theorem turn_sq_add (θ x : ℝ) : turn θ x ^ 2 + sin x ^ 2 * stiffness θ x = 1 := by
  rw [turn, stiffness]
  generalize 2 / cos θ = g
  have h := sin_sq_add_cos_sq x
  have h' : cos x ^ 2 = 1 - sin x ^ 2 := by linarith
  linear_combination (1 + g ^ 2 * sin x ^ 2) * h

/-- The distance of the coefficient of the recursion from `1`, as a product. -/
theorem one_sub_turn (θ x : ℝ) :
    1 - turn θ x = (1 - cos x) * (1 - 2 / cos θ * (1 + cos x)) := by
  rw [turn]
  linear_combination (-(2 / cos θ)) * sin_sq_add_cos_sq x

/-- The growth of the stiffness over two steps of the phase. -/
theorem stiffness_sub {θ : ℝ} (hθ : cos θ ≠ 0) (a : ℝ) :
    stiffness θ (a + θ) - stiffness θ (a - θ) =
      8 * (sin θ / cos θ) * (sin a * (1 - 2 * cos a)) := by
  have e : 2 / cos θ * cos θ = 2 := div_mul_cancel₀ _ hθ
  have e' : sin θ / cos θ = 2 / cos θ * sin θ / 2 := by ring
  rw [stiffness, stiffness, e', cos_add, cos_sub]
  generalize 2 / cos θ = g at *
  linear_combination (-4 * g * sin a * sin θ * cos a) * e


/-- The step is positive. -/
theorem mesh_pos {θ : ℝ} {n : ℕ} (hn : 0 < n) (h : 6 * n * θ = π) : 0 < θ := by
  have h1 : 0 < (n : ℝ) := by exact_mod_cast hn
  by_contra h2
  have := pi_pos
  nlinarith [mul_nonneg h1.le (sub_nonneg.2 (not_lt.1 h2))]

/-- The step is less than `0.53 / n`. -/
theorem mesh_lt {θ : ℝ} {n : ℕ} (h : 6 * n * θ = π) : θ * n < 53 / 100 := by
  have := pi_lt_d2
  linarith

/-- The step is greater than `0.52 / n`. -/
theorem lt_mesh {θ : ℝ} {n : ℕ} (h : 6 * n * θ = π) : 52 / 100 < θ * n := by
  have := pi_gt_d2
  linarith

/-- The factor `2 / cos θ` is at least `2`. -/
theorem two_le_two_div_cos {θ : ℝ} (h : 0 < cos θ) : 2 ≤ 2 / cos θ := by
  rw [le_div_iff₀ h]
  linarith [cos_le_one θ]

/-- A lower bound for the square root of three. -/
theorem sqrt_three_gt : 1732 / 1000 < √3 := lt_sqrt_of_sq_lt (by norm_num)

/-- An upper bound for the square root of three. -/
theorem sqrt_three_lt : √3 < 1733 / 1000 := by
  rw [sqrt_lt' (by norm_num)]
  norm_num

/-- The cosine near the turning point. -/
theorem cos_two_pi_div_three_sub (δ : ℝ) :
    cos (2 * π / 3 - δ) = -(cos δ / 2) + √3 / 2 * sin δ := by
  rw [show 2 * π / 3 - δ = π - (π / 3 + δ) by ring, cos_pi_sub, cos_add, cos_pi_div_three,
    sin_pi_div_three]
  ring

/-- Before the turning point the recursion is convex, in proportion to the distance. -/
theorem left_turn {θ : ℝ} {n l : ℕ} (h : 6 * n * θ = π) (hn : 2 ≤ n) (h1 : n ≤ 2 * l)
    (h2 : l < 2 * n) :
    7 / 100 * ((2 * n - l) / n) ≤ (turn θ ((2 * l + 1) * θ) - 1) / sin ((2 * l + 1) * θ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1' : (n : ℝ) ≤ 2 * l := by exact_mod_cast h1
  have h2' : (l : ℝ) + 1 ≤ 2 * n := by exact_mod_cast h2
  have hθ := mesh_pos (by omega) h
  have hpi := pi_pos
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, by nlinarith⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (2 * (2 * n - l) - 1) * θ := ⟨_, rfl⟩
  have hx : ((2 : ℝ) * l + 1) * θ = 2 * π / 3 - δ := by rw [hδ, ← h]; ring
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact mul_nonneg (by linarith) hθ.le
  have hδ1 : δ ≤ π / 2 := by rw [hδ, ← h]; nlinarith
  have hs : 0 < sin ((2 * l + 1) * θ) := sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hc := cos_two_pi_div_three_sub δ
  rw [← hx] at hc
  have hsδ := mul_le_sin hδ0 hδ1
  have h3 : 57 / 100 * ((2 * n - l) / n) ≤ 1 + 2 * cos ((2 * l + 1) * θ) := by
    have e : 2 / π * δ = (2 * (2 * n - l) - 1) / (3 * n) := by
      rw [hδ, ← h]; field_simp; ring
    have h4 : (2 * n - l) / (3 * n) ≤ sin δ := by
      refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (e ▸ hsδ)
      linarith
    have h5 := sqrt_three_gt
    have h6 := cos_le_one δ
    have h7 : (0 : ℝ) ≤ (2 * n - l) / (3 * n) := div_nonneg (by linarith) (by linarith)
    have h8 : ((2 : ℝ) * n - l) / n = 3 * ((2 * n - l) / (3 * n)) := by field_simp
    rw [h8]
    nlinarith
  have h4 : cos ((2 * l + 1) * θ) ≤ 867 / 1000 := by
    have h5 : cos ((2 * l + 1) * θ) ≤ cos (π / 6) := by
      refine cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
      · nlinarith
      · rw [← h]; nlinarith
    rw [cos_pi_div_six] at h5
    linarith [sqrt_three_lt]
  have h5 := one_sub_turn θ ((2 * l + 1) * θ)
  have h6 := two_le_two_div_cos hcos
  have h7 := neg_one_le_cos ((2 * l + 1) * θ)
  have h9 : (0 : ℝ) ≤ (2 * n - l) / n := div_nonneg (by linarith) (by linarith)
  have h8 : 7 / 100 * ((2 * n - l) / n) ≤ turn θ ((2 * l + 1) * θ) - 1 := by
    have h10 : 57 / 100 * ((2 * n - l) / n) ≤ 2 / cos θ * (1 + cos ((2 * l + 1) * θ)) - 1 := by
      nlinarith
    have h11 : 133 / 1000 * (57 / 100 * ((2 * n - l) / n)) ≤
        (1 - cos ((2 * l + 1) * θ)) * (2 / cos θ * (1 + cos ((2 * l + 1) * θ)) - 1) := by
      refine mul_le_mul (by linarith) h10 (by positivity) (by linarith)
    linarith
  exact h8.trans (le_div_self (le_trans (by positivity) h8) hs (sin_le_one _))


/-- The sine of the phase is at least `1/2` in the middle region. -/
theorem half_le_sin {θ : ℝ} {n l : ℕ} (h : 6 * n * θ = π) (hn : 0 < n) (h1 : n ≤ 2 * l)
    (h2 : 2 * l + 1 ≤ 5 * n) : 1 / 2 ≤ sin ((2 * l + 1) * θ) := by
  have hθ := mesh_pos hn h
  have h1' : (n : ℝ) ≤ 2 * l := by exact_mod_cast h1
  have h2' : 2 * (l : ℝ) + 1 ≤ 5 * n := by exact_mod_cast h2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx1 : π / 6 ≤ (2 * l + 1) * θ := by rw [← h]; nlinarith
  have hx2 : (2 * l + 1) * θ ≤ π - π / 6 := by rw [← h]; nlinarith
  have hpi := pi_pos
  have hs : 0 ≤ sin ((2 * l + 1) * θ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hc1 : cos ((2 * l + 1) * θ) ≤ √3 / 2 := by
    rw [← cos_pi_div_six]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hx1
  have hc2 : -(√3 / 2) ≤ cos ((2 * l + 1) * θ) := by
    rw [← cos_pi_div_six, ← cos_pi_sub]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hx2
  have h3 : (√3) ^ 2 = 3 := sq_sqrt (by norm_num)
  have h4 := sin_sq_add_cos_sq ((2 * l + 1) * θ)
  have h5 : cos ((2 * l + 1) * θ) ^ 2 ≤ (√3 / 2) ^ 2 := sq_le_sq' hc2 hc1
  nlinarith

/-- The factor `2 / cos θ` is close to `2`. -/
theorem two_div_cos_le {θ : ℝ} (h0 : 0 ≤ θ) (h : θ ≤ 1 / 2) : 2 / cos θ ≤ 2 + θ := by
  have h1 := one_sub_sq_div_two_le_cos (x := θ)
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

/-- The recursion has small coefficients near the turning point. -/
theorem abs_turn_le {θ : ℝ} {n l : ℕ} (h : 6 * n * θ = π) (hn : 2 ≤ n) (h1 : n ≤ 2 * l)
    (h2 : 2 * l + 1 ≤ 5 * n) :
    |(1 - turn θ ((2 * l + 1) * θ)) / sin ((2 * l + 1) * θ)| ≤
      10 * ((|(l : ℝ) - 2 * n| + 1) / n) := by
  have hθ := mesh_pos (by omega) h
  have hs := half_le_sin h (by omega) h1 h2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hθn := mesh_lt h
  have hθ1 : θ ≤ 1 / 2 := by nlinarith
  have hcos : 0 < cos θ := by
    have := one_sub_sq_div_two_le_cos (x := θ)
    nlinarith
  have hg := two_div_cos_le hθ.le hθ1
  have hg' := two_le_two_div_cos hcos
  have e1 : |1 + 2 * cos ((2 * l + 1) * θ)| ≤ 2 * ((2 * |(l : ℝ) - 2 * n| + 1) * θ) := by
    have h3 := abs_cos_sub_cos_le ((2 * l + 1) * θ) (2 * π / 3)
    have h4 : cos (2 * π / 3) = -(1 / 2) := by
      rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
    have h5 : (2 * l + 1) * θ - 2 * π / 3 = (2 * ((l : ℝ) - 2 * n) + 1) * θ := by rw [← h]; ring
    have h6 : |(2 * ((l : ℝ) - 2 * n) + 1) * θ| ≤ (2 * |(l : ℝ) - 2 * n| + 1) * θ := by
      rw [abs_mul, abs_of_pos hθ]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) hθ.le
      rw [abs_mul, abs_two, abs_one]
    rw [h4, h5] at h3
    have h7 : 1 + 2 * cos ((2 * l + 1) * θ) = 2 * (cos ((2 * l + 1) * θ) - -(1 / 2)) := by ring
    rw [h7, abs_mul, abs_two]
    linarith
  have e2 : |1 - 2 / cos θ * (1 + cos ((2 * l + 1) * θ))| ≤ 4 * ((|(l : ℝ) - 2 * n| + 1) * θ) := by
    have h3 : 1 - 2 / cos θ * (1 + cos ((2 * l + 1) * θ)) =
        -(1 + 2 * cos ((2 * l + 1) * θ)) - (2 / cos θ - 2) * (1 + cos ((2 * l + 1) * θ)) := by ring
    have h4 : |(2 / cos θ - 2) * (1 + cos ((2 * l + 1) * θ))| ≤ θ * 2 := by
      have h5 := neg_one_le_cos ((2 * l + 1) * θ)
      have h6 := cos_le_one ((2 * l + 1) * θ)
      rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) hθ.le
    rw [h3]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith
  rw [one_sub_turn, abs_div, abs_mul, abs_of_pos (by linarith : 0 < sin ((2 * l + 1) * θ)),
    div_le_iff₀ (by linarith)]
  have e3 : |1 - cos ((2 * l + 1) * θ)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [neg_one_le_cos ((2 * l + 1) * θ), cos_le_one ((2 * l + 1) * θ)]
  have e4 : (|(l : ℝ) - 2 * n| + 1) * θ ≤ 53 / 100 * ((|(l : ℝ) - 2 * n| + 1) / n) := by
    have h3 : θ ≤ 53 / 100 / n := by
      rw [le_div_iff₀ (by linarith)]
      exact hθn.le
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    ring
  have e5 : 0 ≤ (|(l : ℝ) - 2 * n| + 1) / n := by positivity
  calc |1 - cos ((2 * l + 1) * θ)| * |1 - 2 / cos θ * (1 + cos ((2 * l + 1) * θ))|
      ≤ 2 * (4 * ((|(l : ℝ) - 2 * n| + 1) * θ)) := mul_le_mul e3 e2 (abs_nonneg _) (by norm_num)
    _ ≤ 10 * ((|(l : ℝ) - 2 * n| + 1) / n) * (1 / 2) := by linarith
    _ ≤ 10 * ((|(l : ℝ) - 2 * n| + 1) / n) * sin ((2 * l + 1) * θ) := by gcongr


/-- The growth of the stiffness in one step of the colour. -/
theorem stiffness_succ_sub {θ : ℝ} (hθ : cos θ ≠ 0) (l : ℕ) :
    stiffness θ ((2 * (l + 1 : ℕ) + 1) * θ) - stiffness θ ((2 * l + 1) * θ) =
      8 * (sin θ / cos θ) *
        (sin (2 * ((l + 1 : ℕ) * θ)) * (1 - 2 * cos (2 * ((l + 1 : ℕ) * θ)))) := by
  rw [← stiffness_sub hθ]
  congr 2 <;> push_cast <;> ring

/-- The stiffness at the first phase after the turning point. -/
theorem stiffness_start {θ : ℝ} {n : ℕ} (h : 6 * n * θ = π) (hn : 6 ≤ n) :
    0 ≤ stiffness θ ((2 * (2 * n : ℕ) + 1) * θ) ∧
      stiffness θ ((2 * (2 * n : ℕ) + 1) * θ) ≤ 8 * (sin θ / cos θ) * √3 := by
  have hθ := mesh_pos (by omega) h
  have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hθn := mesh_lt h
  have hθ1 : θ ≤ 1 / 10 := by nlinarith
  have hc := one_sub_sq_div_two_le_cos (x := θ)
  have hcos : 0 < cos θ := by nlinarith
  have hs : 9 / 10 * θ ≤ sin θ := by
    have := sin_gt_sub_cube hθ
    nlinarith
  have h3 := sqrt_three_gt
  have e : (2 * (2 * n : ℕ) + 1) * θ = 2 * π / 3 - -θ := by rw [← h]; push_cast; ring
  have hx := cos_two_pi_div_three_sub (-θ)
  rw [← e, cos_neg, sin_neg] at hx
  constructor
  · have h4 : stiffness θ ((2 * (2 * n : ℕ) + 1) * θ) =
        (1 - 2 / cos θ * (1 + cos ((2 * (2 * n : ℕ) + 1) * θ))) *
          (1 + 2 / cos θ * (1 - cos ((2 * (2 * n : ℕ) + 1) * θ))) := by rw [stiffness]; ring
    rw [h4]
    refine mul_nonneg ?_ ?_
    · rw [sub_nonneg, div_mul_eq_mul_div, div_le_one hcos, hx]
      nlinarith
    · have := cos_le_one ((2 * (2 * n : ℕ) + 1) * θ)
      have : 0 ≤ 2 / cos θ * (1 - cos ((2 * (2 * n : ℕ) + 1) * θ)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
  · have h4 := stiffness_sub hcos.ne' (2 * π / 3)
    rw [show 2 * π / 3 + θ = (2 * (2 * n : ℕ) + 1) * θ by rw [e]; ring] at h4
    have h5 : sin (2 * π / 3) * (1 - 2 * cos (2 * π / 3)) = √3 := by
      rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, sin_pi_sub, cos_pi_div_three,
        sin_pi_div_three]
      ring
    rw [h5] at h4
    have h6 : stiffness θ (2 * π / 3 - θ) ≤ 0 := by
      have hy := cos_two_pi_div_three_sub θ
      have h7 : stiffness θ (2 * π / 3 - θ) =
        (1 - 2 / cos θ * (1 + cos (2 * π / 3 - θ))) *
          (1 + 2 / cos θ * (1 - cos (2 * π / 3 - θ))) := by rw [stiffness]; ring
      rw [h7]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ ?_
      · rw [sub_nonpos, div_mul_eq_mul_div, one_le_div hcos, hy]
        nlinarith [cos_le_one θ]
      · have := cos_le_one (2 * π / 3 - θ)
        have : 0 ≤ 2 / cos θ * (1 - cos (2 * π / 3 - θ)) :=
          mul_nonneg (by positivity) (by linarith)
        linarith
    linarith


/-- The growth of the stiffness is nearly constant after the turning point. -/
theorem slope_near {θ : ℝ} {n m : ℕ} (h : 6 * n * θ = π) (hn : 0 < n) (hm : 1000 * m ≤ n) :
    172 / 100 ≤ sin (2 * ((2 * n + m : ℕ) * θ)) * (1 - 2 * cos (2 * ((2 * n + m : ℕ) * θ))) ∧
      sin (2 * ((2 * n + m : ℕ) * θ)) * (1 - 2 * cos (2 * ((2 * n + m : ℕ) * θ))) ≤
        1745 / 1000 := by
  have hθ := mesh_pos hn h
  have hθn := mesh_lt h
  have hm' : 1000 * (m : ℝ) ≤ n := by exact_mod_cast hm
  have e : 2 * ((2 * n + m : ℕ) * θ) - 2 * π / 3 = 2 * m * θ := by rw [← h]; push_cast; ring
  have e1 : |2 * (m : ℝ) * θ| ≤ 11 / 10000 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have h1 := abs_sin_sub_sin_le (2 * ((2 * n + m : ℕ) * θ)) (2 * π / 3)
  have h2 := abs_cos_sub_cos_le (2 * ((2 * n + m : ℕ) * θ)) (2 * π / 3)
  have h3 : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have h4 : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  rw [e, h4] at h1
  rw [e, h3] at h2
  obtain ⟨h5, h6⟩ := abs_le.1 (h1.trans e1)
  obtain ⟨h7, h8⟩ := abs_le.1 (h2.trans e1)
  have h9 := sqrt_three_gt
  have h10 := sqrt_three_lt
  constructor
  · calc (172 / 100 : ℝ) ≤ 864 / 1000 * (1997 / 1000) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  · calc _ ≤ (868 / 1000 * (2003 / 1000) : ℝ) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      _ ≤ _ := by norm_num

/-- Bounds for the tangent of the step. -/
theorem tan_bounds {θ : ℝ} {n : ℕ} (h : 6 * n * θ = π) (hn : 10 ≤ n) :
    416 / 100 / n ≤ 8 * (sin θ / cos θ) ∧ 8 * (sin θ / cos θ) ≤ 43 / 10 / n := by
  have hθ := mesh_pos (by omega) h
  have hn6 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hθn := mesh_lt h
  have hθn' := lt_mesh h
  have hθ1 : θ ≤ 53 / 1000 := by nlinarith
  have hc := one_sub_sq_div_two_le_cos (x := θ)
  have hcos : 998 / 1000 ≤ cos θ := by nlinarith
  rw [← tan_eq_sin_div_cos]
  constructor
  · rw [div_le_iff₀ (by linarith)]
    have := le_tan hθ.le (by linarith [pi_gt_d2])
    nlinarith
  · rw [le_div_iff₀ (by linarith), tan_eq_sin_div_cos, mul_div_assoc', div_mul_eq_mul_div,
      div_le_iff₀ (by linarith)]
    have := sin_le hθ.le
    nlinarith

/-- The stiffness grows linearly after the turning point. -/
theorem stiffness_near {θ : ℝ} {n m : ℕ} (h : 6 * n * θ = π) (hn : 10 ≤ n) (hm : 1000 * m ≤ n) :
    172 / 100 * (8 * (sin θ / cos θ)) * m ≤ stiffness θ ((2 * (2 * n + m : ℕ) + 1) * θ) ∧
      stiffness θ ((2 * (2 * n + m : ℕ) + 1) * θ) ≤
        1745 / 1000 * (8 * (sin θ / cos θ)) * (m + 1) := by
  have hθ := mesh_pos (by omega) h
  have hn6 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hθn := mesh_lt h
  have hc := one_sub_sq_div_two_le_cos (x := θ)
  have hcos : 0 < cos θ := by nlinarith
  have ht : 0 ≤ 8 * (sin θ / cos θ) := le_trans (by positivity) (tan_bounds h hn).1
  induction m with
  | zero =>
    obtain ⟨h1, h2⟩ := stiffness_start h (by omega)
    refine ⟨by simpa using h1, ?_⟩
    have := mul_le_mul_of_nonneg_left sqrt_three_lt.le ht
    simp only [add_zero, Nat.cast_zero, zero_add, mul_one]
    linarith
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := slope_near h (by omega) hm
    have h5 := stiffness_succ_sub hcos.ne' (2 * n + m)
    rw [add_assoc] at h5
    have h6 := mul_le_mul_of_nonneg_left h3 ht
    have h7 := mul_le_mul_of_nonneg_left h4 ht
    rw [← h5] at h6 h7
    push_cast at *
    constructor <;> linarith


/-- The coefficients of the recursion just after the turning point. -/
theorem turn_near {θ : ℝ} {n m : ℕ} (h : 6 * n * θ = π) (hn : 10 ≤ n)
    (hm : 1000 * (m + 1) ≤ n) :
    4 / 5 ≤ turn θ ((2 * (2 * n + m : ℕ) + 1) * θ) * sin ((2 * (2 * n + m : ℕ) + 1) * θ) ∧
      turn θ ((2 * (2 * n + m : ℕ) + 1) * θ) * sin ((2 * (2 * n + m : ℕ) + 1) * θ) ≤ 87 / 100 ∧
      sin ((2 * (2 * n + m : ℕ) + 1) * θ) ^ 2 ≤ 76 / 100 := by
  have hθ := mesh_pos (by omega) h
  have hθn := mesh_lt h
  have hn6 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := one_sub_sq_div_two_le_cos (x := θ)
  have hcos : 0 < cos θ := by nlinarith
  have hm' : 1000 * ((m : ℝ) + 1) ≤ n := by exact_mod_cast hm
  have hD := (stiffness_near h hn (by omega : 1000 * m ≤ n)).1
  have ht : 0 ≤ 8 * (sin θ / cos θ) := le_trans (by positivity) (tan_bounds h hn).1
  have hD0 : 0 ≤ stiffness θ ((2 * (2 * n + m : ℕ) + 1) * θ) := le_trans (by positivity) hD
  have e : (2 * (2 * n + m : ℕ) + 1) * θ - 2 * π / 3 = (2 * m + 1) * θ := by
    rw [← h]; push_cast; ring
  have hK := turn_sq_add θ ((2 * (2 * n + m : ℕ) + 1) * θ)
  have hK' : turn θ ((2 * (2 * n + m : ℕ) + 1) * θ) =
    cos ((2 * (2 * n + m : ℕ) + 1) * θ) + 2 / cos θ * sin ((2 * (2 * n + m : ℕ) + 1) * θ) ^ 2 := rfl
  generalize (2 * ((2 * n + m : ℕ) : ℝ) + 1) * θ = x at *
  have e1 : |(2 * (m : ℝ) + 1) * θ| ≤ 11 / 10000 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have h1 := abs_sin_sub_sin_le x (2 * π / 3)
  have h2 := abs_cos_sub_cos_le x (2 * π / 3)
  have h3 : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have h4 : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  rw [e, h4] at h1
  rw [e, h3] at h2
  obtain ⟨h5, h6⟩ := abs_le.1 (h1.trans e1)
  obtain ⟨h7, h8⟩ := abs_le.1 (h2.trans e1)
  have h9 := sqrt_three_gt
  have h10 := sqrt_three_lt
  have s1 : 864 / 1000 ≤ sin x := by linarith
  have s2 : sin x ≤ 868 / 1000 := by linarith
  have hg := two_le_two_div_cos hcos
  have k1 : 99 / 100 ≤ turn θ x := by
    have : 746 / 1000 ≤ sin x ^ 2 := by nlinarith
    have : 2 * (746 / 1000) ≤ 2 / cos θ * sin x ^ 2 := by gcongr
    linarith
  have k2 : turn θ x ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg (sin x)) hD0]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- The sine of the phase is positive up to the middle colour. -/
theorem sin_phase_pos {θ : ℝ} {n l : ℕ} (h : 6 * n * θ = π) (hn : 0 < n) (h2 : l + 1 ≤ 3 * n) :
    0 < sin ((2 * l + 1) * θ) := by
  have hθ := mesh_pos hn h
  have h2' : (l : ℝ) + 1 ≤ 3 * n := by exact_mod_cast h2
  refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [← h]
  nlinarith

/-- The stiffness increases from the turning point to the middle colour. -/
theorem stiffness_increase {θ : ℝ} {n l : ℕ} (h : 6 * n * θ = π) (hn : 10 ≤ n) (h1 : 2 * n ≤ l)
    (h2 : l + 2 ≤ 3 * n) :
    0 < cos ((l + 1 : ℕ) * θ) ∧ 24 * θ * cos ((l + 1 : ℕ) * θ) ≤
      stiffness θ ((2 * (l + 1 : ℕ) + 1) * θ) - stiffness θ ((2 * l + 1) * θ) := by
  have hθ := mesh_pos (by omega) h
  have hθn := mesh_lt h
  have hn6 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ1 : θ ≤ 53 / 1000 := by nlinarith
  have hc := one_sub_sq_div_two_le_cos (x := θ)
  have hcos : 0 < cos θ := by nlinarith
  have h1' : 2 * (n : ℝ) + 1 ≤ (l + 1 : ℕ) := by exact_mod_cast (by omega : 2 * n + 1 ≤ l + 1)
  have h2' : ((l + 1 : ℕ) : ℝ) + 1 ≤ 3 * n := by exact_mod_cast (by omega : l + 1 + 1 ≤ 3 * n)
  rw [stiffness_succ_sub hcos.ne']
  obtain ⟨a, ha⟩ : ∃ a, ((l + 1 : ℕ) : ℝ) * θ = a := ⟨_, rfl⟩
  have ha1 : π / 3 ≤ a := by rw [← ha, ← h]; nlinarith
  have ha2 : a + θ ≤ π / 2 := by rw [← ha, ← h]; nlinarith
  have hpi := pi_pos
  rw [ha]
  have c0 : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s0 : √3 / 2 ≤ sin a := by
    rw [← sin_pi_div_three]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) ha1
  have c1 : cos (2 * a) ≤ -(1 / 2) := by
    rw [cos_two_mul]
    nlinarith [sin_sq_add_cos_sq a, sqrt_three_gt, mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have t0 : θ ≤ sin θ / cos θ := by
    rw [← tan_eq_sin_div_cos]
    exact le_tan hθ.le (by linarith)
  refine ⟨c0, ?_⟩
  have h3 := sqrt_three_gt
  have h4 : 15 / 10 * cos a ≤ sin (2 * a) := by
    rw [sin_two_mul]
    nlinarith
  calc 24 * θ * cos a = 8 * θ * (15 / 10 * cos a * 2) := by ring
    _ ≤ 8 * (sin θ / cos θ) * (sin (2 * a) * (1 - 2 * cos (2 * a))) := by
        refine mul_le_mul (by linarith) (mul_le_mul h4 (by linarith) (by norm_num) ?_)
          (by positivity) (by linarith)
        exact le_trans (by positivity) h4

/-- The stiffness is positive after the turning point. -/
theorem stiffness_pos {θ : ℝ} {n l : ℕ} (h : 6 * n * θ = π) (hn : 10 ≤ n) (h1 : 2 * n + 1 ≤ l)
    (h2 : l + 1 ≤ 3 * n) : 0 < stiffness θ ((2 * l + 1) * θ) := by
  have hθ := mesh_pos (by omega) h
  induction l, h1 using Nat.le_induction with
  | base =>
    obtain ⟨h3, h4⟩ := stiffness_increase h hn (le_refl (2 * n)) (by omega)
    have h5 := (stiffness_start h (by omega)).1
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 24) hθ) h3
    linarith
  | succ l hl ih =>
    obtain ⟨h3, h4⟩ := stiffness_increase h hn (show 2 * n ≤ l by omega) (by omega)
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 24) hθ) h3
    have := ih (by omega)
    linarith

/-- The stiffness in the range where the corrected energy is used. -/
theorem stiffness_near_turning {θ : ℝ} {n m : ℕ} (h : 6 * n * θ = π) (hn : 10 ≤ n)
    (hm : 1000 * (m + 1) ≤ n) (hm3 : 32 * n ≤ m ^ 3) :
    100 * (1 / (m : ℝ)) ^ 2 ≤ stiffness θ ((2 * (2 * n + m : ℕ) + 1) * θ) ∧
      stiffness θ ((2 * (2 * n + m : ℕ) + 1) * θ) ≤ 1 / 100 ∧
      stiffness θ ((2 * (2 * n + m + 1 : ℕ) + 1) * θ) -
        stiffness θ ((2 * (2 * n + m : ℕ) + 1) * θ) ≤
          11 / 10 * stiffness θ ((2 * (2 * n + m : ℕ) + 1) * θ) * (1 / m) := by
  have hθ := mesh_pos (by omega) h
  have hθn := mesh_lt h
  have hn6 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ1 : θ ≤ 53 / 1000 := by nlinarith
  have hc := one_sub_sq_div_two_le_cos (x := θ)
  have hcos : 0 < cos θ := by nlinarith
  have hm' : 1000 * ((m : ℝ) + 1) ≤ n := by exact_mod_cast hm
  have hm3' : 32 * (n : ℝ) ≤ (m : ℝ) ^ 3 := by exact_mod_cast hm3
  have hm0 : 0 < (m : ℝ) := by
    by_contra h0
    have h1 : (m : ℝ) = 0 := le_antisymm (not_lt.1 h0) m.cast_nonneg
    rw [h1] at hm3'
    norm_num at hm3'
    linarith
  obtain ⟨h1, h2⟩ := stiffness_near h hn (by omega : 1000 * m ≤ n)
  obtain ⟨t1, t2⟩ := tan_bounds h hn
  have t0 : 0 < 8 * (sin θ / cos θ) := lt_of_lt_of_le (by positivity) t1
  have h3 := (slope_near h (by omega) hm).2
  have h4 := stiffness_succ_sub hcos.ne' (2 * n + m)
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ h1
    calc 100 * (1 / (m : ℝ)) ^ 2 ≤ 172 / 100 * (416 / 100 / n) * m := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          have : 172 / 100 * (416 / 100 / (n : ℝ)) * m * m ^ 2 =
              172 / 100 * (416 / 100) * m ^ 3 / n := by ring
          rw [this, le_div_iff₀ (by linarith)]
          linarith
      _ ≤ _ := by gcongr
  · refine h2.trans ?_
    calc 1745 / 1000 * (8 * (sin θ / cos θ)) * ((m : ℝ) + 1)
        ≤ 1745 / 1000 * (43 / 10 / n) * ((m : ℝ) + 1) := by gcongr
      _ = 1745 / 1000 * (43 / 10) * ((m : ℝ) + 1) / n := by ring
      _ ≤ 1 / 100 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
  · rw [h4]
    calc 8 * (sin θ / cos θ) * _ ≤ 8 * (sin θ / cos θ) * (1745 / 1000) :=
          mul_le_mul_of_nonneg_left h3 t0.le
      _ ≤ 11 / 10 * (172 / 100 * (8 * (sin θ / cos θ)) * m) * (1 / m) := by
          rw [mul_one_div, le_div_iff₀ hm0]
          nlinarith [mul_pos t0 hm0]
      _ ≤ _ := by gcongr

end FurtherProofs.FigureEight
