/-
The sums of a quotient of infinite products over its translates.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.EulerProduct

/-!
# Sums over translates

The integrand of the state integral of the figure-eight knot is a product of a function of
`exp (2 π i z)` and one of `exp (-2 π i z / τ)`.  Both are quotients of an entire function and a
theta function, and so are their sums over the translates by multiples of the other period.
-/

noncomputable section

open Complex Filter Metric Topology

open scoped Real

namespace FurtherTheorems.StateIntegral

/-- The numerator of the translate by `n τ` of the function with the parameters `a`, `b`. -/
def term (τ : ℂ) (a b n : ℤ) (z : ℂ) : ℂ :=
  wave ((a + n) * z + (a * n + (n ^ 2 + b ^ 2) / 2) * τ) * eulerProduct τ (z + n * τ) *
    eulerProduct τ (z + (n + b) * τ)

/-- The numerator of the sum over the translates by `n τ` with `n ≥ -M`. -/
def translateSum (τ : ℂ) (a b : ℤ) (M : ℕ) (z : ℂ) : ℂ := ∑' n : ℕ, term τ a b (n - M) z

variable {τ : ℂ} {a b : ℤ}

theorem term_add_int (n k : ℤ) (z : ℂ) : term τ a b n (z + k) = term τ a b n z := by
  rw [term, term, add_right_comm z, eulerProduct_add_int, add_right_comm z, eulerProduct_add_int,
    mul_add, add_right_comm, wave_add _ ((a + n : ℂ) * k)]
  rw [show (a + n : ℂ) * k = ((a + n) * k : ℤ) by push_cast; rfl, wave_intCast, mul_one]

theorem translateSum_add_int (M : ℕ) (k : ℤ) (z : ℂ) :
    translateSum τ a b M (z + k) = translateSum τ a b M z :=
  tsum_congr fun _ => term_add_int _ k z

variable (hτ : 0 < τ.im)

include hτ

/-- The translates as quotients by the theta function. -/
theorem term_div_theta (n : ℤ) (z : ℂ) :
    term τ a b 0 (z + n * τ) / theta τ (z + n * τ) = term τ a b n z / theta τ z := by
  rw [← theta_add_int_mul hτ z n, term, term, ← mul_div_mul_right _ _ (wave_ne_zero
    (n * z + n ^ 2 * τ / 2)), mul_right_comm _ _ (wave _), mul_right_comm _ _ (wave _), ← wave_add]
  push_cast
  ring_nf

/-- The first relation of the terms. -/
theorem term_eq (n : ℤ) (z : ℂ) : term τ a b n z =
    term τ (a + 1) (b + 1) n z + wave (-(b + 1 / 2) * τ) * term τ a (b + 1) n z := by
  rw [term, term, term, eulerProduct_eq hτ (z + (n + b) * τ)]
  have e1 : wave (((a + 1 : ℤ) + n) * z + ((a + 1 : ℤ) * n + (n ^ 2 + (b + 1 : ℤ) ^ 2) / 2) * τ) =
      wave ((a + n) * z + (a * n + (n ^ 2 + b ^ 2) / 2) * τ) *
        wave (z + (n + b) * τ + τ / 2) := by
    rw [← wave_add]
    push_cast
    ring_nf
  have e2 : wave (-(b + 1 / 2) * τ) *
      wave ((a + n) * z + (a * n + (n ^ 2 + (b + 1 : ℤ) ^ 2) / 2) * τ) =
        wave ((a + n) * z + (a * n + (n ^ 2 + b ^ 2) / 2) * τ) := by
    rw [← wave_add]
    push_cast
    ring_nf
  have e3 : z + (n + (b + 1 : ℤ)) * τ = z + (n + b) * τ + τ := by
    push_cast
    ring
  rw [e1, e3]
  linear_combination -(eulerProduct τ (z + n * τ) * eulerProduct τ (z + (n + b) * τ + τ)) * e2

/-- The second relation of the terms. -/
theorem term_succ_add (n : ℤ) (z : ℂ) :
    term τ a b (n + 1) z + wave (-(τ / 2)) * term τ (a + 1) b (n + 1) z =
      wave ((a - b) * τ) * term τ (a + 1) (b + 1) n z := by
  rw [term, term, term, eulerProduct_eq hτ (z + n * τ)]
  have e1 : wave (-(τ / 2)) * wave (((a + 1 : ℤ) + (n + 1 : ℤ)) * z +
      ((a + 1 : ℤ) * (n + 1 : ℤ) + ((n + 1 : ℤ) ^ 2 + b ^ 2) / 2) * τ) =
        wave ((a + (n + 1 : ℤ)) * z + (a * (n + 1 : ℤ) + ((n + 1 : ℤ) ^ 2 + b ^ 2) / 2) * τ) *
          wave (z + n * τ + τ / 2) := by
    rw [← wave_add, ← wave_add]
    push_cast
    ring_nf
  have e2 : wave ((a - b) * τ) *
      wave (((a + 1 : ℤ) + n) * z + ((a + 1 : ℤ) * n + (n ^ 2 + (b + 1 : ℤ) ^ 2) / 2) * τ) =
        wave ((a + (n + 1 : ℤ)) * z + (a * (n + 1 : ℤ) + ((n + 1 : ℤ) ^ 2 + b ^ 2) / 2) * τ) := by
    rw [← wave_add]
    push_cast
    ring_nf
  have e3 : z + (n + 1 : ℤ) * τ = z + n * τ + τ := by
    push_cast
    ring
  have e4 : z + ((n + 1 : ℤ) + b) * τ = z + (n + (b + 1 : ℤ)) * τ := by
    push_cast
    ring
  rw [e3, e4]
  linear_combination (eulerProduct τ (z + n * τ + τ) *
    eulerProduct τ (z + (n + (b + 1 : ℤ)) * τ)) * (e1 - (1 + wave (z + n * τ + τ / 2)) * e2)

/-- The terms decay faster than a geometric series. -/
theorem exists_norm_term_le (a b : ℤ) (M : ℕ) (R : ℝ) :
    ∃ C : ℝ, ∀ (n : ℕ) (z : ℂ), |z.im| ≤ R → ‖term τ a b (n - M) z‖ ≤ C * Real.exp (-n) := by
  have hπ := Real.pi_pos
  have hq := sub_pos.2 (norm_wave_lt_one hτ)
  set T := τ.im with hT
  set N : ℝ := M + |(b : ℝ)| with hN
  set B := Real.exp (Real.exp (2 * π * (R + N * T)) / (1 - ‖wave τ‖)) with hB
  set c := 2 * π * (R + |(a : ℝ)| * T) + 1 with hc
  set D := 2 * π * |(a : ℝ)| * R + M + c ^ 2 / (4 * π * T) with hD
  have hE (z : ℂ) (k : ℝ) (hz : |z.im| ≤ R) (hk : -N ≤ k) : ‖eulerProduct τ (z + k * τ)‖ ≤ B := by
    refine (norm_eulerProduct_le hτ _).trans (Real.exp_le_exp.2 ?_)
    refine div_le_div_of_nonneg_right ?_ hq.le
    rw [norm_wave, Real.exp_le_exp, add_im, add_im, im_ofReal_mul, div_ofNat_im, ← hT]
    have := (abs_le.1 hz).1
    nlinarith [mul_le_mul_of_nonneg_right hk hτ.le]
  refine ⟨Real.exp D * B * B, fun n z hz => ?_⟩
  have hR : 0 ≤ R := (abs_nonneg _).trans hz
  set k : ℤ := n - M with hk
  have hkn : (k : ℝ) = n - M := by
    rw [hk]
    push_cast
    ring
  have h1 := hE z k hz (by
    rw [hkn, hN]
    have := abs_nonneg (b : ℝ)
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith)
  have h2 := hE z (k + b) hz (by
    rw [hkn, hN]
    have := neg_abs_le (b : ℝ)
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith)
  have h3 : ‖wave ((a + k) * z + (a * k + (k ^ 2 + b ^ 2) / 2) * τ)‖ ≤
      Real.exp D * Real.exp (-n) := by
    rw [norm_wave, ← Real.exp_add, Real.exp_le_exp]
    have e : ((a + k) * z + (a * k + (k ^ 2 + b ^ 2) / 2) * τ).im =
        (a + k) * z.im + (a * k + (k ^ 2 + b ^ 2) / 2) * T := by
      rw [add_im, show (a + k : ℂ) = ((a + k : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul,
        show (a * k + (k ^ 2 + b ^ 2) / 2 : ℂ) = ((a * k + (k ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) by
          push_cast; rfl, im_ofReal_mul]
    rw [e]
    have i1 : c * |(k : ℝ)| - π * T * k ^ 2 ≤ c ^ 2 / (4 * π * T) := by
      rw [le_div_iff₀ (by positivity), ← sq_abs (k : ℝ)]
      linarith [sq_nonneg (2 * π * T * |(k : ℝ)| - c)]
    have i2 : -((a + k) * z.im) ≤ (|(a : ℝ)| + |(k : ℝ)|) * R := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (abs_add_le _ _) hz (abs_nonneg _) (by positivity)
    have i3 : -(a * k : ℝ) ≤ |(a : ℝ)| * |(k : ℝ)| := by
      rw [← abs_mul]
      exact neg_le_abs _
    have i4 : (n : ℝ) ≤ |(k : ℝ)| + M := by
      have := le_abs_self (k : ℝ)
      linarith
    have i5 : 0 ≤ (b : ℝ) ^ 2 * T := by positivity
    nlinarith [mul_le_mul_of_nonneg_left i2 hπ.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right i3 hτ.le) hπ.le,
      mul_nonneg hπ.le i5]
  rw [term, norm_mul, norm_mul]
  have h1' : ‖eulerProduct τ (z + (k : ℂ) * τ)‖ ≤ B := by exact_mod_cast h1
  have h2' : ‖eulerProduct τ (z + ((k : ℂ) + b) * τ)‖ ≤ B := by exact_mod_cast h2
  calc _ ≤ Real.exp D * Real.exp (-n) * B * B := by gcongr
    _ = _ := by ring

theorem summable_norm_term (a b : ℤ) (M : ℕ) (z : ℂ) :
    Summable fun n : ℕ => ‖term τ a b (n - M) z‖ := by
  obtain ⟨C, hC⟩ := exists_norm_term_le hτ a b M |z.im|
  exact (Real.summable_exp_neg_nat.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _)
    fun n => hC n z le_rfl

theorem summable_term (a b : ℤ) (M : ℕ) (z : ℂ) : Summable fun n : ℕ => term τ a b (n - M) z :=
  (summable_norm_term hτ a b M z).of_norm

theorem differentiable_term (a b n : ℤ) : Differentiable ℂ (term τ a b n) :=
  ((differentiable_wave.comp (by fun_prop)).mul
    ((differentiable_eulerProduct hτ).comp (by fun_prop))).mul
      ((differentiable_eulerProduct hτ).comp (by fun_prop))

/-- The sums are entire. -/
theorem differentiable_translateSum (a b : ℤ) (M : ℕ) :
    Differentiable ℂ (translateSum τ a b M) := by
  intro z
  obtain ⟨C, hC⟩ := exists_norm_term_le hτ a b M (|z.im| + 1)
  refine (differentiableOn_tsum_of_summable_norm (Real.summable_exp_neg_nat.mul_left C)
    (fun n => (differentiable_term hτ a b _).differentiableOn) isOpen_ball fun n w hw =>
      hC n w ?_).differentiableAt (ball_mem_nhds z one_pos)
  have h : |(w - z).im| ≤ 1 := (abs_im_le_norm _).trans (mem_ball_iff_norm.1 hw).le
  rw [sub_im] at h
  linarith [abs_sub_abs_le_abs_sub w.im z.im]

/-- The first relation of the sums. -/
theorem translateSum_eq (M : ℕ) (z : ℂ) : translateSum τ a b M z =
    translateSum τ (a + 1) (b + 1) M z +
      wave (-(b + 1 / 2) * τ) * translateSum τ a (b + 1) M z := by
  rw [translateSum, translateSum, translateSum, ← tsum_mul_left,
    ← (summable_term hτ _ _ M z).tsum_add ((summable_term hτ _ _ M z).mul_left _)]
  exact tsum_congr fun _ => term_eq hτ _ z

/-- The second relation of the sums. -/
theorem translateSum_add (M : ℕ) (z : ℂ) :
    translateSum τ a b M z + wave (-(τ / 2)) * translateSum τ (a + 1) b M z =
      wave ((a - b) * τ) * translateSum τ (a + 1) (b + 1) (M + 1) z := by
  rw [translateSum, translateSum, translateSum, ← tsum_mul_left, ← tsum_mul_left,
    ← (summable_term hτ _ _ M z).tsum_add ((summable_term hτ _ _ M z).mul_left _)]
  refine tsum_congr fun n => ?_
  have := term_succ_add (a := a) (b := b) hτ (n - (M + 1 : ℕ)) z
  rwa [show (n : ℤ) - (M + 1 : ℕ) + 1 = n - M by push_cast; ring] at this

/-- One more translate. -/
theorem translateSum_succ (M : ℕ) (z : ℂ) :
    translateSum τ a b (M + 1) z = term τ a b (-(M + 1 : ℕ)) z + translateSum τ a b M z := by
  rw [translateSum, (summable_term hτ a b (M + 1) z).tsum_eq_zero_add, translateSum, Nat.cast_zero,
    zero_sub]
  refine congrArg _ (tsum_congr fun n => ?_)
  congr 1
  push_cast
  ring

/-- At the centre of the parallelogram the products with negative translation vanish. -/
theorem eulerProduct_centre {n : ℤ} (hn : n < 0) : eulerProduct τ ((1 + τ) / 2 + n * τ) = 0 := by
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - 1 by lia)
  refine (eulerProduct_eq_zero_iff hτ).2 ⟨j, ?_⟩
  have : (j : ℂ) = -n - 1 := by exact_mod_cast hj.symm
  rw [this, ← wave_half]
  ring_nf

end FurtherTheorems.StateIntegral

end
