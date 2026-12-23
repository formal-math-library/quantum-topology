/-
Fundamental solutions of the figure-eight knot multiplied by a series.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightFundamental
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightIntegral

/-!
# Fundamental solutions multiplied by a series

The fundamental solutions of the figure-eight knot, multiplied by `1 - 2 q`, are still a basis of
the solutions of its q-difference equations.  They vanish at `q = 1 / 2`, where the state integral
does not, so it does not factorise through them.

## Main results

* `FurtherTheorems.StateIntegral.FigureEight.exists_not_isFundamentalPair_smul`
-/

noncomputable section

open Complex

open scoped Real

namespace FurtherTheorems.StateIntegral.FigureEight

open FigureEightDescendant (casoratian gZero gOne)

/-- There is a parameter `b` of modulus less than one at which `q` is `1 / 2`. -/
theorem exists_exp_eq_half : ∃ b : ℂ, 0 < b.re ∧ 0 < (b ^ 2).im ∧
    exp (2 * π * I * b ^ 2) = 1 / 2 ∧ b.re < b⁻¹.re := by
  set r := √(Real.log 2 / (4 * π))
  have hl := Real.log_pos one_lt_two
  have hr₀ : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr₁ : r ^ 2 = Real.log 2 / (4 * π) := Real.sq_sqrt (by positivity)
  have e : (r * (1 + I) : ℂ) ^ 2 = (Real.log 2 / (2 * π) : ℝ) * I := by
    rw [mul_pow, ← ofReal_pow, hr₁, show (1 + I) ^ 2 = 2 * I by linear_combination I_sq]
    push_cast
    ring
  refine ⟨r * (1 + I), by simpa using hr₀, ?_, ?_, ?_⟩
  · rw [e, im_ofReal_mul, I_im, mul_one]
    positivity
  · have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [e, show 2 * π * I * ((Real.log 2 / (2 * π) : ℝ) * I) = ((-Real.log 2 : ℝ) : ℂ) by
      push_cast
      field_simp
      linear_combination (Real.log 2 : ℂ) * I_sq, ← ofReal_exp, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  · have h1 : normSq (r * (1 + I) : ℂ) = 2 * r ^ 2 := by
      rw [normSq_mul, normSq_ofReal, normSq_apply]
      simp
      ring
    have h2 : 2 * r ^ 2 < 1 := by
      rw [hr₁, ← mul_div_assoc, div_lt_one (by positivity)]
      nlinarith [Real.log_two_lt_d9, Real.pi_gt_three]
    rw [inv_re, h1, lt_div_iff₀ (by positivity), show (r * (1 + I) : ℂ).re = r by simp]
    nlinarith

/-- For one of these parameters and an integer `k` the values of `G⁰` and `G¹` in the state integral
do not cancel. -/
theorem exists_sub_ne_zero : ∃ (b : ℂ) (k : ℤ), 0 < b.re ∧ 0 < (b ^ 2).im ∧
    exp (2 * π * I * b ^ 2) = 1 / 2 ∧ |(frequency b k 0).re| < AndersenKashaev.width b / 2 ∧
      b⁻¹ * gZero (1 / 2) k * gOne (exp (-(2 * π * I) / b ^ 2)) 0 -
        b * gOne (1 / 2) k * gZero (exp (-(2 * π * I) / b ^ 2)) 0 ≠ 0 := by
  obtain ⟨b, hb, hb', hq, hlt⟩ := exists_exp_eq_half
  by_contra! h
  set p := exp (-(2 * π * I) / b ^ 2) with hp
  have hre : AndersenKashaev.width b / 2 = (b.re + b⁻¹.re) / 2 := by
    simp [AndersenKashaev.width, -inv_re]
  have h0 (k : ℤ) (hk : |k * b.re| < (b.re + b⁻¹.re) / 2) :
      b⁻¹ * gZero (1 / 2) k * gOne p 0 - b * gOne (1 / 2) k * gZero p 0 = 0 :=
    h b k hb hb' hq (by rw [hre]; simpa [frequency, -inv_re] using hk)
  have h1 := h0 0 (by simp [-inv_re]; linarith)
  have h2 := h0 1 (by rw [Int.cast_one, one_mul, abs_of_pos hb]; linarith)
  have hc := casoratian (q := 1 / 2) (by norm_num) (by norm_num) 0
  have hc' := casoratian (q := p) (exp_ne_zero _) (by
    rw [hp, show -(2 * π * I) / b ^ 2 = 2 * π * I * -(b ^ 2)⁻¹ by ring]
    exact norm_wave_lt_one (im_neg_inv_pos hb')) 0
  rw [zero_add] at hc
  have hb₀ : b ≠ 0 := fun h => by simp [h] at hb
  have h3 : gOne p 0 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero two_ne_zero (inv_ne_zero hb₀))
    linear_combination gOne (1 / 2) 1 * h1 - gOne (1 / 2) 0 * h2 - b⁻¹ * gOne p 0 * hc
  have h4 : gZero p 0 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero two_ne_zero hb₀)
    linear_combination gZero (1 / 2) 1 * h1 - gZero (1 / 2) 0 * h2 - b * gZero p 0 * hc
  simp [h3, h4] at hc'

/-- A series that is divisible by `1 - 2 q` is zero at `q = 1 / 2`. -/
theorem eq_zero_of_hasSum_mul {f : LaurentSeries ℂ} {v w z : ℂ} {x : ℚ} (hz : exp z = 1 / 2)
    (hv : HasSum (fun n : ℤ => f.coeff n * (1 / 2) ^ n) v)
    (hw : HasSum (fun n : ℤ => ((1 - 2 * HahnSeries.single 1 1 : LaurentSeries ℂ) * f).coeff n *
      exp (z * (n + x))) w) : w = 0 := by
  have h1 := hasSum_zpow_mul (by norm_num) hv 1
  have h2 := (hasSum_sub_laurent (hasSum_sub_laurent hv h1) h1).mul_right (exp (z * x))
  refine hw.unique ?_
  rw [show ∀ z : ℂ, z - (1 / 2) ^ (1 : ℤ) * z - (1 / 2) ^ (1 : ℤ) * z = 0 by intro z; ring,
    zero_mul] at h2
  refine h2.congr_fun fun n => ?_
  refine Eq.trans ?_ (mul_assoc _ _ _).symm
  rw [← hz, ← exp_int_mul, ← exp_add]
  congr 2
  · rw [zpow_one]
    ring_nf
  · ring

/-- **The factorisation restricts the fundamental solutions**: those of the figure-eight knot lose
this property when they are multiplied by `1 - 2 q`. -/
theorem exists_not_isFundamentalPair_smul {D : NeumannZagierDatum Bool} (hD : HasMatrices D) :
    ∃ W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ, IsFundamentalPair D W W' ∧
      ¬ IsFundamentalPair D ((1 - 2 * HahnSeries.single 1 1 : LaurentSeries ℂ) • W) W' := by
  obtain ⟨W, W', hW, hv⟩ := exists_isFundamentalPair hD
  refine ⟨W, W', hW, fun ⟨_, _, _, a, n, n', x, y, _, h⟩ => ?_⟩
  obtain ⟨b, k, hb, hb', hq, hk, h0⟩ := exists_sub_ne_zero
  obtain ⟨w, w', hw, -, e⟩ := h b _ _ _ hb' ((hasStateIntegral_datum_iff hD).2
    (hasStateIntegral_pair_iff.2 ⟨hk, hasStateIntegral_one_two hb hb' k 0⟩))
  have hw0 (i : Fin 2) : w i = 0 :=
    eq_zero_of_hasSum_mul hq (hv (1 / 2) (by norm_num) (by norm_num) k i).1 (hw i)
  rw [hq] at e
  simp only [hw0, mul_zero, zero_mul, Finset.sum_const_zero] at e
  exact h0 (by simpa [exp_ne_zero] using e)

end FurtherTheorems.StateIntegral.FigureEight

end
