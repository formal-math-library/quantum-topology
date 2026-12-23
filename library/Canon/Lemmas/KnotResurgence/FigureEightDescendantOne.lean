/-
The second descendant q-series of the figure-eight knot and the Casoratian of the pair.
-/
import Canon.Lemmas.KnotResurgence.FigureEightDescendantZero
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The series `G¹` of the figure-eight knot

`G¹ m = ∑ₙ (-1)ⁿ q^(n(n+1)/2 + m n) / (q; q)ₙ² (2 m + E₁ + 2 ∑_{j=1}^n (1 + q^j) / (1 - q^j))`,
with `E₁ = 1 - 4 ∑_{n ≥ 1} qⁿ / (1 - qⁿ)`, satisfies the recurrence of `G⁰`, and the Casoratian of
the pair `G⁰, G¹` is `2` at every point of the punctured unit disc and every integer `m`.

## Main results

* `FigureEightDescendant.recurrence_gOne`: the linear recurrence.
* `FigureEightDescendant.casoratian`: the Casoratian is `2`.
-/

noncomputable section

open Filter

open scoped Topology

namespace FigureEightDescendant

/-- The Eisenstein series `E₁ = 1 - 4 ∑_{n ≥ 1} qⁿ / (1 - qⁿ)`. -/
def eisensteinOne (q : ℂ) : ℂ := 1 - 4 * ∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (n + 1))

/-- The part `E₁ + 2 ∑_{j=1}^n (1 + q^j) / (1 - q^j)` of the bracket that is free of `m`. -/
def bracket (q : ℂ) (n : ℕ) : ℂ :=
  eisensteinOne q + 2 * ∑ j ∈ Finset.range n, (1 + q ^ (j + 1)) / (1 - q ^ (j + 1))

/-- The series `G¹ m`. -/
def gOne (q : ℂ) (m : ℤ) : ℂ := ∑' n, term q m n * (2 * m + bracket q n)

variable {q : ℂ}

/-- The bracket grows at most linearly. -/
theorem norm_bracket_le (hq : ‖q‖ < 1) (n : ℕ) :
    ‖bracket q n‖ ≤ ‖eisensteinOne q‖ + 4 / (1 - ‖q‖) * n := by
  have hpos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have h : ∀ j : ℕ, ‖(1 + q ^ (j + 1)) / (1 - q ^ (j + 1))‖ ≤ 2 / (1 - ‖q‖) := fun j => by
    have hp : ‖q ^ (j + 1)‖ ≤ ‖q‖ := by
      rw [norm_pow]
      exact pow_le_of_le_one (norm_nonneg q) hq.le j.succ_ne_zero
    have h1 := norm_add_le (1 : ℂ) (q ^ (j + 1))
    have h2 := norm_sub_norm_le (1 : ℂ) (q ^ (j + 1))
    rw [norm_one] at h1 h2
    rw [norm_div]
    exact div_le_div₀ (by norm_num) (h1.trans (by linarith)) hpos (by linarith)
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, Complex.norm_two]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => h j)) zero_le_two) ?_
  simp
  ring

/-- The series converges absolutely with the bracket inserted. -/
theorem summable_term_mul_bracket (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    Summable fun n => ‖term q m n‖ * ‖bracket q n‖ := by
  have hn : Summable fun n : ℕ => (n : ℝ) * ‖term q m n‖ := by
    refine Summable.of_norm_bounded_eventually_nat (summable_term hq hq' (m - 1)) ?_
    filter_upwards [(tendsto_self_mul_const_pow_of_lt_one (norm_nonneg q) hq').eventually
      (ge_mem_nhds one_pos)] with n hn
    have hs : term q m n = q ^ n * term q (m - 1) n := by
      rw [show m = m - 1 + 1 by ring, term_shift hq _ 1 n]
      simp
    rw [norm_mul, norm_norm, hs, norm_mul, norm_pow, ← mul_assoc, Real.norm_natCast]
    exact mul_le_of_le_one_left (norm_nonneg _) hn
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (((summable_term hq hq' m).mul_right ‖eisensteinOne q‖).add (hn.mul_left (4 / (1 - ‖q‖))))
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (norm_bracket_le hq' n) (norm_nonneg _)) (by ring)

/-- The series `G¹` converges absolutely in the punctured unit disc. -/
theorem summable_gOne (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    Summable fun n => term q m n * (2 * m + bracket q n) := by
  simpa only [mul_add] using ((summable_term hq hq' m).of_norm.mul_right (2 * (m : ℂ))).add
    (Summable.of_norm (by simpa using summable_term_mul_bracket hq hq' m))

/-- `G¹` is `2 m G⁰` and the series of the brackets. -/
theorem gOne_eq (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    gOne q m = 2 * m * gZero q m + ∑' n, term q m n * bracket q n := by
  have h : Summable fun n => term q m n * bracket q n :=
    .of_norm (by simpa using summable_term_mul_bracket hq hq' m)
  simp only [gOne, gZero, mul_add]
  rw [((summable_term hq hq' m).of_norm.mul_right _).tsum_add h, tsum_mul_right, mul_comm]

/-- The recurrence of the series: `G¹ (m+1) - (2 - q^m) G¹ m + G¹ (m-1) = 0`. -/
theorem recurrence_gOne (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    gOne q (m + 1) - (2 - q ^ m) * gOne q m + gOne q (m - 1) = 0 := by
  set c : ℤ → ℕ → ℂ := fun k n => term q k n * (2 * k + bracket q n) with hc
  have s : ∀ k, Summable (c k) := summable_gOne hq hq'
  set u : ℕ → ℂ := fun n => c (m + 1) n + c (m - 1) n - 2 * c m n with hu
  have su : Summable u := ((s _).add (s _)).sub ((s m).mul_left 2)
  have key : ∀ n, u (n + 1) = -(q ^ m) * c m n := by
    intro n
    have hd := one_sub_pow_ne_zero hq' n
    have hp : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq
    simp only [hu, hc, sub_eq_add_neg m 1, term_shift hq m _ (n + 1), one_mul,
      zpow_natCast, neg_mul, zpow_neg, term_succ hq m n, bracket, Finset.sum_range_succ]
    rw [show (n : ℤ) + 1 + m = ((n + 1 : ℕ) : ℤ) + m by push_cast; ring, zpow_add₀ hq,
      zpow_natCast]
    push_cast
    field_simp
    ring
  have h0 : u 0 = 0 := by simp [hu, hc, term]; ring
  have e : ∑' n, u n = -(q ^ m) * gOne q m := by
    rw [su.tsum_eq_zero_add, h0, zero_add, gOne, ← tsum_mul_left]
    exact tsum_congr key
  have e' : ∑' n, u n = gOne q (m + 1) + gOne q (m - 1) - 2 * gOne q m := by
    rw [((s _).add (s _)).tsum_sub ((s m).mul_left 2), (s _).tsum_add (s _), tsum_mul_left]
    rfl
  linear_combination e - e'

/-- As `m → ∞` only the term `n = 0` survives. -/
theorem tendsto_tsum_term_mul (hq : q ≠ 0) (hq' : ‖q‖ < 1) (b : ℕ → ℂ)
    (hb : Summable fun n => ‖term q 0 n‖ * ‖b n‖) :
    Tendsto (fun m : ℕ => ∑' n, term q m n * b n) atTop (𝓝 (b 0)) := by
  have hterm : ∀ m n : ℕ, term q m n = (q ^ n) ^ m * term q 0 n := fun m n => by
    rw [← pow_mul, ← zpow_natCast, mul_comm n m, Nat.cast_mul, ← term_shift hq 0 m n, zero_add]
  have h : Tendsto (fun m : ℕ => ∑' n, term q m n * b n) atTop
      (𝓝 (∑' n : ℕ, if n = 0 then b 0 else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hb (fun n => ?_) (.of_forall fun m n => ?_)
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [term]
      · simp only [hterm, if_neg hn, mul_assoc]
        simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
          (x := q ^ n) (by simpa using pow_lt_one₀ (norm_nonneg q) hq' hn)).mul_const _
    · rw [hterm, norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc]
      exact mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg q) hq'.le))
  rwa [tsum_ite_eq] at h

/-- `G⁰ m G¹ (m+1) - G¹ m G⁰ (m+1) = 2`. -/
theorem casoratian (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    gZero q m * gOne q (m + 1) - gOne q m * gZero q (m + 1) = 2 := by
  set W : ℤ → ℂ := fun k => gZero q k * gOne q (k + 1) - gOne q k * gZero q (k + 1)
  have step : ∀ k, W (k + 1) = W k := fun k => by
    have h0 := recurrence hq hq' (k + 1)
    have h1 := recurrence_gOne hq hq' (k + 1)
    rw [add_sub_cancel_right] at h0 h1
    simp only [W]
    linear_combination gZero q (k + 1) * h1 - gOne q (k + 1) * h0
  have const : ∀ k, W k = W 0 := fun k => by
    induction k using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [step, ih]
    | pred i ih => rw [← ih, ← step (-(i : ℤ) - 1), sub_add_cancel]
  have h0 : Tendsto (fun k : ℕ => gZero q k) atTop (𝓝 1) := by
    simpa [gZero] using tendsto_tsum_term_mul hq hq' (fun _ => 1)
      (by simpa using summable_term hq hq' 0)
  have h1 := tendsto_tsum_term_mul hq hq' (bracket q) (summable_term_mul_bracket hq hq' 0)
  have h0' := (tendsto_add_atTop_iff_nat 1).2 h0
  have h1' := (tendsto_add_atTop_iff_nat 1).2 h1
  have h : Tendsto (fun k : ℕ => W k) atTop (𝓝 2) := by
    have := (((h0.mul h0').const_mul 2).add (h0.mul h1')).sub (h1.mul h0')
    simp only [one_mul, mul_one, add_sub_cancel_right] at this
    refine this.congr fun k => ?_
    simp only [W, gOne_eq hq hq']
    push_cast
    ring
  simp only [const] at h
  exact (const m).trans (tendsto_nhds_unique tendsto_const_nhds h)

end FigureEightDescendant

end
