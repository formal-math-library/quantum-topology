/-
The deformed q-series of the figure-eight knot and its first two coefficients.
-/
import Canon.Lemmas.KnotResurgence.FigureEightDescendantOne
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The deformation of the q-series of the figure-eight knot

The series `∑ₙ (-1)ⁿ q^(n(n+1)/2 + m n) e^(2(m+n)ε) ((q^(n+1) e^(2ε); q)_∞ / (q; q)_∞)²` has the
value `G⁰ m` and the derivative `G¹ m - G⁰ m` at `ε = 0`.

## Main results

* `FigureEightDescendant.differentiableOn_deformedSeries`: the deformation is holomorphic near `0`.
* `FigureEightDescendant.deriv_deformedSeries`: its derivative at `0`.
-/

noncomputable section

open Complex Filter Metric

open scoped Topology

namespace FigureEightDescendant

/-- The product `(q^(n+1) e^(2ε); q)_∞`. -/
def deformedTail (q : ℂ) (n : ℕ) (ε : ℂ) : ℂ := ∏' j : ℕ, (1 - q ^ (n + 1 + j) * exp (2 * ε))

/-- The deformed summand. -/
def deformedTerm (q : ℂ) (m : ℤ) (n : ℕ) (ε : ℂ) : ℂ :=
  (-1) ^ n * q ^ (((n * (n + 1) / 2 : ℕ) : ℤ) + m * n) * exp (ε * (2 * m + 2 * n)) *
    (deformedTail q n ε / deformedTail q 0 0) ^ 2

/-- The deformed series. -/
def deformedSeries (q : ℂ) (m : ℤ) (ε : ℂ) : ℂ := ∑' n, deformedTerm q m n ε

variable {q : ℂ}

/-- A bound on the factors of the products on the unit disc in `ε`. -/
theorem norm_factor_le {ε : ℂ} (hε : ε ∈ ball (0 : ℂ) 1) (i : ℕ) :
    ‖q ^ i * exp (2 * ε)‖ ≤ ‖q‖ ^ i * Real.exp 2 := by
  rw [norm_mul, norm_pow, norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  simpa using (re_le_norm ε).trans (mem_ball_zero_iff.mp hε).le

/-- The products converge locally uniformly. -/
theorem multipliable_deformedTail (hq : ‖q‖ < 1) (n : ℕ) :
    MultipliableLocallyUniformlyOn (fun (j : ℕ) (ε : ℂ) => 1 - q ^ (n + 1 + j) * exp (2 * ε))
      (ball 0 1) := by
  simp only [sub_eq_add_neg]
  refine Summable.multipliableLocallyUniformlyOn_nat_one_add isOpen_ball
    ((((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖q‖ ^ (n + 1))).congr
      fun j => (pow_add ‖q‖ (n + 1) j).symm).mul_right (Real.exp 2))
    (Eventually.of_forall fun j ε hε => ?_) fun _ => by fun_prop
  simpa using norm_factor_le hε (n + 1 + j)

/-- The products are holomorphic. -/
theorem differentiableOn_deformedTail (hq : ‖q‖ < 1) (n : ℕ) :
    DifferentiableOn ℂ (deformedTail q n) (ball 0 1) :=
  (multipliable_deformedTail hq n).hasProdLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun _ => DifferentiableOn.fun_finsetProd fun _ _ => by fun_prop)
    isOpen_ball

/-- The products are bounded on the disc, uniformly in `n`. -/
theorem norm_deformedTail_le (hq : ‖q‖ < 1) (n : ℕ) {ε : ℂ} (hε : ε ∈ ball (0 : ℂ) 1) :
    ‖deformedTail q n ε‖ ≤ Real.exp (Real.exp 2 / (1 - ‖q‖)) := by
  refine le_of_tendsto' ((multipliable_deformedTail hq n).hasProdLocallyUniformlyOn.hasProd
    hε).tendsto_prod_nat.norm fun N => ?_
  rw [norm_prod]
  refine (Finset.prod_le_prod (g := fun j => 1 + ‖q ^ (n + 1 + j) * exp (2 * ε)‖)
    (fun _ _ => norm_nonneg _) fun j _ => (norm_sub_le _ _).trans_eq (by simp)).trans ?_
  refine (Real.prod_one_add_le_exp_sum _ fun _ => norm_nonneg _).trans (Real.exp_le_exp.mpr ?_)
  refine (Finset.sum_le_sum fun j _ => (norm_factor_le hε _).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg q) hq.le
      (show j ≤ n + 1 + j by omega)) (Real.exp_nonneg 2))).trans ?_
  rw [← Finset.sum_mul, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg 2)
  have h := summable_geometric_of_lt_one (norm_nonneg q) hq
  exact (h.sum_le_tsum _ fun _ _ => by positivity).trans_eq
    (tsum_geometric_of_lt_one (norm_nonneg q) hq)

/-- The product at `ε = 0` does not vanish. -/
theorem deformedTail_zero_ne_zero (hq : ‖q‖ < 1) (n : ℕ) : deformedTail q n 0 ≠ 0 := by
  simp only [deformedTail, mul_zero, exp_zero, mul_one, sub_eq_add_neg]
  refine tprod_one_add_ne_zero_of_summable (fun j => ?_) ?_
  · simpa [← sub_eq_add_neg, add_right_comm] using one_sub_pow_ne_zero hq (n + j)
  · simpa [pow_add] using (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
      (‖q‖ ^ n * ‖q‖)

/-- At `ε = 0` the products split off `(q; q)ₙ`. -/
theorem deformedTail_zero_eq (hq : ‖q‖ < 1) (n : ℕ) :
    deformedTail q 0 0 = (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) * deformedTail q n 0 := by
  have h := ((multipliable_deformedTail hq n).hasProdLocallyUniformlyOn.hasProd
    (mem_ball_self (one_pos : (0 : ℝ) < 1))).multipliable
  simp only [mul_zero, exp_zero, mul_one] at h
  have := Multipliable.prod_mul_tprod_nat_mul' (f := fun j : ℕ => 1 - q ^ (j + 1)) (k := n)
    (h.congr fun j => by ring_nf)
  simp only [deformedTail, mul_zero, exp_zero, mul_one, zero_add]
  rw [show (fun j => 1 - q ^ (n + 1 + j)) = fun j => 1 - q ^ (j + n + 1) by funext j; ring_nf,
    show (fun j => 1 - q ^ (1 + j)) = fun j => 1 - q ^ (j + 1) by funext j; ring_nf, this]

/-- The deformation starts at the summand of `G⁰`. -/
theorem deformedTerm_zero (hq : ‖q‖ < 1) (m : ℤ) (n : ℕ) :
    deformedTerm q m n 0 = term q m n := by
  have h := deformedTail_zero_ne_zero hq n
  simp only [deformedTerm, term, zero_mul, exp_zero, mul_one, deformedTail_zero_eq hq n]
  field_simp

/-- The Lambert series of the logarithmic derivative converges. -/
theorem summable_lambert (hq : ‖q‖ < 1) (n : ℕ) :
    Summable fun i : ℕ => q ^ (n + 1 + i) / (1 - q ^ (n + 1 + i)) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg q) hq).div_const
    (1 - ‖q‖)) fun i => ?_
  rw [norm_div, norm_pow]
  refine div_le_div₀ (by positivity)
    (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)) (sub_pos.mpr hq) ?_
  have h := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1 + i))
  have h' : ‖q ^ (n + 1 + i)‖ ≤ ‖q‖ := by
    rw [norm_pow]
    exact pow_le_of_le_one (norm_nonneg q) hq.le (by omega)
  rw [norm_one] at h
  linarith

/-- The logarithmic derivative of a product at `0`. -/
theorem deriv_deformedTail (hq : ‖q‖ < 1) (n : ℕ) :
    HasDerivAt (deformedTail q n)
      (deformedTail q n 0 * (-2 * ∑' j : ℕ, q ^ (n + 1 + j) / (1 - q ^ (n + 1 + j)))) 0 := by
  have hne := deformedTail_zero_ne_zero hq n
  have hl : ∀ i : ℕ, logDeriv (fun ε : ℂ => 1 - q ^ (n + 1 + i) * exp (2 * ε)) 0 =
      -2 * (q ^ (n + 1 + i) / (1 - q ^ (n + 1 + i))) := fun i => by
    have h := (((hasDerivAt_id (0 : ℂ)).const_mul 2).cexp.const_mul (q ^ (n + 1 + i))).const_sub 1
    simp only [id] at h
    rw [logDeriv_apply, h.deriv]
    simp
    ring
  have hsum := summable_lambert hq n
  have hlog : logDeriv (deformedTail q n) 0 =
      -2 * ∑' j : ℕ, q ^ (n + 1 + j) / (1 - q ^ (n + 1 + j)) := by
    change logDeriv (fun ε => ∏' j, _) 0 = _
    rw [logDeriv_tprod_eq_tsum isOpen_ball (mem_ball_self one_pos) (fun i => ?_)
      (fun i => by fun_prop) (by simpa only [hl] using hsum.mul_left (-2))
      (multipliable_deformedTail hq n) hne, tsum_congr hl, tsum_mul_left]
    simpa [add_right_comm] using one_sub_pow_ne_zero hq (n + i)
  refine ((differentiableOn_deformedTail hq n).differentiableAt
    (ball_mem_nhds 0 one_pos)).hasDerivAt.congr_deriv ?_
  rw [← hlog, logDeriv_apply]
  field_simp

/-- The derivative of a deformed summand at `0`. -/
theorem deriv_deformedTerm (hq : ‖q‖ < 1) (m : ℤ) (n : ℕ) :
    deriv (deformedTerm q m n) 0 = term q m n * (2 * m + bracket q n - 1) := by
  have h1 := ((hasDerivAt_id (0 : ℂ)).mul_const ((2 : ℂ) * m + 2 * n)).cexp.const_mul
    ((-1) ^ n * q ^ (((n * (n + 1) / 2 : ℕ) : ℤ) + m * n))
  have h2 := ((deriv_deformedTail hq n).div_const (deformedTail q 0 0)).pow 2
  refine (h1.mul h2).deriv.trans ?_
  have hsum : Summable fun i : ℕ => q ^ (i + 1) / (1 - q ^ (i + 1)) :=
    (summable_lambert hq 0).congr fun i => by rw [zero_add, add_comm]
  have hsplit := hsum.sum_add_tsum_nat_add n
  have hS : ∑ j ∈ Finset.range n, (1 + q ^ (j + 1)) / (1 - q ^ (j + 1)) =
      n + 2 * ∑ j ∈ Finset.range n, q ^ (j + 1) / (1 - q ^ (j + 1)) := by
    rw [Finset.mul_sum, show (n : ℂ) = ∑ _j ∈ Finset.range n, 1 by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := one_sub_pow_ne_zero hq j
    field_simp
    ring
  have hne := deformedTail_zero_ne_zero hq n
  have ht := deformedTerm_zero hq m n
  simp only [deformedTerm, zero_mul, exp_zero, mul_one] at ht
  have hj : ∑' j : ℕ, q ^ (n + 1 + j) / (1 - q ^ (n + 1 + j)) =
      ∑' j : ℕ, q ^ (j + n + 1) / (1 - q ^ (j + n + 1)) := tsum_congr fun j => by ring_nf
  simp only [id_eq, zero_mul, exp_zero, one_mul, Pi.pow_apply, bracket, eisensteinOne, hS, hj,
    ← hsplit]
  rw [← ht]
  push_cast
  field_simp
  ring

/-- The deformed summands are dominated on the unit disc in `ε`. -/
theorem exists_bound_deformedTerm (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ ε ∈ ball (0 : ℂ) 1, ‖deformedTerm q m n ε‖ ≤ u n := by
  set C := Real.exp (2 * |(m : ℝ)|) *
    (Real.exp (Real.exp 2 / (1 - ‖q‖)) / ‖deformedTail q 0 0‖) ^ 2
  set g : ℕ → ℝ := fun n =>
    ‖q‖ ^ (((n * (n + 1) / 2 : ℕ) : ℤ) + m * n) * Real.exp 2 ^ n
  have hr : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hg : ∀ n, g (n + 1) = ‖q‖ ^ n * ‖q‖ ^ (1 + m) * Real.exp 2 * g n := fun n => by
    have h : ((((n + 1) * (n + 1 + 1) / 2 : ℕ) : ℤ) + m * ((n + 1 : ℕ) : ℤ)) =
        (n : ℤ) + ((1 + m) + (((n * (n + 1) / 2 : ℕ) : ℤ) + m * n)) := by
      rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring,
        Nat.add_mul_div_left _ _ two_pos]
      push_cast
      ring
    simp only [g]
    rw [h]
    simp only [zpow_add₀ hr, zpow_natCast, pow_succ]
    ring
  have hsum : Summable g := by
    have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq').mul_const
      (‖q‖ ^ (1 + m))).mul_const (Real.exp 2)
    simp only [zero_mul] at ht
    refine summable_of_ratio_norm_eventually_le one_half_lt_one ?_
    filter_upwards [ht.eventually (ge_mem_nhds (one_half_pos (α := ℝ)))] with n hn
    rw [hg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  refine ⟨fun n => C * g n, hsum.mul_left C, fun n ε hε => ?_⟩
  have he : ‖exp (ε * (2 * (m : ℂ) + 2 * n))‖ ≤ Real.exp (2 * |(m : ℝ)|) * Real.exp 2 ^ n := by
    rw [norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ((re_le_norm _).trans ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hε).le).trans
      ((norm_add_le _ _).trans_eq ?_)
    simp
    ring
  have hP : ‖deformedTail q n ε / deformedTail q 0 0‖ ^ 2 ≤
      (Real.exp (Real.exp 2 / (1 - ‖q‖)) / ‖deformedTail q 0 0‖) ^ 2 := by
    rw [norm_div]
    gcongr
    exact norm_deformedTail_le hq' n hε
  simp only [deformedTerm, g, C, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_zpow]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hP (by positivity)
    (by positivity)).trans_eq ?_
  ring

/-- The deformation is holomorphic near `0`. -/
theorem differentiableOn_deformedSeries (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    DifferentiableOn ℂ (deformedSeries q m) (ball 0 1) := by
  obtain ⟨u, hu, hle⟩ := exists_bound_deformedTerm hq hq' m
  refine differentiableOn_tsum_of_summable_norm hu (fun n => ?_) isOpen_ball hle
  have := (differentiableOn_deformedTail hq' n).div_const (deformedTail q 0 0)
  unfold deformedTerm
  fun_prop

/-- The deformation starts at `G⁰`. -/
theorem deformedSeries_zero (hq : ‖q‖ < 1) (m : ℤ) : deformedSeries q m 0 = gZero q m :=
  tsum_congr (deformedTerm_zero hq m)

/-- The derivative of the deformation at `0` is `G¹ - G⁰`. -/
theorem deriv_deformedSeries (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    deriv (deformedSeries q m) 0 = gOne q m - gZero q m := by
  obtain ⟨u, hu, hle⟩ := exists_bound_deformedTerm hq hq' m
  have h := (hasSum_deriv_of_summable_norm hu (fun n => ?_) isOpen_ball hle
    (mem_ball_self (one_pos : (0 : ℝ) < 1))).tsum_eq
  · refine h.symm.trans ?_
    rw [gOne, gZero, ← (summable_gOne hq hq' m).tsum_sub (summable_term hq hq' m).of_norm]
    exact tsum_congr fun n => by rw [deriv_deformedTerm hq' m n]; ring
  · have := (differentiableOn_deformedTail hq' n).div_const (deformedTail q 0 0)
    unfold deformedTerm
    fun_prop

end FigureEightDescendant

end
