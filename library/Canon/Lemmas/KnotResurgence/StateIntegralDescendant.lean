/-
The deformed series of the one-dimensional state integrals and their derivatives.
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Descendants of the series of the state integrals

For natural numbers `A ≥ 1` and `B` the series
`S m ε = ∑ₙ (-1)^(A n) q^(A n(n+1)/2 + m n) e^((m + A n) ε) ((q^(n+1) e^ε; q)_∞ / (q; q)_∞)^B`
is holomorphic in `ε` near `0` and satisfies
`∑ₗ binom B l (-1)^l S (m + l) - (-1)^A q^(m + A) S (m + A) = (1 - e^ε)^B S₀`, with `S₀` its first
summand.  So its derivatives of order less than `B` at `ε = 0` solve one q-difference equation, and
their Casoratian tends, after a triangular change of columns, to a Vandermonde determinant.

## Main results

* `StateIntegralDescendant.recurrence_derivative`: the equation of the derivatives.
* `StateIntegralDescendant.eventually_casoratian_ne_zero`: their independence.
-/

noncomputable section

open Complex Filter Metric

open scoped Topology

namespace StateIntegralDescendant

/-- The quotient `(q^(n+1) e^ε; q)_∞ / (q; q)_∞`. -/
def tail (q : ℂ) (n : ℕ) (ε : ℂ) : ℂ :=
  (∏' j : ℕ, (1 - q ^ (n + 1 + j) * exp ε)) / ∏' j : ℕ, (1 - q ^ (j + 1))

/-- The deformed summand. -/
def term (A B : ℕ) (q : ℂ) (m : ℤ) (n : ℕ) (ε : ℂ) : ℂ :=
  (-1) ^ (A * n) * q ^ (((A * (n * (n + 1) / 2) : ℕ) : ℤ) + m * n) * exp (ε * (m + A * n)) *
    tail q n ε ^ B

/-- The deformed series. -/
def series (A B : ℕ) (q : ℂ) (m : ℤ) (ε : ℂ) : ℂ := ∑' n, term A B q m n ε

/-- The derivative of order `j` of the deformed series at `ε = 0`. -/
def derivative (A B : ℕ) (q : ℂ) (j : ℕ) (m : ℤ) : ℂ := iteratedDeriv j (series A B q m) 0

variable {q : ℂ} {A B : ℕ}

/-- The products converge at every parameter. -/
theorem multipliable_shifted (hq : ‖q‖ < 1) (n : ℕ) (ε : ℂ) :
    Multipliable fun j : ℕ => 1 - q ^ (n + 1 + j) * exp ε := by
  simp only [sub_eq_add_neg]
  refine multipliable_one_add_of_summable ?_
  simpa [pow_add] using
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖q‖ ^ n * ‖q‖)).mul_right ‖exp ε‖

/-- Taking off the first factor of a product. -/
theorem tail_eq_mul (hq : ‖q‖ < 1) (n : ℕ) (ε : ℂ) :
    tail q n ε = (1 - q ^ (n + 1) * exp ε) * tail q (n + 1) ε := by
  have h := tprod_eq_zero_mul' (f := fun j : ℕ => 1 - q ^ (n + 1 + j) * exp ε)
    ((multipliable_shifted hq (n + 1) ε).congr fun j => by ring_nf)
  rw [tail, tail, ← mul_div_assoc]
  refine congrArg (· / _) (h.trans ?_)
  simp only [add_zero]
  exact congrArg _ (tprod_congr fun j => by ring_nf)

/-- At `ε = 0` the first quotient is `1`. -/
theorem tail_zero (hq : ‖q‖ < 1) : tail q 0 0 = 1 := by
  have hne : ∏' j : ℕ, (1 - q ^ (j + 1)) ≠ 0 := by
    simp only [sub_eq_add_neg]
    refine tprod_one_add_ne_zero_of_summable (fun j => ?_) ?_
    · rw [← sub_eq_add_neg, sub_ne_zero]
      intro h
      have := congrArg (‖·‖) h
      simp only [norm_one, norm_pow] at this
      exact (pow_lt_one₀ (norm_nonneg q) hq j.succ_ne_zero).ne' this
    · simpa [pow_succ] using (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right ‖q‖
  rw [tail, div_eq_one_iff_eq hne]
  exact tprod_congr fun j => by rw [exp_zero, mul_one, zero_add, add_comm]

/-- Raising the argument multiplies the summand by powers of `q^n e^ε`. -/
theorem term_add (hq : q ≠ 0) (m : ℤ) (l n : ℕ) (ε : ℂ) :
    term A B q (m + l) n ε = (q ^ n * exp ε) ^ l * term A B q m n ε := by
  simp only [term]
  rw [show (((A * (n * (n + 1) / 2) : ℕ) : ℤ) + (m + l) * n) =
      ((n * l : ℕ) : ℤ) + (((A * (n * (n + 1) / 2) : ℕ) : ℤ) + m * n) by push_cast; ring,
    zpow_add₀ hq, zpow_natCast, mul_pow, ← pow_mul, ← exp_nat_mul,
    show ε * (((m + l : ℤ) : ℂ) + A * n) = (l : ℂ) * ε + ε * ((m : ℂ) + A * n) by push_cast; ring,
    exp_add]
  ring

/-- The relation of two consecutive summands. -/
theorem term_succ (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) (n : ℕ) (ε : ℂ) :
    (1 - q ^ (n + 1) * exp ε) ^ B * term A B q m (n + 1) ε =
      (-1) ^ A * q ^ (m + A) * term A B q (m + A) n ε := by
  have hT : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
    rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring,
      Nat.add_mul_div_left _ _ two_pos]
  have hs : ((-1 : ℂ)) ^ (A * (n + 1)) = (-1) ^ A * (-1) ^ (A * n) := by
    rw [← pow_add]; ring_nf
  simp only [term, hT, hs]
  rw [show (((A * (n * (n + 1) / 2 + (n + 1)) : ℕ) : ℤ) + m * ((n + 1 : ℕ) : ℤ)) =
      (m + A) + (((A * (n * (n + 1) / 2) : ℕ) : ℤ) + (m + A) * n) by push_cast; ring,
    zpow_add₀ hq,
    show ε * ((m : ℂ) + A * ((n + 1 : ℕ) : ℂ)) = ε * (((m + A : ℤ) : ℂ) + A * n) by push_cast; ring,
    tail_eq_mul hq' n ε, mul_pow]
  ring

/-- The products are holomorphic. -/
theorem differentiableOn_tail (hq : ‖q‖ < 1) (n : ℕ) :
    DifferentiableOn ℂ (tail q n) (ball 0 1) := by
  have h : MultipliableLocallyUniformlyOn (fun (j : ℕ) (ε : ℂ) => 1 - q ^ (n + 1 + j) * exp ε)
      (ball 0 1) := by
    simp only [sub_eq_add_neg]
    refine Summable.multipliableLocallyUniformlyOn_nat_one_add isOpen_ball
      (((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖q‖ ^ n * ‖q‖)).mul_right
        (Real.exp 1)) (Eventually.of_forall fun j ε hε => ?_) fun _ => by fun_prop
    rw [norm_neg, norm_mul, norm_pow, pow_add, pow_succ, norm_exp]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ((re_le_norm ε).trans (mem_ball_zero_iff.mp hε).le)) (by positivity)
  exact (h.hasProdLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun _ => DifferentiableOn.fun_finsetProd fun _ _ => by fun_prop)
    isOpen_ball).div_const _

/-- The products are bounded on the disc, uniformly in `n`. -/
theorem norm_tail_le (hq : ‖q‖ < 1) (n : ℕ) {ε : ℂ} (hε : ε ∈ ball (0 : ℂ) 1) :
    ‖tail q n ε‖ ≤ Real.exp (Real.exp 1 / (1 - ‖q‖)) / ‖∏' j : ℕ, (1 - q ^ (j + 1))‖ := by
  rw [tail, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine le_of_tendsto' (multipliable_shifted hq n ε).hasProd.tendsto_prod_nat.norm fun N => ?_
  rw [norm_prod]
  refine (Finset.prod_le_prod (g := fun j => 1 + ‖q ^ (n + 1 + j) * exp ε‖)
    (fun _ _ => norm_nonneg _) fun j _ => (norm_sub_le _ _).trans_eq (by simp)).trans ?_
  refine (Real.prod_one_add_le_exp_sum _ fun _ => norm_nonneg _).trans (Real.exp_le_exp.mpr ?_)
  refine (Finset.sum_le_sum (g := fun j => ‖q‖ ^ j * Real.exp 1) fun j _ => ?_).trans ?_
  · rw [norm_mul, norm_pow, norm_exp]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega))
      (Real.exp_le_exp.mpr ((re_le_norm ε).trans (mem_ball_zero_iff.mp hε).le))
      (Real.exp_nonneg _) (by positivity)
  · rw [← Finset.sum_mul, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg 1)
    exact ((summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum _
      fun _ _ => by positivity).trans_eq (tsum_geometric_of_lt_one (norm_nonneg q) hq)

/-- The summands are dominated on the unit disc in `ε`. -/
theorem exists_bound_term (hA : 0 < A) (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ ε ∈ ball (0 : ℂ) 1, ‖term A B q m n ε‖ ≤ u n := by
  set C := Real.exp |(m : ℝ)| *
    (Real.exp (Real.exp 1 / (1 - ‖q‖)) / ‖∏' j : ℕ, (1 - q ^ (j + 1))‖) ^ B
  set g : ℕ → ℝ := fun n =>
    ‖q‖ ^ (((A * (n * (n + 1) / 2) : ℕ) : ℤ) + m * n) * Real.exp A ^ n
  have hr : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hg : ∀ n, g (n + 1) = (‖q‖ ^ A) ^ n * ‖q‖ ^ ((A : ℤ) + m) * Real.exp A * g n := fun n => by
    have h : ((((A * ((n + 1) * (n + 1 + 1) / 2)) : ℕ) : ℤ) + m * ((n + 1 : ℕ) : ℤ)) =
        ((A * n : ℕ) : ℤ) + (((A : ℤ) + m) + (((A * (n * (n + 1) / 2) : ℕ) : ℤ) + m * n)) := by
      rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring,
        Nat.add_mul_div_left _ _ two_pos]
      push_cast
      ring
    simp only [g]
    rw [h]
    simp only [zpow_add₀ hr, zpow_natCast, pow_succ, pow_mul]
    ring
  have hsum : Summable g := by
    have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (pow_lt_one₀ (norm_nonneg q) hq' hA.ne')).mul_const
      (‖q‖ ^ ((A : ℤ) + m))).mul_const (Real.exp A)
    simp only [zero_mul] at ht
    refine summable_of_ratio_norm_eventually_le one_half_lt_one ?_
    filter_upwards [ht.eventually (ge_mem_nhds (one_half_pos (α := ℝ)))] with n hn
    rw [hg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  refine ⟨fun n => C * g n, hsum.mul_left C, fun n ε hε => ?_⟩
  have he : ‖exp (ε * ((m : ℂ) + A * n))‖ ≤ Real.exp |(m : ℝ)| * Real.exp A ^ n := by
    rw [norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ((re_le_norm _).trans ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hε).le).trans
      ((norm_add_le _ _).trans_eq ?_)
    simp
    ring
  simp only [term, g, C, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_zpow]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) (norm_tail_le hq' n hε) B) (by positivity)
    (by positivity)).trans_eq ?_
  ring

/-- The series converges absolutely on the disc. -/
theorem summable_term (hA : 0 < A) (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) {ε : ℂ}
    (hε : ε ∈ ball (0 : ℂ) 1) : Summable fun n => ‖term A B q m n ε‖ := by
  obtain ⟨u, hu, hle⟩ := exists_bound_term (B := B) hA hq hq' m
  exact hu.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => hle n ε hε

/-- Each summand is holomorphic on the disc. -/
theorem differentiableOn_term (hq : ‖q‖ < 1) (m : ℤ) (n : ℕ) :
    DifferentiableOn ℂ (term A B q m n) (ball 0 1) := by
  have := differentiableOn_tail hq n
  unfold term
  fun_prop

/-- The series is holomorphic on the disc. -/
theorem differentiableOn_series (hA : 0 < A) (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    DifferentiableOn ℂ (series A B q m) (ball 0 1) := by
  obtain ⟨u, hu, hle⟩ := exists_bound_term (B := B) hA hq hq' m
  exact differentiableOn_tsum_of_summable_norm hu (differentiableOn_term hq' m) isOpen_ball hle

/-- The series is smooth at `0`. -/
theorem contDiffAt_series (hA : 0 < A) (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) (j : ℕ) :
    ContDiffAt ℂ j (series A B q m) 0 :=
  ((differentiableOn_series hA hq hq' m).analyticOnNhd isOpen_ball 0
    (mem_ball_self one_pos)).contDiffAt

/-- The inhomogeneous equation of the deformed series. -/
theorem recurrence (hA : 0 < A) (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) {ε : ℂ}
    (hε : ε ∈ ball (0 : ℂ) 1) :
    (∑ l ∈ Finset.range (B + 1), ((B.choose l : ℂ) * (-1) ^ l) * series A B q (m + l) ε) -
      (-1) ^ A * q ^ (m + A) * series A B q (m + A) ε =
      (1 - exp ε) ^ B * term A B q m 0 ε := by
  have hs : ∀ k, Summable fun n => term A B q k n ε := fun k =>
    (summable_term hA hq hq' k hε).of_norm
  have hb : ∀ n, ∑ l ∈ Finset.range (B + 1), ((B.choose l : ℂ) * (-1) ^ l) *
      term A B q (m + l) n ε = (1 - q ^ n * exp ε) ^ B * term A B q m n ε := fun n => by
    rw [sub_eq_neg_add (1 : ℂ), add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [term_add hq, neg_pow, one_pow, mul_one]
    ring
  have hsum : Summable fun n => (1 - q ^ n * exp ε) ^ B * term A B q m n ε :=
    (summable_sum (s := Finset.range (B + 1)) fun l _ =>
      (hs (m + (l : ℕ))).mul_left ((B.choose l : ℂ) * (-1) ^ l)).congr hb
  have hl : ∑ l ∈ Finset.range (B + 1), ((B.choose l : ℂ) * (-1) ^ l) * series A B q (m + l) ε =
      ∑' n, (1 - q ^ n * exp ε) ^ B * term A B q m n ε := by
    rw [← tsum_congr hb, Summable.tsum_finsetSum fun l _ => (hs _).mul_left _]
    exact Finset.sum_congr rfl fun l _ => tsum_mul_left.symm
  rw [hl, hsum.tsum_eq_zero_add, tsum_congr fun n => term_succ hq hq' m n ε, tsum_mul_left]
  simp only [pow_zero, one_mul, series]
  ring

/-- A product with the power `B` of a function vanishing at `0` has no derivative of order less
than `B` there. -/
theorem iteratedDeriv_pow_mul_eq_zero {u : ℂ → ℂ} (hu : Differentiable ℂ u) (hu0 : u 0 = 0)
    (j : ℕ) : ∀ (k : ℕ) (h : ℂ → ℂ), j < k → DifferentiableOn ℂ h (ball 0 1) →
      iteratedDeriv j (fun ε => u ε ^ k * h ε) 0 = 0 := by
  induction j with
  | zero =>
    intro k h hk _
    simp [hu0, Nat.pos_iff_ne_zero.mp hk]
  | succ j ih =>
    intro k h hk hh
    obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [iteratedDeriv_succ']
    have he : deriv (fun ε => u ε ^ (k + 1) * h ε) =ᶠ[𝓝 0]
        fun ε => u ε ^ k * ((k + 1 : ℕ) * deriv u ε * h ε + u ε * deriv h ε) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with ε hε
      have h1 := ((hu ε).hasDerivAt.pow (k + 1)).mul
        (hh.differentiableAt (isOpen_ball.mem_nhds hε)).hasDerivAt
      refine h1.deriv.trans ?_
      simp only [Pi.pow_apply, Nat.add_sub_cancel]
      ring
    rw [he.iteratedDeriv_eq j]
    refine ih k _ (by omega) ?_
    have h1 := (hu.differentiableOn.analyticOnNhd isOpen_ball (s := ball (0 : ℂ) 1)).deriv
    have h2 := (hh.analyticOnNhd isOpen_ball).deriv
    exact ((h1.differentiableOn.const_mul _).mul hh).add
      (hu.differentiableOn.mul h2.differentiableOn)

/-- The derivatives of order less than `B` solve the q-difference equation. -/
theorem recurrence_derivative (hA : 0 < A) (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) {j : ℕ}
    (hj : j < B) :
    (∑ l ∈ Finset.range (B + 1), ((B.choose l : ℂ) * (-1) ^ l) * derivative A B q j (m + l)) -
      (-1) ^ A * q ^ (m + A) * derivative A B q j (m + A) = 0 := by
  have hc := fun k => contDiffAt_series (B := B) hA hq hq' k j
  have he : (fun ε => (∑ l ∈ Finset.range (B + 1),
        ((B.choose l : ℂ) * (-1) ^ l) * series A B q (m + l) ε) -
      (-1) ^ A * q ^ (m + A) * series A B q (m + A) ε) =ᶠ[𝓝 0]
        fun ε => (1 - exp ε) ^ B * term A B q m 0 ε := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with ε hε using recurrence hA hq hq' m hε
  have h := (he.iteratedDeriv_eq j).trans (iteratedDeriv_pow_mul_eq_zero (u := fun ε => 1 - exp ε)
    (by fun_prop) (by simp) j B _ hj (differentiableOn_term hq' m 0))
  rw [← h]
  refine Eq.symm ((iteratedDeriv_sub (ContDiffAt.sum fun l _ => contDiffAt_const.mul (hc _))
    (contDiffAt_const.mul (hc _))).trans ?_)
  rw [iteratedDeriv_fun_sum fun l _ => contDiffAt_const.mul (hc _)]
  simp only [derivative, iteratedDeriv_const_mul_field]

/-- Multiplying by a smooth function keeps a zero of the derivatives of order less than `B`. -/
theorem iteratedDeriv_mul_eq_zero {f g : ℂ → ℂ} {j : ℕ} (hf : ContDiffAt ℂ j f 0)
    (hg : ContDiffAt ℂ j g 0) (h : ∀ i ≤ j, iteratedDeriv i g 0 = 0) :
    iteratedDeriv j (fun ε => f ε * g ε) 0 = 0 := by
  refine (iteratedDeriv_mul hf hg).trans (Finset.sum_eq_zero fun i _ => ?_)
  rw [h (j - i) (Nat.sub_le _ _), mul_zero]

/-- Derivatives of a combination. -/
theorem iteratedDeriv_combination {ι : Type*} [Fintype ι] {f : ι → ℂ → ℂ} (v : ι → ℂ) {j : ℕ}
    (hf : ∀ i, ContDiffAt ℂ j (f i) 0) :
    iteratedDeriv j (fun ε => ∑ i, v i * f i ε) 0 = ∑ i, v i * iteratedDeriv j (f i) 0 := by
  rw [iteratedDeriv_fun_sum fun i _ => contDiffAt_const.mul (hf i)]
  simp only [iteratedDeriv_const_mul_field]

/-- Derivatives of every order of a locally uniform limit of holomorphic functions. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ m, DifferentiableOn ℂ (F m) (ball 0 1))
    (h : TendstoLocallyUniformlyOn F f atTop (ball 0 1)) (j : ℕ) :
    TendstoLocallyUniformlyOn (fun m => iteratedDeriv j (F m)) (iteratedDeriv j f) atTop
      (ball 0 1) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    refine ih.deriv (Eventually.of_forall fun m => ?_) isOpen_ball
    simpa only [iteratedDeriv_eq_iterate] using
      (((hF m).analyticOnNhd isOpen_ball).iterated_deriv j).differentiableOn

/-- After division by `e^(m ε)` the series tends to its first summand. -/
theorem tendstoLocallyUniformlyOn_normalised (hA : 0 < A) (hq : q ≠ 0) (hq' : ‖q‖ < 1) (i : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (m : ℕ) (ε : ℂ) => exp (-((m : ℂ) * ε)) * series A B q ((m : ℤ) + i) ε)
      (term A B q i 0) atTop (ball 0 1) := by
  obtain ⟨u, hu, hle⟩ := exists_bound_term (B := B) hA hq hq' (i : ℤ)
  refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq').mul_const (∑' n, u n)
  rw [zero_mul] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with m hm
  intro ε hε
  have hs := (summable_term (B := B) hA hq hq' ((i : ℤ) + m) hε).of_norm
  have hterm : ∀ n, exp (-((m : ℂ) * ε)) * term A B q ((i : ℤ) + m) n ε =
      (q ^ n) ^ m * term A B q i n ε := fun n => by
    rw [term_add hq, mul_pow, ← exp_nat_mul, exp_neg]
    have := exp_ne_zero ((m : ℂ) * ε)
    field_simp
  rw [dist_eq_norm, add_comm (m : ℤ), series, ← tsum_mul_left, tsum_congr hterm,
    ((hs.mul_left (exp (-((m : ℂ) * ε)))).congr hterm).tsum_eq_zero_add]
  simp only [pow_zero, one_pow, one_mul, sub_add_cancel_left, norm_neg]
  refine lt_of_le_of_lt ?_ hm
  have hu' := (summable_nat_add_iff 1).mpr hu
  refine (tsum_of_norm_bounded (hu'.mul_left (‖q‖ ^ m)).hasSum fun n => ?_).trans ?_
  · rw [norm_mul, norm_pow, norm_pow, ← pow_mul, mul_comm (n + 1), pow_mul]
    refine mul_le_mul (pow_le_of_le_one (by positivity)
      (pow_le_one₀ (norm_nonneg q) hq'.le) n.succ_ne_zero) (hle _ ε hε) (norm_nonneg _)
      (by positivity)
  · rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hu.tsum_eq_zero_add]
    exact le_add_of_nonneg_left ((norm_nonneg _).trans (hle 0 0 (mem_ball_self one_pos)))

/-- For all large arguments the derivatives of order less than `B` have a non-zero Casoratian. -/
theorem eventually_casoratian_ne_zero (hA : 0 < A) (hq : q ≠ 0) (hq' : ‖q‖ < 1) :
    ∀ᶠ m : ℕ in atTop,
      (Matrix.of fun i j : Fin B => derivative A B q j ((m : ℤ) + (i : ℕ))).det ≠ 0 := by
  set L := Matrix.of fun i j : Fin B => iteratedDeriv (j : ℕ) (term A B q ((i : ℕ) : ℤ) 0) 0
  have hterm0 : ∀ k, AnalyticAt ℂ (term A B q k 0) 0 := fun k =>
    (differentiableOn_term hq' k 0).analyticOnNhd isOpen_ball 0 (mem_ball_self one_pos)
  have hL : L.det ≠ 0 := fun h0 => by
    obtain ⟨v, hv, hvL⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    have hP : AnalyticAt ℂ (fun ε => (tail q 0 ε ^ B)⁻¹) 0 :=
      (((differentiableOn_tail hq' 0).analyticOnNhd isOpen_ball 0
        (mem_ball_self one_pos)).pow B).inv (by simp [tail_zero hq'])
    have key : ∀ j : Fin B,
        iteratedDeriv (j : ℕ) (fun ε => ∑ i : Fin B, v i * exp (((i : ℕ) : ℂ) * ε)) 0 = 0 := by
      intro j
      have he : (fun ε => (tail q 0 ε ^ B)⁻¹ *
          ∑ i : Fin B, v i * term A B q ((i : ℕ) : ℤ) 0 ε) =ᶠ[𝓝 0]
            fun ε => ∑ i : Fin B, v i * exp (((i : ℕ) : ℂ) * ε) := by
        filter_upwards [((differentiableOn_tail hq' 0).differentiableAt
          (ball_mem_nhds 0 one_pos)).continuousAt.eventually_ne
            (by rw [tail_zero hq']; exact one_ne_zero)] with ε hε
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [term, mul_comm ε]
        field_simp
      rw [← he.iteratedDeriv_eq]
      refine iteratedDeriv_mul_eq_zero hP.contDiffAt
        (ContDiffAt.sum fun i _ => contDiffAt_const.mul (hterm0 _).contDiffAt) fun l hl => ?_
      rw [iteratedDeriv_combination v fun i => (hterm0 _).contDiffAt]
      simpa [Matrix.vecMul, dotProduct, L] using congrFun hvL ⟨l, lt_of_le_of_lt hl j.2⟩
    have hvand : Matrix.vecMul v (Matrix.vandermonde fun i : Fin B => ((i : ℕ) : ℂ)) = 0 := by
      funext j
      have h := key j
      rw [iteratedDeriv_combination v fun i =>
        (show Differentiable ℂ fun ε : ℂ => exp (((i : ℕ) : ℂ) * ε) by fun_prop).contDiff.contDiffAt]
        at h
      simpa [Matrix.vecMul, dotProduct, iteratedDeriv_cexp_const_mul] using h
    exact Matrix.det_vandermonde_ne_zero_iff.2
      (fun a b hab => Fin.ext (Nat.cast_injective hab))
      (Matrix.exists_vecMul_eq_zero_iff.1 ⟨v, hv, hvand⟩)
  have hlim : Tendsto (fun m : ℕ => (Matrix.of fun i j : Fin B => iteratedDeriv (j : ℕ)
      (fun ε => exp (-((m : ℂ) * ε)) * series A B q ((m : ℤ) + (i : ℕ)) ε) 0).det) atTop
      (𝓝 L.det) := by
    refine (continuous_id.matrix_det.tendsto L).comp
      (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)
    refine (tendstoLocallyUniformlyOn_iteratedDeriv (fun m => ?_)
      (tendstoLocallyUniformlyOn_normalised hA hq hq' i) j).tendsto_at (mem_ball_self one_pos)
    exact (show Differentiable ℂ fun ε : ℂ => exp (-((m : ℂ) * ε)) by fun_prop).differentiableOn.mul
      (differentiableOn_series hA hq hq' _)
  filter_upwards [hlim.eventually (isOpen_ne.mem_nhds hL)] with m hm h0
  obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hm (Matrix.exists_vecMul_eq_zero_iff.1 ⟨v, hv, funext fun j => ?_⟩)
  have hd : Differentiable ℂ fun ε : ℂ => exp (-((m : ℂ) * ε)) := by fun_prop
  have hc := fun (i : Fin B) (l : ℕ) =>
    contDiffAt_series (B := B) hA hq hq' ((m : ℤ) + (i : ℕ)) l
  have h := iteratedDeriv_mul_eq_zero (f := fun ε : ℂ => exp (-((m : ℂ) * ε)))
    (g := fun ε => ∑ i : Fin B, v i * series A B q ((m : ℤ) + (i : ℕ)) ε) (j := (j : ℕ))
    hd.contDiff.contDiffAt (ContDiffAt.sum fun i _ => contDiffAt_const.mul (hc i _)) fun l hl => by
      rw [iteratedDeriv_combination v fun i => hc i l]
      simpa [Matrix.vecMul, dotProduct, derivative] using congrFun hvM ⟨l, lt_of_le_of_lt hl j.2⟩
  simp only [Finset.mul_sum] at h
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
  refine Eq.trans ?_ h
  rw [← iteratedDeriv_combination v fun i => hd.contDiff.contDiffAt.mul (hc i _)]
  exact congrArg (fun F => iteratedDeriv (j : ℕ) F 0)
    (funext fun ε => Finset.sum_congr rfl fun i _ => by ring)

end StateIntegralDescendant

end
