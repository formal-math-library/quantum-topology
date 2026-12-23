/-
The infinite product in the integrand of the figure-eight knot and its theta function.
-/
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The infinite product and its theta function

For `q = exp (2 π i τ)` and `X = exp (2 π i z)` the product of the `1 + q ^ (j + 1 / 2) X` is an
entire function of `z`.  With the same product at `-z` it gives a theta function, whose zeros lie in
`(1 + τ) / 2 + ℤ + ℤ τ`.
-/

noncomputable section

open Complex Filter Metric Topology

open scoped Real

namespace FurtherTheorems.StateIntegral

/-- The exponential `exp (2 π i z)`. -/
def wave (z : ℂ) : ℂ := exp (2 * π * I * z)

theorem wave_add (z w : ℂ) : wave (z + w) = wave z * wave w := by
  rw [wave, mul_add, exp_add, wave, wave]

theorem wave_sub (z w : ℂ) : wave (z - w) = wave z / wave w := by
  rw [wave, mul_sub, exp_sub, wave, wave]

theorem wave_neg (z : ℂ) : wave (-z) = (wave z)⁻¹ := by
  rw [wave, mul_neg, exp_neg, wave]

theorem wave_ne_zero (z : ℂ) : wave z ≠ 0 := exp_ne_zero _

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]

@[simp] theorem wave_intCast (n : ℤ) : wave n = 1 := by
  rw [wave, mul_comm, exp_int_mul_two_pi_mul_I]

@[simp] theorem wave_one : wave 1 = 1 := by simpa using wave_intCast 1

theorem wave_half : wave (1 / 2) = -1 := by
  rw [wave, show 2 * π * I * (1 / 2) = π * I by ring, exp_pi_mul_I]

theorem wave_int_mul (n : ℤ) (z : ℂ) : wave (n * z) = wave z ^ n := by
  rw [wave, wave, ← exp_int_mul]
  ring_nf

theorem wave_nat_mul (n : ℕ) (z : ℂ) : wave (n * z) = wave z ^ n := by
  rw [wave, wave, ← exp_nat_mul]
  ring_nf

theorem norm_wave (z : ℂ) : ‖wave z‖ = Real.exp (-(2 * π * z.im)) := by
  rw [wave, norm_exp]
  congr 1
  simp [mul_re, mul_im]

theorem differentiable_wave : Differentiable ℂ wave := by
  unfold wave
  fun_prop

/-- The product of the `1 + q ^ (j + 1 / 2) X`. -/
def eulerProduct (τ z : ℂ) : ℂ := ∏' j : ℕ, (1 + wave (z + (j + 1 / 2) * τ))

variable {τ : ℂ} (hτ : 0 < τ.im)

include hτ

theorem norm_wave_lt_one : ‖wave τ‖ < 1 := by
  rw [norm_wave, Real.exp_lt_one_iff]
  have := Real.pi_pos
  nlinarith

/-- The parameter of the second product. -/
theorem im_neg_inv_pos : 0 < (-τ⁻¹).im := by
  rw [neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hτ (normSq_pos.2 fun h => by simp [h] at hτ)

omit hτ in
theorem wave_factor (z : ℂ) (j : ℕ) :
    wave (z + (j + 1 / 2) * τ) = wave (z + τ / 2) * wave τ ^ j := by
  rw [← wave_nat_mul, ← wave_add]
  ring_nf

theorem summable_factor (z : ℂ) : Summable fun j : ℕ => ‖wave (z + (j + 1 / 2) * τ)‖ := by
  simp only [wave_factor, norm_mul, norm_pow]
  exact (summable_geometric_of_lt_one (norm_nonneg _) (norm_wave_lt_one hτ)).mul_left _

theorem multipliable_factor (z : ℂ) : Multipliable fun j : ℕ => 1 + wave (z + (j + 1 / 2) * τ) :=
  multipliable_one_add_of_summable (summable_factor hτ z)

/-- A bound for the product. -/
theorem norm_eulerProduct_le (z : ℂ) : ‖eulerProduct τ z‖ ≤
    Real.exp (‖wave (z + τ / 2)‖ / (1 - ‖wave τ‖)) := by
  refine le_of_tendsto' (multipliable_factor hτ z).hasProd.tendsto_prod_nat.norm fun n => ?_
  rw [norm_prod]
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => (norm_add_le _ _).trans_eq
    (by rw [norm_one])).trans ?_
  refine (Real.prod_one_add_le_exp_sum _ fun _ => norm_nonneg _).trans (Real.exp_le_exp.2 ?_)
  refine ((summable_factor hτ z).sum_le_tsum _ fun _ _ => norm_nonneg _).trans_eq ?_
  simp only [wave_factor, norm_mul, norm_pow]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) (norm_wave_lt_one hτ),
    ← div_eq_mul_inv]

/-- The product is entire. -/
theorem differentiable_eulerProduct : Differentiable ℂ (eulerProduct τ) := by
  intro z
  have h : MultipliableLocallyUniformlyOn (fun (j : ℕ) (w : ℂ) => 1 + wave (w + (j + 1 / 2) * τ))
      (ball z 1) := by
    refine Summable.multipliableLocallyUniformlyOn_nat_one_add isOpen_ball
      ((summable_geometric_of_lt_one (norm_nonneg _) (norm_wave_lt_one hτ)).mul_left
        (Real.exp (2 * π * (1 - (z + τ / 2).im)))) (Eventually.of_forall fun j w hw => ?_)
      fun j => (differentiable_wave.comp (by fun_prop)).continuous.continuousOn
    rw [wave_factor, norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [norm_wave, Real.exp_le_exp]
    have h1 : |(w - z).im| ≤ 1 := (abs_im_le_norm _).trans (mem_ball_iff_norm.1 hw).le
    have h2 := (abs_le.1 h1).1
    have := Real.pi_pos
    rw [sub_im] at h2
    rw [add_im, add_im]
    nlinarith
  exact (h.hasProdLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun _ => DifferentiableOn.fun_finsetProd fun j _ =>
      ((differentiable_wave.comp (by fun_prop : Differentiable ℂ fun w : ℂ =>
        w + (j + 1 / 2) * τ)).const_add 1).differentiableOn) isOpen_ball).differentiableAt
      (ball_mem_nhds z one_pos)

omit hτ in
/-- The product has the period `1`. -/
theorem eulerProduct_add_int (z : ℂ) (n : ℤ) : eulerProduct τ (z + n) = eulerProduct τ z := by
  refine tprod_congr fun j => ?_
  rw [add_right_comm, wave_add, wave_intCast, mul_one]

/-- The first factor splits off. -/
theorem eulerProduct_eq (z : ℂ) :
    eulerProduct τ z = (1 + wave (z + τ / 2)) * eulerProduct τ (z + τ) := by
  have := (multipliable_factor hτ (z + τ)).congr
    (f := fun j : ℕ => 1 + wave (z + τ + (j + 1 / 2) * τ))
    (g := fun j : ℕ => 1 + wave (z + ((j + 1 : ℕ) + 1 / 2) * τ))
    fun j => by push_cast; ring_nf
  have h := tprod_eq_zero_mul' (f := fun j : ℕ => 1 + wave (z + (j + 1 / 2) * τ)) this
  refine h.trans ?_
  congr 1
  · congr 2
    push_cast
    ring
  · refine tprod_congr fun j => ?_
    push_cast
    ring_nf

/-- The zeros of the product. -/
theorem eulerProduct_eq_zero_iff {z : ℂ} :
    eulerProduct τ z = 0 ↔ ∃ j : ℕ, wave (z + (j + 1 / 2) * τ) = -1 := by
  constructor
  · intro h
    by_contra! h'
    refine tprod_one_add_ne_zero_of_summable (fun j h0 => h' j ?_) (summable_factor hτ z) h
    linear_combination h0
  · rintro ⟨j, hj⟩
    exact tprod_of_exists_eq_zero ⟨j, by rw [hj, add_neg_cancel]⟩

omit hτ in
theorem wave_eq_neg_one_iff {z : ℂ} : wave z = -1 ↔ ∃ n : ℤ, z = n + 1 / 2 := by
  rw [← sub_eq_zero, sub_neg_eq_add, add_comm]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (show exp (2 * π * I * (z - 1 / 2)) = 1 by
      rw [← wave, wave_sub, wave_half]
      linear_combination -h)
    refine ⟨n, ?_⟩
    have : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
    refine mul_left_cancel₀ this ?_
    linear_combination hn
  · rintro ⟨n, rfl⟩
    rw [wave_add, wave_intCast, wave_half]
    norm_num

/-- The theta function. -/
def theta (τ z : ℂ) : ℂ := eulerProduct τ z * eulerProduct τ (-z)

theorem differentiable_theta : Differentiable ℂ (theta τ) :=
  (differentiable_eulerProduct hτ).mul ((differentiable_eulerProduct hτ).comp differentiable_neg)

omit hτ in
theorem theta_add_int (z : ℂ) (n : ℤ) : theta τ (z + n) = theta τ z := by
  rw [theta, theta, eulerProduct_add_int, neg_add, ← Int.cast_neg, eulerProduct_add_int]

/-- The theta function under the translation by `τ`. -/
theorem theta_add (z : ℂ) : theta τ (z + τ) * wave (z + τ / 2) = theta τ z := by
  have h := eulerProduct_eq hτ (-(z + τ))
  rw [show -(z + τ) + τ / 2 = -(z + τ / 2) by ring, show -(z + τ) + τ = -z by ring, wave_neg] at h
  rw [theta, theta, h, eulerProduct_eq hτ z]
  linear_combination eulerProduct τ (z + τ) * eulerProduct τ (-z) *
    inv_mul_cancel₀ (wave_ne_zero (z + τ / 2))

/-- The theta function under the translations of the lattice. -/
theorem theta_add_int_mul (z : ℂ) (n : ℤ) :
    theta τ (z + n * τ) * wave (n * z + n ^ 2 * τ / 2) = theta τ z := by
  have step (n : ℤ) : theta τ (z + (n + 1 : ℤ) * τ) *
      wave ((n + 1 : ℤ) * z + (n + 1 : ℤ) ^ 2 * τ / 2) =
        theta τ (z + n * τ) * wave (n * z + n ^ 2 * τ / 2) := by
    rw [← theta_add hτ (z + n * τ), mul_assoc, ← wave_add]
    push_cast
    ring_nf
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [step, ih]
  | pred n ih =>
    have := step (-n - 1)
    rw [sub_add_cancel] at this
    rw [← this, ih]

/-- The zeros of the theta function. -/
theorem exists_of_theta_eq_zero {x y : ℝ} (h : theta τ (x + y * τ) = 0) :
    ∃ m n : ℤ, x = m + 1 / 2 ∧ y = n + 1 / 2 := by
  have key {x y : ℝ} (h : eulerProduct τ (x + y * τ) = 0) :
      ∃ m n : ℤ, x = m + 1 / 2 ∧ y = n + 1 / 2 := by
    obtain ⟨j, hj⟩ := (eulerProduct_eq_zero_iff hτ).1 h
    obtain ⟨k, hk⟩ := wave_eq_neg_one_iff.1 hj
    have hk' : (x : ℂ) + ((y + (j + 1 / 2) : ℝ) : ℂ) * τ = ((k + 1 / 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination hk
    have h1 := congrArg Complex.im hk'
    have h2 := congrArg Complex.re hk'
    rw [add_im, ofReal_im, zero_add, im_ofReal_mul, ofReal_im, mul_eq_zero,
      or_iff_left hτ.ne'] at h1
    rw [h1, ofReal_zero, zero_mul, add_zero, ofReal_re, ofReal_re] at h2
    refine ⟨k, -j - 1, h2, ?_⟩
    push_cast
    linarith
  rcases mul_eq_zero.1 h with h | h
  · exact key h
  · obtain ⟨m, n, hm, hn⟩ := key (x := -x) (y := -y) (by
      rw [← h]
      push_cast
      ring_nf)
    refine ⟨-m - 1, -n - 1, ?_, ?_⟩ <;>
    · push_cast
      linarith

end FurtherTheorems.StateIntegral

end
