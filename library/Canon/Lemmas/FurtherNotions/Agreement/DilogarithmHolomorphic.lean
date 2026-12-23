/-
Faddeev's quantum dilogarithm as a holomorphic function of two variables.
-/
import Canon.Lemmas.FurtherNotions.Agreement.DilogarithmZeros
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Holomorphy
import Canon.Lemmas.FurtherTheorems.StateIntegral.FaddeevPlane

/-!
# The quantum dilogarithm as a function of the parameter and the argument

The function `Complex.faddeevPhiC` is given by an integral in a strip and continued by a functional
equation.  The number of steps by which a point is brought back to the strip does not matter, as
long as they end there, and near a given parameter and point it may be kept fixed.  So the function
is holomorphic in both variables where it has no pole.

## Main results

* `FurtherNotions.differentiableAt_faddeevPhiC`: the function is holomorphic in two variables.
-/

open Complex Filter Topology Finset AndersenKashaev
open Checks.FaddeevProduct (partialProd exp_log_mul partialProd_add_inv)
open FurtherTheorems.StateIntegral (partialProd_sub inv_faddeevPhiC)
open QuantisationTheory.FiveTwo (continuousAt_width differentiableAt_faddeevPhiLog_pair)

open scoped Real

namespace FurtherNotions

variable {a z : ℂ} {m n : ℕ}

namespace FaddeevPhi

/-- The first `n` factors split off. -/
theorem partialProd_add (s a : ℂ) (n k : ℕ) (z : ℂ) :
    partialProd s a (n + k) z = partialProd s a n z * partialProd s a k (z + n * s * a * I) := by
  rw [partialProd, prod_range_add]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  push_cast
  ring_nf

/-- The height of a point below another one. -/
theorem im_sub_step (a z : ℂ) (n : ℕ) : (z - n * a * I).im = z.im - n * a.re := by
  simp

/-- The value given by `n` steps downwards does not depend on `n`. -/
theorem exp_log_div_eq (ha : 0 < a.re) (hmn : n ≤ m) (hn : |z.im - n * a.re| < width a / 2)
    (hm : |z.im - m * a.re| < width a / 2) :
    exp (faddeevPhiLog a (z - m * a * I)) / partialProd (-1) a m z =
      exp (faddeevPhiLog a (z - n * a * I)) / partialProd (-1) a n z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have h := exp_log_mul ha _ k 0 rfl (z - (n + k : ℕ) * a * I) (by rwa [im_sub_step]) (by
    rw [im_sub_step]
    convert hn using 2
    push_cast
    ring)
  have h1 := partialProd_sub (s := 1) (a := a) k (z - n * a * I)
  rw [show z - n * a * I - k * 1 * a * I = z - (n + k : ℕ) * a * I by push_cast; ring] at h1
  rw [show z - (n + k : ℕ) * a * I + k * a * I - (0 : ℕ) * a⁻¹ * I = z - n * a * I by
    push_cast; ring, h1, partialProd, range_zero, prod_empty, mul_one] at h
  have h0 : partialProd (-1) a k (z - n * a * I) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at h
    exact exp_ne_zero _ h
  rw [partialProd_add, show z + n * -1 * a * I = z - n * a * I by ring, h,
    mul_comm (partialProd _ _ n _), mul_div_mul_left _ _ h0]

/-- Steps of the two kinds give the same value. -/
theorem exp_log_div_inv (ha : 0 < a.re) (hn : |z.im - n * a.re| < width a / 2)
    (hm : |z.im - m * a⁻¹.re| < width a / 2) :
    exp (faddeevPhiLog a (z - m * a⁻¹ * I)) / partialProd (-1) a⁻¹ m z =
      exp (faddeevPhiLog a (z - n * a * I)) / partialProd (-1) a n z := by
  have h0 : a ≠ 0 := Complex.ne_zero_of_re_pos ha
  have h := exp_log_mul ha _ n m rfl (z - n * a * I) (by rwa [im_sub_step]) (by
    rw [im_sub_step]
    convert hm using 2
    ring)
  have h1 := partialProd_sub (s := 1) (a := a) n z
  rw [mul_one] at h1
  have h2 : partialProd (-1) a⁻¹ m (z - n * a * I) = partialProd (-1) a⁻¹ m z := by
    clear h h1 hn hm
    induction n with
    | zero => simp
    | succ n ih =>
      have := partialProd_add_inv (inv_ne_zero h0) (-1) m (z - (n + 1 : ℕ) * a * I)
      rw [inv_inv] at this
      rw [← ih, ← this]
      push_cast
      ring_nf
  rw [h1, h2, sub_add_cancel] at h
  by_cases hz : partialProd (-1) a n z = 0
  · rw [hz, zero_mul] at h
    have : partialProd (-1) a⁻¹ m z = 0 := (mul_eq_zero.1 h).resolve_left (exp_ne_zero _)
    rw [hz, this, div_zero, div_zero]
  · have hz' : partialProd (-1) a⁻¹ m z ≠ 0 := fun h3 => by
      rw [h3, mul_zero] at h
      exact mul_ne_zero hz (exp_ne_zero _) h.symm
    rw [div_eq_div_iff hz' hz, h, mul_comm]

/-- The quantum dilogarithm from any number of steps downwards that ends in the strip. -/
theorem faddeevPhiC_eq (ha : 0 < a.re) (hz : -(width a / 2) < z.im)
    (hn : |z.im - n * a.re| < width a / 2) :
    faddeevPhiC a z = exp (faddeevPhiLog a (z - n * a * I)) / partialProd (-1) a n z := by
  rcases lt_or_ge z.im 0 with h0 | h0
  · have h1 : |z.im| < width a / 2 := by
      rw [abs_of_neg h0]
      linarith
    rw [faddeevPhiC_eq_exp_faddeevPhiLog ha h1,
      exp_log_div_eq ha n.zero_le (by simpa using h1) hn]
    simp [partialProd]
  obtain ⟨hp, hw, -, -⟩ := faddeevPeriod_spec ha
  have hk : |z.im - ⌊|z.im| / (faddeevPeriod a).re⌋₊ * (faddeevPeriod a).re| < width a / 2 := by
    have hle := (le_div_iff₀ hp).1 (Nat.floor_le (div_nonneg (abs_nonneg z.im) hp.le))
    have hlt := (div_lt_iff₀ hp).1 (Nat.lt_floor_add_one (|z.im| / (faddeevPeriod a).re))
    rw [abs_of_nonneg h0] at hle hlt ⊢
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hP (β : ℂ) (k : ℕ) : ∏ j ∈ range k, (1 + exp (2 * π * β * (z - (j + 1 / 2) * β * I))) =
      partialProd (-1) β k z := prod_congr rfl fun j _ => by ring_nf
  simp only [faddeevPhiC, if_neg ha.le.not_gt, if_neg ha.not_ge, if_pos h0, hP]
  generalize ⌊|z.im| / (faddeevPeriod a).re⌋₊ = k at hk ⊢
  have hβ : faddeevPeriod a = a ∨ faddeevPeriod a = a⁻¹ := by
    rw [faddeevPeriod]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hβ with h | h <;> rw [h] at hk ⊢
  · rcases le_total n k with hnk | hnk
    · exact exp_log_div_eq ha hnk hn hk
    · exact (exp_log_div_eq ha hnk hk hn).symm
  · exact exp_log_div_inv ha hn hk

/-- Some number of steps downwards ends in the strip. -/
theorem exists_step (ha : 0 < a.re) (hz : -(width a / 2) < z.im) :
    ∃ n : ℕ, |z.im - n * a.re| < width a / 2 := by
  have hw : a.re < width a := by
    rw [width]
    linarith [inv_re_pos ha]
  rcases lt_or_ge z.im (width a / 2) with h | h
  · exact ⟨0, by simpa [abs_lt] using ⟨hz, h⟩⟩
  · have h0 : 0 ≤ z.im := by linarith
    refine ⟨⌊z.im / a.re + 1 / 2⌋₊, ?_⟩
    have hle := Nat.floor_le (by positivity : 0 ≤ z.im / a.re + 1 / 2)
    have hlt := Nat.lt_floor_add_one (z.im / a.re + 1 / 2)
    rw [← sub_le_iff_le_add, le_div_iff₀ ha] at hle
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ ha] at hlt
    rw [abs_lt]
    constructor <;> linarith

/-- The reciprocal of the quantum dilogarithm is holomorphic above the lower edge of the strip. -/
theorem differentiableAt_inv (ha : 0 < a.re) (hz : -(width a / 2) < z.im) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => (faddeevPhiC p.1 p.2)⁻¹) (a, z) := by
  obtain ⟨n, hn⟩ := exists_step ha hz
  have hf : DifferentiableAt ℂ (fun p : ℂ × ℂ => partialProd (-1) p.1 n p.2 *
      exp (-faddeevPhiLog p.1 (p.2 - n * p.1 * I))) (a, z) := by
    have h : DifferentiableAt ℂ (fun p : ℂ × ℂ => faddeevPhiLog p.1 (p.2 - n * p.1 * I)) (a, z) :=
      (differentiableAt_faddeevPhiLog_pair (p := (a, z - n * a * I)) ha
        (by rwa [im_sub_step])).comp (a, z) (f := fun p : ℂ × ℂ => (p.1, p.2 - n * p.1 * I))
        (by fun_prop)
    have h' : DifferentiableAt ℂ (fun p : ℂ × ℂ => partialProd (-1) p.1 n p.2) (a, z) := by
      unfold partialProd
      clear h hn
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [prod_range_succ]
        exact ih.mul (by fun_prop)
    exact h'.mul h.neg.cexp
  refine hf.congr_of_eventuallyEq ?_
  have hre : ContinuousAt (fun p : ℂ × ℂ => p.1.re) (a, z) := by fun_prop
  have hw : ContinuousAt (fun p : ℂ × ℂ => width p.1 / 2) (a, z) :=
    (ContinuousAt.comp (f := Prod.fst) (continuousAt_width ha) continuousAt_fst).div_const (2 : ℝ)
  filter_upwards [continuousAt_const.eventually_lt hre ha,
    hw.neg.eventually_lt (by fun_prop : ContinuousAt (fun p : ℂ × ℂ => p.2.im) (a, z)) hz,
    ContinuousAt.eventually_lt
      (by fun_prop : ContinuousAt (fun p : ℂ × ℂ => |p.2.im - n * p.1.re|) (a, z)) hw hn]
    with p h1 h2 h3
  rw [faddeevPhiC_eq h1 h2 h3, inv_div, exp_neg, div_eq_mul_inv]

/-- Below the upper edge of the strip the quantum dilogarithm is holomorphic. -/
theorem differentiableAt_of_im_lt (ha : 0 < a.re) (hz : z.im < width a / 2) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => faddeevPhiC p.1 p.2) (a, z) := by
  have h0 : a ≠ 0 := Complex.ne_zero_of_re_pos ha
  have h := (differentiableAt_inv (z := -z) ha (by rw [neg_im]; linarith)).comp (a, z)
    (f := fun p : ℂ × ℂ => (p.1, -p.2)) (by fun_prop)
  have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => exp (π * I * (p.1 ^ 2 + (p.1 ^ 2)⁻¹) / 12) *
      exp (π * I * p.2 ^ 2)) (a, z) := by
    have : DifferentiableAt ℂ (fun p : ℂ × ℂ => (p.1 ^ 2)⁻¹) (a, z) :=
      DifferentiableAt.inv (by fun_prop) (pow_ne_zero 2 h0)
    fun_prop
  refine (h.mul h1).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_const.eventually_lt
    (by fun_prop : ContinuousAt (fun p : ℂ × ℂ => p.1.re) (a, z)) ha] with p hp
  simp only [Function.comp_apply, Pi.mul_apply]
  rw [inv_faddeevPhiC hp, neg_neg, neg_sq, mul_assoc, inv_mul_cancel₀, mul_one]
  exact mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)

end FaddeevPhi

open FaddeevPhi

/-- **The quantum dilogarithm is holomorphic in the parameter and the argument** at every point
which is not a pole. -/
theorem differentiableAt_faddeevPhiC (ha : 0 < a.re)
    (h : ∀ m n : ℕ, z ≠ I / 2 * (a + a⁻¹) + m * (I * a) + n * (I * a⁻¹)) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => faddeevPhiC p.1 p.2) (a, z) := by
  rcases lt_or_ge z.im (width a / 2) with hz | hz
  · exact differentiableAt_of_im_lt ha hz
  have hw := width_pos ha
  have h0 : faddeevPhiC a z ≠ 0 := fun h0 => by
    obtain ⟨m, n, hmn⟩ := (faddeevPhiC_eq_zero_iff_of_nonneg ha (by linarith)).1 h0
    exact h m n hmn
  exact ((differentiableAt_inv ha (by linarith)).inv (inv_ne_zero h0)).congr_of_eventuallyEq
    (Eventually.of_forall fun p => (inv_inv _).symm)

end FurtherNotions
