import Mathlib.NumberTheory.LSeries.HurwitzZetaEven

/-!
# The expansion of a theta series at `q = 1`

At `q = e^h` with `h < 0` the theta series `∑ q^{a n² + b n + c}` is `√(π / (-a h))` times an
exponential of `h`, up to a function that vanishes to all orders at `h = 0`.  So its expansion has
half-odd powers of `-h` only.

## Main results

* `FurtherNotions.GukovManolescu.tsum_theta_sub_isBigO`
-/

open Filter Asymptotics Real HurwitzZeta
open scoped Topology

namespace FurtherNotions.GukovManolescu

/-- The sum of a theta series at `q = e^{-t}` is a value of the kernel of the Hurwitz zeta
function. -/
theorem hasSum_theta {a : ℝ} (ha : 0 < a) (b c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => exp (-(a * n ^ 2 + b * n + c) * t))
      (exp (-(c - b ^ 2 / (4 * a)) * t) * evenKernel (b / (2 * a) : ℝ) (a * t / π)) := by
  have h := (hasSum_int_evenKernel (b / (2 * a)) (t := a * t / π) (by positivity)).mul_left
    (exp (-(c - b ^ 2 / (4 * a)) * t))
  refine h.congr_fun fun n => ?_
  rw [← exp_add]
  congr 1
  field_simp
  ring

/-- The kernel at small `x` is `x^{-1/2}`, up to a function that vanishes to all orders. -/
theorem evenKernel_sub_isBigO (α : UnitAddCircle) (N : ℕ) :
    (fun x : ℝ => evenKernel α x - 1 / x ^ (1 / 2 : ℝ)) =O[𝓝[>] 0] fun x => x ^ N := by
  obtain ⟨p, hp, h⟩ := isBigO_atTop_cosKernel_sub α
  have h1 := (h.comp_tendsto tendsto_inv_nhdsGT_zero).mul
    (isBigO_refl (fun x : ℝ => 1 / x ^ (1 / 2 : ℝ)) (𝓝[>] 0))
  refine IsBigO.trans (h1.congr' ?_ .rfl) ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [evenKernel_functional_equation]
    simp only [Function.comp_apply, one_div]
    ring
  · have h2 : Tendsto (fun y : ℝ => y ^ ((N : ℝ) + 1 / 2) * exp (-p * y)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hp
    have h3 := ((h2.comp tendsto_inv_nhdsGT_zero).isBigO_one ℝ).mul
      (isBigO_refl (fun x : ℝ => x ^ N) (𝓝[>] 0))
    refine (h3.congr' ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      simp only [Function.comp_apply]
      rw [rpow_add (inv_pos.2 hx), rpow_natCast, inv_pow, inv_rpow hx.le, one_div]
      field_simp
    · exact .of_eq (funext fun x => one_mul _)

/-- **The expansion of a theta series at `q = e^h`**, `h → 0` from below: up to a function that
vanishes to all orders, it is `√(π / (-a h))` times an exponential of `h`. -/
theorem tsum_theta_sub_isBigO {a : ℝ} (ha : 0 < a) (b c : ℝ) (N : ℕ) :
    (fun h : ℝ => ∑' n : ℤ, exp ((a * n ^ 2 + b * n + c) * h) -
      √(π / (a * -h)) * exp ((c - b ^ 2 / (4 * a)) * h)) =O[𝓝[<] 0] fun h => h ^ N := by
  have ht : Tendsto (fun h : ℝ => a * -h / π) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
      exact div_pos (mul_pos ha (neg_pos.2 hh)) pi_pos
  have h1 := ((evenKernel_sub_isBigO (b / (2 * a) : ℝ) N).comp_tendsto ht).mul
    ((Continuous.tendsto' (f := fun h : ℝ => exp ((c - b ^ 2 / (4 * a)) * h)) (by fun_prop) 0 1
      (by simp)).mono_left nhdsWithin_le_nhds |>.isBigO_one ℝ)
  refine (h1.congr' ?_ .rfl).trans ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
    have h2 := (hasSum_theta ha b c (neg_pos.2 hh)).tsum_eq
    simp only [neg_mul_neg] at h2
    rw [h2, Function.comp_apply, sqrt_eq_rpow, ← inv_div (a * -h) π,
      inv_rpow (div_pos (mul_pos ha (neg_pos.2 hh)) pi_pos).le, one_div (_ ^ _)]
    ring
  · refine IsBigO.of_bound (|(a / π) ^ N|) (.of_forall fun h => le_of_eq ?_)
    simp only [Function.comp_apply, mul_one, norm_eq_abs]
    rw [← abs_mul, ← mul_pow, abs_pow, abs_pow, ← abs_neg (a / π * h)]
    congr 2
    ring

end FurtherNotions.GukovManolescu
