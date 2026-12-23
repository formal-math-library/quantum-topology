/-
The infinite products of Faddeev's quantum dilogarithm.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FaddeevBounds
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# The quantum dilogarithm and its infinite products

## Main results

* `FurtherNotions.faddeevPhiC_eq_tprod_div`: the quotient of two infinite products.
* `FurtherNotions.tprod_one_sub_ne_zero`: where such a product is not `0`.
* `FurtherNotions.toMeromorphicNFOn_div_apply`: the values of a meromorphic function that is given by a
  quotient.
-/

open Complex Filter Topology
open FurtherTheorems.StateIntegral (infProd faddeevPhiC_eq_div)

open scoped Real

namespace FurtherNotions

variable {b : ℂ}

/-- An infinite product of the factors `1 - a q ^ n` is `0` only if a factor is. -/
theorem tprod_one_sub_ne_zero {a q : ℂ} (hq : ‖q‖ < 1) (h : ∀ n : ℕ, a * q ^ n ≠ 1) :
    ∏' n : ℕ, (1 - a * q ^ n) ≠ 0 := by
  simp only [sub_eq_add_neg]
  refine tprod_one_add_ne_zero_of_summable (fun n h' => h n ?_) ?_
  · linear_combination -h'
  · simp only [norm_neg, norm_mul, norm_pow]
    exact (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _

/-- The infinite products are holomorphic. -/
theorem differentiable_tprod_one_sub {q : ℂ} (hq : ‖q‖ < 1) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ fun x => ∏' n : ℕ, (1 - f x * q ^ n) := by
  have h := (FurtherTheorems.StateIntegral.differentiable_tprod hq).comp hf.neg
  simpa only [Function.comp_def, Pi.neg_apply, neg_mul, ← sub_eq_add_neg] using h

/-- A meromorphic function with the value `0` at its poles is determined by its values near each
point. -/
theorem toMeromorphicNFOn_univ_eq {f g : ℂ → ℂ} (hg : ∀ x, MeromorphicNFAt g x)
    (h : ∀ x, f =ᶠ[𝓝[≠] x] g) : toMeromorphicNFOn f Set.univ = g := by
  have hf : MeromorphicOn f Set.univ := fun x _ => (hg x).meromorphicAt.congr (h x).symm
  funext x
  have h' := toMeromorphicNFAt_eventuallyEq_nhds_congr (h x)
  rw [toMeromorphicNFAt_eq_self.2 (hg x)] at h'
  exact ((toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hf (Set.mem_univ x)).trans h').eq_of_nhds

/-- The value of the meromorphic function given by a quotient, where the denominator is not `0`. -/
theorem toMeromorphicNFOn_div_apply {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) {x : ℂ} (hx : g x ≠ 0) :
    toMeromorphicNFOn (fun y => f y / g y) Set.univ x = f x / g x := by
  have hm : MeromorphicOn (fun y => f y / g y) Set.univ := fun y _ =>
    (hf.analyticAt y).meromorphicAt.div (hg.analyticAt y).meromorphicAt
  exact (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hm (Set.mem_univ x)).eq_of_nhds.trans
    (congrFun (toMeromorphicNFAt_eq_self.2
      ((hf.analyticAt x).div (hg.analyticAt x) hx).meromorphicNFAt) x)

/-- The product in the numerator. -/
theorem tprod_numerator (hb : b ≠ 0) (x : ℂ) : ∏' n : ℕ, (1 -
    exp (2 * π * b * (x + I / 2 * (b + b⁻¹))) * exp (2 * π * I * b ^ 2) ^ n) = infProd 1 b x := by
  refine tprod_congr fun n => ?_
  rw [← exp_nat_mul, ← exp_add, show 2 * π * b * (x + I / 2 * (b + b⁻¹)) +
    n * (2 * π * I * b ^ 2) = 2 * π * b * (x + 1 * (n + 1 / 2) * b * I) + π * I by
      field_simp; ring, exp_add, exp_pi_mul_I, mul_neg_one, sub_neg_eq_add]

/-- The product in the denominator. -/
theorem tprod_denominator (hb : b ≠ 0) (x : ℂ) : ∏' n : ℕ, (1 -
    exp (2 * π * b⁻¹ * (x - I / 2 * (b + b⁻¹))) * exp (-(2 * π * I) / b ^ 2) ^ n) =
      infProd (-1) b⁻¹ x := by
  refine tprod_congr fun n => ?_
  rw [← exp_nat_mul, ← exp_add, show 2 * π * b⁻¹ * (x - I / 2 * (b + b⁻¹)) +
    n * (-(2 * π * I) / b ^ 2) = 2 * π * b⁻¹ * (x + -1 * (n + 1 / 2) * b⁻¹ * I) - π * I by
      field_simp; ring, exp_sub, exp_pi_mul_I, div_neg, div_one, sub_neg_eq_add]

/-- For `Im b² > 0` the quantum dilogarithm is the quotient of two infinite products. -/
theorem faddeevPhiC_eq_tprod_div {x : ℂ} (hb : 0 < b.re) (hb' : 0 < (b ^ 2).im)
    (hx : ∏' n : ℕ, (1 - exp (2 * π * b⁻¹ * (x - I / 2 * (b + b⁻¹))) *
      exp (-(2 * π * I) / b ^ 2) ^ n) ≠ 0) :
    faddeevPhiC b x =
      (∏' n : ℕ, (1 - exp (2 * π * b * (x + I / 2 * (b + b⁻¹))) * exp (2 * π * I * b ^ 2) ^ n)) /
        ∏' n : ℕ, (1 - exp (2 * π * b⁻¹ * (x - I / 2 * (b + b⁻¹))) *
          exp (-(2 * π * I) / b ^ 2) ^ n) := by
  have h0 : b ≠ 0 := ne_zero_of_re_pos hb
  have him : 0 < b.im := by
    rw [sq, mul_im, mul_comm b.im, ← two_mul] at hb'
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hb' two_pos.le) hb.le
  rw [tprod_denominator h0] at hx ⊢
  rw [tprod_numerator h0, faddeevPhiC_eq_div hb him hx]

end FurtherNotions
