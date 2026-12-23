/-
Entire functions that are rational in an exponential are Laurent polynomials in it.
-/
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Laurent polynomials in an exponential

An entire function whose product with a polynomial in `exp (κ s)` is a polynomial in `exp (κ s)`
is a Laurent polynomial in `exp (κ s)`: the roots of the first polynomial other than `0` are values
of the exponential, hence roots of the second.

## Main results

* `Complex.exists_laurent_of_eval_mul_eq`: the Laurent polynomial.
-/

noncomputable section

open Polynomial Filter Topology

namespace Complex

/-- An entire function that vanishes where the exponential does not take a given value vanishes. -/
theorem eq_zero_of_exp_sub_mul_eq_zero {h : ℂ → ℂ} (hh : Differentiable ℂ h) {κ : ℂ} (hκ : κ ≠ 0)
    (r : ℂ) (h0 : ∀ s, (exp (κ * s) - r) * h s = 0) (s : ℂ) : h s = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, exp (κ * t) ≠ r := by
    by_contra! hall
    have h1 := hall 0
    have h2 := hall (κ⁻¹ * log 2)
    rw [mul_zero, exp_zero] at h1
    rw [← mul_assoc, mul_inv_cancel₀ hκ, one_mul, exp_log two_ne_zero, ← h1] at h2
    norm_num at h2
  have hev : h =ᶠ[𝓝 t] 0 := by
    have hc : Continuous fun z : ℂ => exp (κ * z) :=
      Complex.continuous_exp.comp (continuous_const_mul κ)
    filter_upwards [(hc.tendsto t).eventually (isOpen_ne.mem_nhds ht)] with z hz
    exact (mul_eq_zero.1 (h0 z)).resolve_left (sub_ne_zero.2 hz)
  exact congrFun ((hh.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    analyticOnNhd_const hev) s

/-- An entire function whose product with a nonzero polynomial in `exp (κ s)` is a polynomial in
`exp (κ s)` is a Laurent polynomial in it. -/
theorem exists_laurent_of_eval_mul_eq {κ : ℂ} (hκ : κ ≠ 0) {q : ℂ[X]} (hq : q ≠ 0) (p : ℂ[X])
    {d : ℂ → ℂ} (hd : Differentiable ℂ d)
    (h : ∀ s, q.eval (exp (κ * s)) * d s = p.eval (exp (κ * s))) :
    ∃ c : ℤ →₀ ℂ, ∀ s, d s = c.sum fun n v => v * exp (n * (κ * s)) := by
  obtain ⟨m, hm⟩ : ∃ m, q.natDegree = m := ⟨_, rfl⟩
  induction m generalizing q p d with
  | zero =>
    obtain ⟨a, rfl⟩ := natDegree_eq_zero.1 hm
    have ha : a ≠ 0 := fun e => hq (by simp [e])
    refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), Finsupp.single (i : ℤ) (a⁻¹ * p.coeff i),
      fun s => ?_⟩
    rw [← Finsupp.sum_finsetSum_index (by simp) (by intros; ring)]
    have := h s
    rw [eval_C, eval_eq_sum_range] at this
    rw [← mul_right_inj' ha, this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_single_index (zero_mul _), ← exp_nat_mul, ← mul_assoc a,
      mul_inv_cancel_left₀ ha, Int.cast_natCast]
  | succ m ih =>
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q
      ((natDegree_pos_iff_degree_pos.1 (by omega)).ne')
    obtain ⟨q1, rfl⟩ := dvd_iff_isRoot.2 hr
    have hq1 : q1 ≠ 0 := right_ne_zero_of_mul hq
    have hm1 : q1.natDegree = m := by
      rw [natDegree_mul (X_sub_C_ne_zero r) hq1, natDegree_X_sub_C] at hm
      omega
    rcases eq_or_ne r 0 with rfl | hr0
    · obtain ⟨c, hc⟩ := ih hq1 p (d := fun s => exp (κ * s) * d s)
        ((differentiable_id.const_mul κ).cexp.mul hd) (fun s => by
          rw [← h s, eval_mul, eval_sub, eval_X, eval_C, sub_zero]
          ring) hm1
      refine ⟨c.mapDomain (· - 1), fun s => ?_⟩
      rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
      rw [← mul_right_inj' (exp_ne_zero (κ * s)), hc s, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun n _ => ?_
      rw [mul_left_comm (exp (κ * s)), ← exp_add]
      congr 2
      push_cast
      ring
    · obtain ⟨p1, rfl⟩ : X - C r ∣ p := by
        refine dvd_iff_isRoot.2 ?_
        have hs := h (κ⁻¹ * log r)
        rw [← mul_assoc, mul_inv_cancel₀ hκ, one_mul, exp_log hr0, eval_mul, eval_sub, eval_X,
          eval_C, sub_self, zero_mul, zero_mul] at hs
        exact hs.symm
      refine ih hq1 p1 hd (fun s => ?_) hm1
      refine sub_eq_zero.1 (eq_zero_of_exp_sub_mul_eq_zero
        (h := fun s => q1.eval (exp (κ * s)) * d s - p1.eval (exp (κ * s))) ?_ hκ r (fun t => ?_) s)
      · exact ((q1.differentiable.comp (differentiable_id.const_mul κ).cexp).mul hd).sub
          (p1.differentiable.comp (differentiable_id.const_mul κ).cexp)
      · have ht := h t
        simp only [eval_mul, eval_sub, eval_X, eval_C] at ht
        linear_combination ht

end Complex
