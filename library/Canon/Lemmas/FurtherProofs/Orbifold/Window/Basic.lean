/-
Weights of short windows in time.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Windows in time

A perturbation of an equation over a cylinder acts in a short window of the time.  Its weight is
positive in the window, symmetric, and takes each value at most twice.

## Main definition

* `FurtherProofs.Orbifold.IsWindow L b`: the weight `b` of a window of the length `L`.

## Main result

* `FurtherProofs.Orbifold.exists_isWindow`: weights exist.
-/

open Filter Set Polynomial
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.Orbifold

/-- The function `b` is positive between the times `0` and `L`, takes each value there at symmetric
times only, and is zero elsewhere.  Its logarithmic derivative solves the equation `2 f'' = f f'` on
no interval in the window. -/
structure IsWindow (L : ℝ) (b : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ b
  pos (t : ℝ) : t ∈ Ioo 0 L → 0 < b t
  eq_zero (t : ℝ) : t ∉ Ioo 0 L → b t = 0
  eq_iff (s t : ℝ) : s ∈ Ioo 0 L → t ∈ Ioo 0 L → (b s = b t ↔ s = t ∨ s + t = L)
  frequently_ne (t : ℝ) : t ∈ Ioo 0 L → ∃ᶠ s in 𝓝 t,
    2 * deriv (deriv (logDeriv b)) s ≠ logDeriv b s * deriv (logDeriv b) s

variable {L t : ℝ}

/-- The argument of the weight is positive in the window. -/
private theorem mul_sub_pos (ht : t ∈ Ioo 0 L) : 0 < t * (L - t) := mul_pos ht.1 (sub_pos.2 ht.2)

/-- The derivative of the argument of the weight. -/
private theorem hasDerivAt_mul_sub (L t : ℝ) :
    HasDerivAt (fun t => t * (L - t)) (L - 2 * t) t := by
  refine ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub L)).congr_deriv ?_
  simp
  ring

/-- The logarithmic derivative of the weight. -/
private theorem logDeriv_weight (ht : t ∈ Ioo 0 L) :
    logDeriv (fun t => expNegInvGlue (t * (L - t))) t = (L - 2 * t) / (t * (L - t)) ^ 2 := by
  have h1 := mul_sub_pos ht
  have h2 := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (t * (L - t))
  simp only [eval_one, one_mul, derivative_one, sub_zero, mul_one, eval_pow, eval_X] at h2
  have h3 : HasDerivAt (fun t => expNegInvGlue (t * (L - t))) _ t :=
    HasDerivAt.comp (h₂ := expNegInvGlue) t h2 (hasDerivAt_mul_sub L t)
  rw [logDeriv_apply, h3.deriv]
  have h4 := (expNegInvGlue.pos_of_pos h1).ne'
  field_simp

/-- The derivative of the logarithmic derivative. -/
private theorem deriv_logDeriv_weight (ht : t ∈ Ioo 0 L) :
    deriv (logDeriv fun t => expNegInvGlue (t * (L - t))) t =
      6 / (t * (L - t)) ^ 2 - 2 * L ^ 2 / (t * (L - t)) ^ 3 := by
  have h1 := (mul_sub_pos ht).ne'
  have h2 : HasDerivAt (fun t => (L - 2 * t) / (t * (L - t)) ^ 2) _ t :=
    (((hasDerivAt_id t).const_mul 2).const_sub L).div ((hasDerivAt_mul_sub L t).fun_pow 2)
      (pow_ne_zero 2 h1)
  refine ((h2.congr_of_eventuallyEq ?_).deriv).trans ?_
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using logDeriv_weight hs
  · have h3 := left_ne_zero_of_mul h1
    have h4 := right_ne_zero_of_mul h1
    simp only [id]
    field_simp
    ring

/-- The second derivative of the logarithmic derivative. -/
private theorem deriv_deriv_logDeriv_weight (ht : t ∈ Ioo 0 L) :
    deriv (deriv (logDeriv fun t => expNegInvGlue (t * (L - t)))) t =
      (L - 2 * t) * (-12 / (t * (L - t)) ^ 3 + 6 * L ^ 2 / (t * (L - t)) ^ 4) := by
  have h1 := (mul_sub_pos ht).ne'
  have h2 : HasDerivAt (fun t => 6 / (t * (L - t)) ^ 2 - 2 * L ^ 2 / (t * (L - t)) ^ 3) _ t :=
    ((hasDerivAt_const t (6 : ℝ)).div ((hasDerivAt_mul_sub L t).fun_pow 2) (pow_ne_zero 2 h1)).sub
      ((hasDerivAt_const t (2 * L ^ 2)).div ((hasDerivAt_mul_sub L t).fun_pow 3) (pow_ne_zero 3 h1))
  refine ((h2.congr_of_eventuallyEq ?_).deriv).trans ?_
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using deriv_logDeriv_weight hs
  · have h3 := left_ne_zero_of_mul h1
    have h4 := right_ne_zero_of_mul h1
    field_simp
    ring

/-- **Windows of any length** have weights. -/
theorem exists_isWindow (hL : 0 < L) : ∃ b, IsWindow L b := by
  refine ⟨fun t => expNegInvGlue (t * (L - t)), ⟨?_,
    fun t ht => expNegInvGlue.pos_of_pos (mul_sub_pos ht),
    fun t ht => expNegInvGlue.zero_of_nonpos ?_, fun s t hs ht => ?_, fun t ht => ?_⟩⟩
  · exact expNegInvGlue.contDiff.comp (contDiff_id.mul (contDiff_const.sub contDiff_id))
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    rcases ht with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg h (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · have h1 : s * (L - s) = t * (L - t) ↔ s = t ∨ s + t = L := by
      have h2 : s * (L - s) - t * (L - t) = (s - t) * (L - (s + t)) := by ring
      rw [← sub_eq_zero, h2, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := L)]
    rw [← h1]
    simp only [expNegInvGlue, if_neg (mul_sub_pos hs).not_ge, if_neg (mul_sub_pos ht).not_ge,
      Real.exp_eq_exp, neg_inj, inv_inj]
  · set P : ℝ[X] := (C L - 2 * X) * (-24 * (X * (C L - X)) ^ 2 +
      C (12 * L ^ 2 - 6) * (X * (C L - X)) + C (2 * L ^ 2))
    have hP : P ≠ 0 := fun h => by
      have h1 := congrArg (eval 0) h
      simp [P, hL.ne'] at h1
    have h1 : ∀ᶠ s in 𝓝[≠] t, s ∈ Ioo 0 L ∧ s ∉ P.roots.toFinset :=
      (eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds ht.1 ht.2)).and
        (nhdsNE_le_cofinite t P.roots.toFinset.eventually_cofinite_notMem)
    refine (h1.frequently.filter_mono nhdsWithin_le_nhds).mono fun s ⟨hs, hs'⟩ h2 =>
      hs' (Multiset.mem_toFinset.2 ((mem_roots hP).2 ?_))
    have h3 := (mul_sub_pos hs).ne'
    rw [logDeriv_weight hs, deriv_logDeriv_weight hs, deriv_deriv_logDeriv_weight hs,
      ← sub_eq_zero] at h2
    have h4 : eval s P = (s * (L - s)) ^ 5 * 0 := by
      rw [← h2]
      have h4 := left_ne_zero_of_mul h3
      have h5 := right_ne_zero_of_mul h3
      simp only [P, eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_neg, eval_ofNat]
      field_simp
      ring
    rwa [mul_zero] at h4

end FurtherProofs.Orbifold
