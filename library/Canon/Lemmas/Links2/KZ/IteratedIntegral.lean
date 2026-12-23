/-
The derivative of an iterated integral in its upper end.
-/
import Canon.KZ.Holonomy
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The differential equation of the series of iterated integrals

For continuous functions an iterated integral has a derivative in its upper end, and the series of
the iterated integrals with later times on the left solves the linear equation of its form.

## Main results

* `Published2.KZ.hasDerivAt_iteratedIntegral`: the derivative of an iterated integral.
* `Published2.KZ.hasDerivAt_unop_seriesTerm`: the derivative of a term of the series.
-/

namespace Published2.KZ

/-- An iterated integral of continuous functions is continuous in its upper end. -/
theorem continuous_iteratedIntegral (a : ℝ) : ∀ (k : ℕ) {f : Fin k → ℝ → ℂ}
    (_ : ∀ i, Continuous (f i)), Continuous (_root_.KZ.iteratedIntegral k f a)
  | 0, _, _ => continuous_const
  | k + 1, _, hf => intervalIntegral.continuous_primitive (fun _ _ =>
      ((continuous_iteratedIntegral a k fun i => hf i.castSucc).mul
        (hf (Fin.last k))).intervalIntegrable _ _) a

/-- The derivative of an iterated integral in its upper end is the iterated integral of all the
functions but the last, times the last function. -/
theorem hasDerivAt_iteratedIntegral {k : ℕ} {f : Fin (k + 1) → ℝ → ℂ} (hf : ∀ i, Continuous (f i))
    (a t : ℝ) : HasDerivAt (_root_.KZ.iteratedIntegral (k + 1) f a)
      (_root_.KZ.iteratedIntegral k (Fin.init f) a t * f (Fin.last k) t) t := by
  have h : Continuous fun s => _root_.KZ.iteratedIntegral k (Fin.init f) a s * f (Fin.last k) s :=
    (continuous_iteratedIntegral a k fun i => hf i.castSucc).mul (hf (Fin.last k))
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

variable {P : Type*} [Fintype P] {A : Type*} [Ring A] [Algebra ℂ A]

/-- The terms of the series with later times on the left: the products are taken in the reverse
order of the times. -/
theorem unop_seriesTerm (f : P → ℝ → ℂ) (T : P → A) (a t : ℝ) (k : ℕ) :
    (_root_.KZ.seriesTerm f (fun p => MulOpposite.op (T p)) a t k).unop =
      ∑ w : Fin k → P, _root_.KZ.iteratedIntegral k (fun i => f (w i)) a t •
        ((List.ofFn fun i => T (w i)).reverse).prod := by
  simp only [_root_.KZ.seriesTerm, Finset.unop_sum, MulOpposite.unop_smul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [MulOpposite.unop_list_prod, List.map_ofFn]
  rfl

/-- The derivative of a term of the series with later times on the left is the form times the
preceding term, read through a linear functional. -/
theorem hasDerivAt_unop_seriesTerm {f : P → ℝ → ℂ} (hf : ∀ p, Continuous (f p)) (T : P → A)
    (a t : ℝ) (k : ℕ) (φ : Module.Dual ℂ A) :
    HasDerivAt (fun s => φ (_root_.KZ.seriesTerm f (fun p => MulOpposite.op (T p)) a s (k + 1)).unop)
      (φ ((∑ p, f p t • T p) *
        (_root_.KZ.seriesTerm f (fun p => MulOpposite.op (T p)) a t k).unop)) t := by
  have h1 : (fun s => φ (_root_.KZ.seriesTerm f (fun p => MulOpposite.op (T p)) a s (k + 1)).unop) =
      fun s => ∑ w : Fin (k + 1) → P, _root_.KZ.iteratedIntegral (k + 1) (fun i => f (w i)) a s *
        φ ((List.ofFn fun i => T (w i)).reverse).prod := by
    funext s
    simp [unop_seriesTerm]
  have h2 : φ ((∑ p, f p t • T p) *
      (_root_.KZ.seriesTerm f (fun p => MulOpposite.op (T p)) a t k).unop) =
      ∑ w : Fin (k + 1) → P, _root_.KZ.iteratedIntegral k (Fin.init fun i => f (w i)) a t *
        f (w (Fin.last k)) t * φ ((List.ofFn fun i => T (w i)).reverse).prod := by
    rw [unop_seriesTerm, Finset.sum_mul_sum, map_sum,
      ← Equiv.sum_comp (Fin.snocEquiv fun _ => P), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e1 : (Fin.snocEquiv fun _ => P) (p, w) = Fin.snoc w p := rfl
    rw [e1, List.ofFn_succ', List.concat_eq_append, List.reverse_append]
    simp [Fin.init_def]
    ring
  rw [h1, h2]
  exact HasDerivAt.fun_sum fun w _ =>
    (hasDerivAt_iteratedIntegral (f := fun i => f (w i)) (fun i => hf (w i)) a t).mul_const _

end Published2.KZ
