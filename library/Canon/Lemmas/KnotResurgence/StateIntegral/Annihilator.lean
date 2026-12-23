/-
The q-difference equations of the state integral of the figure-eight knot.
-/
import Canon.Lemmas.Supplements.KnotResurgence.FigureEightOperator
import Canon.Lemmas.Supplements.KnotResurgence.FigureEightRecursion
import Canon.Lemmas.KnotResurgence.StateIntegral.FigureEightValue

/-!
# The q-difference equations of the state integral of the figure-eight knot

On the line of the parameters `(l, 0)` and `(m, 0)` the state integral of the figure-eight knot
satisfies the equation of Garoufalidis, Gu and Mariño, and all its linear q-difference equations
follow from this one.

## Main results

* `NeumannZagierDatum.FigureEight.mem_qDifferenceSolutions_iff`
-/

open Complex

open Supplements.FigureEight (descendants_eq_zero recurrence_pairValue
  sum_eq_zero_of_descendants)

open FurtherTheorems.StateIntegral.FigureEight (HasMatrices pair)

open scoped Real

namespace NeumannZagierDatum.FigureEight

variable {D : NeumannZagierDatum Bool} {K : Type*} [Field K] {q : K}

theorem smul_pair (l : ℤ) : l • pair 1 0 = pair l 0 := by
  funext i
  cases i <;> simp [pair]

/-- **The q-difference equations of the state integral of the figure-eight knot** all follow from
that of Garoufalidis, Gu and Mariño. -/
theorem mem_qDifferenceSolutions_iff (hD : HasMatrices D) (hq : q ≠ 0) {y : ℤ → K} :
    y ∈ D.qDifferenceSolutions (pair 1 0) q ↔
      ∀ k, y (k + 1) - (2 - q ^ k) * y k + y (k - 1) = 0 := by
  have hq' (τ : ℂ) : Function.Periodic.qParam 1 τ = exp (2 * π * I * τ) := by
    simp [Function.Periodic.qParam]
  refine ⟨fun hy k => ?_, fun hy n c k j s h l => sum_eq_zero_of_descendants (fun z hz hz' =>
    descendants_eq_zero (fun b hb hb' m => ?_) hz hz') hq hy⟩
  · have := hy 4 ![1, -2, 1, 1] 0 ![0, 0, 1, 0] ![1, 0, 0, -1] (fun τ b l m v hb hv => ?_) k
    · simp [Fin.sum_univ_succ, ← sub_eq_add_neg] at this
      linear_combination this
    · have hb' : 0 < (b ^ 2).im := by
        rw [pow_two, hb]
        exact τ.im_pos
      have hv (i : Fin 4) := ((hasReducedValue_pair_iff hD hb').1 (by
        simpa only [smul_pair] using hv i)).2
      simp only [hq', ← hb, ← pow_two, hv]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Pi.zero_apply, zpow_zero, zero_add, zero_mul, one_mul, add_zero, ← sub_eq_add_neg]
      linear_combination recurrence_pairValue hb' l m
  · have := h ⟨b ^ 2, hb'⟩ b l m (fun i => Supplements.FigureEight.pairValue b (l + s i) m)
      (pow_two b).symm fun i => by
        simpa only [smul_pair] using (hasReducedValue_pair_iff hD hb').2 ⟨hb, rfl⟩
    simpa only [hq'] using this

end NeumannZagierDatum.FigureEight
