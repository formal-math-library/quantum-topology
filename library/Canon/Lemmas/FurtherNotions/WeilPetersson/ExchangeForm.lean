/-
The Weil–Petersson form is a multiple of the exchange two-form of lambda lengths.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.LambdaForm
import Canon.Lemmas.Teichmuller.LambdaTwoForm
import Canon.FurtherNotions.WeilPetersson.Form
import Canon.Teichmuller.LambdaLength

/-!
# The Weil–Petersson form and the exchange two-form

## Main results

* `FurtherNotions.WeilPetersson.isForm_of_forget`: the form in lambda lengths.
* `FurtherNotions.WeilPetersson.isForm_chart`: the form in the chart of lambda lengths.
* `FurtherNotions.WeilPetersson.isForm_lambdaTwoForm`: it is four times the exchange two-form.
-/

namespace FurtherNotions.WeilPetersson

open Teichmuller Teichmuller.Penner

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar} {g₀ k₀ : ℕ}
  {F K : Type*} [Fintype F] [Fintype K] {X : (K → ℝ) → FiniteAreaSpace S} {y : K → ℝ}

/-- **The Weil–Petersson form in lambda lengths** with a common factor `s`. -/
theorem isForm_of_forget (hS : Surface.IsPuncturedSurface j g₀ k₀)
    (T : Surface.IdealTriangulation S F K) {s : ℝ} (hs : 0 < s)
    (hX : ∀ x : DecoratedSpace j,
      X (fun e => s * Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) = x.forget)
    (hy : ∀ e, 0 < y e) :
    IsForm (FurtherTheory.positiveCharts T) X y fun v w => 4 * sideForm T.side (v / y) (w / y) :=
  ⟨FurtherTheory.isOrientedAtlas_positiveCharts hS T, exists_dual_of_forget hS T hs hX hy⟩

/-- **The Weil–Petersson form in the chart of lambda lengths** of the decorated space. -/
theorem isForm_chart (hS : Surface.IsPuncturedSurface j g₀ k₀)
    (T : Surface.IdealTriangulation S F K) {Ψ : OpenPartialHomeomorph (DecoratedSpace j) (K → ℝ)}
    (hs : Ψ.source = Set.univ) (hΨ : ∀ x e, Ψ x e = x.lambdaLength (T.edgeSet e))
    (x : DecoratedSpace j) :
    IsForm (FurtherTheory.positiveCharts T) (fun y => (Ψ.symm y).forget) (Ψ x) fun v w =>
      4 * sideForm T.side (v / Ψ x) (w / Ψ x) := by
  refine isForm_of_forget hS T (Real.sqrt_pos.2 two_pos) (fun z => ?_) fun e => ?_
  · exact congrArg DecoratedSpace.forget ((congrArg Ψ.symm (funext fun e => (hΨ z e).symm)).trans
      (Ψ.left_inv (hs ▸ Set.mem_univ z)))
  · rw [hΨ]
    exact mul_pos (Real.sqrt_pos.2 two_pos) (Real.exp_pos _)

/-- **The Weil–Petersson form is four times the exchange two-form** of lambda lengths with a common
factor `s`. -/
theorem isForm_lambdaTwoForm [DecidableEq K] (hS : Surface.IsPuncturedSurface j g₀ k₀)
    (T : Surface.IdealTriangulation S F K) {s : ℝ} (hs : 0 < s)
    (hX : ∀ x : DecoratedSpace j,
      X (fun e => s * Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) = x.forget)
    (hy : ∀ e, 0 < y e) :
    IsForm (FurtherTheory.positiveCharts T) X y fun v w => 4 * lambdaTwoForm T y v w := by
  have e : lambdaTwoForm T y = fun v w => sideForm T.side (v / y) (w / y) :=
    funext fun v => funext fun w => lambdaTwoForm_eq_sum_side_wedges T y v w
  exact e ▸ isForm_of_forget hS T hs hX hy

end FurtherNotions.WeilPetersson
