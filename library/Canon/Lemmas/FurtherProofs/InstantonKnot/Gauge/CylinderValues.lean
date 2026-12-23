/-
The values of the deformation operator on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues.Basic

/-!
# The operator of the divergence and the self-dual part

The operator `(d*, d⁺)` carries a one-form on a four-manifold to a pair of a section and a self-dual
form.  On a cylinder such pairs are one-forms again, by contraction with the direction of the line.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.sum_valueSymbol_deriv_zero`,
  `FurtherProofs.InstantonKnot.MetricBundle.sum_valueSymbol_deriv_succ`: the operator in terms of
  the divergence and the exterior derivative.
* `FurtherProofs.InstantonKnot.adjoint_valueSymbol_succ`: the adjoint of its symbol.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The equation `(d*, d⁺) a = 0`, solved for the derivative in the first direction. -/
theorem sum_valueSymbol_eq_zero_iff {c : Fin 4 → PiLp 2 fun _ : Fin 4 => V} :
    ∑ k, valueSymbol V k (c k) = 0 ↔
      c 0 = (-1 : ℝ) • ∑ i : Fin 3, valueSymbol V i.succ (c i.succ) := by
  rw [Fin.sum_univ_succ, valueSymbol_zero, neg_one_smul, ← add_eq_zero_iff_eq_neg]
  rfl

variable [FiniteDimensional ℝ V]

/-- **The symbol is skew** in the directions of the slices. -/
theorem adjoint_valueSymbol_succ (i : Fin 3) :
    ContinuousLinearMap.adjoint (valueSymbol V i.succ) = -valueSymbol V i.succ := by
  refine ContinuousLinearMap.ext fun p => ext_inner_right ℝ fun q => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
  simp only [PiLp.inner_apply, Fin.sum_univ_four, valueSymbol_apply]
  fin_cases i <;> simp [symbolMatrix] <;> ring

/-- The adjoint equation, solved for the derivative in the first direction. -/
theorem sum_adjoint_valueSymbol_eq_zero_iff {c : Fin 4 → PiLp 2 fun _ : Fin 4 => V} :
    ∑ k, ContinuousLinearMap.adjoint (valueSymbol V k) (c k) = 0 ↔
      c 0 = (1 : ℝ) • ∑ i : Fin 3, valueSymbol V i.succ (c i.succ) := by
  rw [Fin.sum_univ_succ, valueSymbol_zero, ContinuousLinearMap.adjoint_id, one_smul]
  simp [adjoint_valueSymbol_succ, ← sub_eq_add_neg, sub_eq_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace MetricBundle

section Operator

variable [CompleteSpace E] {T : MetricFrame I M 4} (F : MetricBundle T V)
  (a : M → PiLp 2 fun _ : Fin 4 => V) (x : M)

/-- The first part of the operator is the divergence. -/
theorem sum_valueSymbol_deriv_zero :
    (∑ k, valueSymbol V k (F.forms.deriv k a x)) 0 = F.divergence a x := by
  simp [valueSymbol_apply, symbolMatrix, Fin.sum_univ_four, divergence]

/-- The second part of the operator is the self-dual part of the exterior derivative. -/
theorem sum_valueSymbol_deriv_succ (i : Fin 3) :
    (∑ k, valueSymbol V k (F.forms.deriv k a x)) i.succ =
      F.extDeriv a 0 i.succ x + F.extDeriv a (i + 1).succ (i + 2).succ x := by
  fin_cases i <;> simp [valueSymbol_apply, symbolMatrix, Fin.sum_univ_four, extDeriv] <;> abel

end Operator

end MetricBundle

end FurtherProofs.InstantonKnot
