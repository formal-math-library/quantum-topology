/-
First lemmas: the deformation operator.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol

/-!
# The deformation operator: first lemmas

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isParallelSymbol_valueSymbol`: its symbol is parallel.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear
  NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {x : M}

/-- **The symbol of the deformation operator is parallel.** -/
theorem MetricBundle.isParallelSymbol_valueSymbol {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) :
    IsParallelSymbol F.forms F.values (valueSymbol V) where
  turn {k x} _ i p := F.values_turn_valueSymbol k x i p
  form {k x} _ i j p := by
    rw [F.values_form_valueSymbol, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [T.connection_swap k i j, neg_smul]

end FurtherProofs.InstantonKnot
