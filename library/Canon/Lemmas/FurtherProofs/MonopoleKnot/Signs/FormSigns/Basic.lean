/-
Definitions and first lemmas: signs of operators on one-forms.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PathEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PartSymbols

/-!
# Signs of operators on one-forms: definitions and first lemmas

## Main definitions

* `FurtherProofs.MonopoleKnot.FormSigns T`: classes of operators on one-forms, with signs.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear
  NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {L : Type*} [TopologicalSpace L] [ChartedSpace H'' L]
  [IsManifold I'' ∞ L] [MeasurableSpace L] [BorelSpace L]

/-- **Classes of operators on one-forms**, with signs, for all metrics. -/
structure FormSigns (T : MetricFrame I M 4) where
  /-- The operators for a metric. -/
  operators : T.Metric → Set ((trivial T ℝ).forms.jets →L[ℝ]
    Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume)
  /-- Their signs. -/
  sign : T.Metric → BorderFunction (trivial T ℝ).forms.jets
    (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume)
  orientsMoving : OrientsMoving formOperator operators sign

end FurtherProofs.MonopoleKnot
