/-
First lemmas: the solutions on a cylinder.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Condition
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedForms

/-!
# The solutions on a cylinder: first lemmas
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Without values there is no condition. -/
theorem Theory.isCondition_of_subsingleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {V D : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] (𝒯 : Theory T V D) {Λ Φ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [Subsingleton Φ]
    (C : Λ → (M → V) → Φ) : 𝒯.IsCondition C := by
  convert 𝒯.isCondition_of_contDiff (f := fun _ : Λ => (0 : Φ)) contDiff_const using 1

end FurtherProofs.InstantonKnot
