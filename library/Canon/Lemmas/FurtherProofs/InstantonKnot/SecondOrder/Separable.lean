/-
Separability of spaces of sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Separability of spaces of sections

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.secondCountableTopology_secondJets`: the space of
  sections of class `L²_2` is separable.
-/

open scoped Manifold ContDiff
open Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] [BoundarylessManifold I M]

/-- The space of square integrable sections and derivatives is separable. -/
theorem secondCountableTopology_jetSpace : SecondCountableTopology (JetSpace T V) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp V 2 T.volume)
    (Lp (PiLp 2 fun _ : Fin n => V) 2 T.volume)).toHomeomorph.secondCountableTopology

/-- **The space of sections of class `L²_2` is separable.** -/
theorem secondCountableTopology_secondJets (F : MetricBundle T V) :
    SecondCountableTopology F.secondJets := by
  have h1 := secondCountableTopology_jetSpace (T := T) (V := V)
  have h2 := secondCountableTopology_jetSpace (T := T) (V := PiLp 2 fun _ : Fin n => V)
  have h3 : SecondCountableTopology (SecondJetSpace T V) := (WithLp.prodContinuousLinearEquiv 2 ℝ
    (JetSpace T V) (JetSpace T (PiLp 2 fun _ : Fin n => V))).toHomeomorph.secondCountableTopology
  exact TopologicalSpace.Subtype.secondCountableTopology _

end FurtherProofs.InstantonKnot.MetricBundle
