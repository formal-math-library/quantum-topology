/-
Sections of class `L²_2` are determined by their classes `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets

/-!
# Sections of class `L²_2` among those of class `L²_1`

The covariant derivative of a section of class `L²_1` is determined by the section.  So a section of
class `L²_2` is determined by its class `L²_1`.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.injective_toJet`
-/

open Function
open scoped ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A section of class `L²_2` is determined by its class `L²_1`. -/
theorem MetricBundle.injective_toJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [T2Space M] {n : ℕ} {T : MetricFrame I M n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) :
    Injective F.toJet := fun J K h => by
  have h1 : F.gradientJet J = F.gradientJet K := F.forms.injective_jetValue <| by
    rw [jetValue_gradientJet, jetValue_gradientJet, h]
  exact Subtype.ext ((WithLp.equiv 2 _).injective (Prod.ext (congrArg Subtype.val h)
    (congrArg Subtype.val h1)))

end FurtherProofs.InstantonKnot
