/-
Smooth fields of linear maps between the fibres of metric bundles over orbifolds are measurable.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Field
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Basic

/-!
# Fields of linear maps over orbifolds are measurable

A field of linear maps between the fibres of two metric bundles over an orbifold which carries
smooth sections on the manifold to smooth sections is measurable.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.stronglyMeasurable_field`: measurability.
-/

open scoped Manifold ContDiff
open MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {Y : X → V →L[ℝ] W}

/-- **Fields of linear maps are measurable** if they carry smooth sections on the manifold to smooth
sections. -/
theorem stronglyMeasurable_field
    (hY : ∀ u, F.cover.IsSmooth u → F'.cover.IsSmooth fun y => Y (proj y) (u y)) :
    StronglyMeasurable Y := by
  have h1 : (Y ∘ proj) ∘ (lift : X → Cover I X) = Y := funext fun x => congrArg Y (proj_lift x)
  exact h1 ▸ (InstantonKnot.MetricBundle.stronglyMeasurable_field hY).comp_measurable
    measurable_lift

end FurtherProofs.Orbifold.MetricBundle
