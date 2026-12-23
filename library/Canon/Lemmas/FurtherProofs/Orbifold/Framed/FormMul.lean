/-
The quadratic part of the equation of anti-self-duality with gauge fixing over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.FormMul
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Values

/-!
# Products of one-forms over orbifolds

The product of one-forms with values in the pairs of a section and a self-dual two-form is parallel.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.isParallelPairing_formMul`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- **The product of one-forms is parallel.** -/
theorem QuaternionBundle.isParallelPairing_formMul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
    {T : MetricFrame I X 4} (F : QuaternionBundle T) :
    IsParallelPairing F.forms F.forms F.values InstantonKnot.formMul :=
  F.onCover.isParallelPairing_formMul

end FurtherProofs.Orbifold
