/-
The product of self-dual two-forms with one-forms over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormProduct
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Values

/-!
# The product of self-dual two-forms with one-forms over orbifolds

On an oriented Riemannian orbifold of dimension four the self-dual two-forms act on the one-forms as
the imaginary quaternions act on the quaternions.  This product is parallel.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.isParallelPairing_formProduct`
-/

namespace FurtherProofs.Orbifold.MetricBundle

open InstantonKnot (formProduct)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 4} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The product with one-forms is parallel.** -/
theorem isParallelPairing_formProduct (F : MetricBundle T V) :
    IsParallelPairing (trivial T ℝ).values F.forms F.forms (formProduct V) :=
  F.cover.isParallelPairing_formProduct

end FurtherProofs.Orbifold.MetricBundle
