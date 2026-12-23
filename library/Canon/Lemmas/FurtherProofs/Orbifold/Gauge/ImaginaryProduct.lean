/-
The product of self-dual two-forms with imaginary one-forms over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryProduct
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Values

/-!
# The product of self-dual two-forms with imaginary one-forms over orbifolds

The self-dual two-forms of an oriented Riemannian orbifold of dimension four act on the one-forms
with imaginary values in a bundle of quaternion algebras.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.isParallelPairing_imaginaryProduct`
-/

namespace FurtherProofs.Orbifold.QuaternionBundle

open InstantonKnot (imaginaryProduct)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 4}

/-- **The product with imaginary one-forms is parallel.** -/
theorem isParallelPairing_imaginaryProduct (F : QuaternionBundle T) :
    IsParallelPairing (MetricBundle.trivial T ℝ).values F.imaginaryForms F.imaginaryForms
      imaginaryProduct :=
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  F.onCover.isParallelPairing_imaginaryProduct

end FurtherProofs.Orbifold.QuaternionBundle
