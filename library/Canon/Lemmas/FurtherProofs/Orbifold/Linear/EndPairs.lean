/-
The bundles of the deformation operator on the cylindrical ends of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Extended
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndBundle

/-!
# The bundles of the deformation operator on cylindrical ends

Over the cylinder of a three-dimensional orbifold the one-forms with imaginary values, and the
values of the deformation operator, are pairs of a function and of a one-form over the slices.  So
both bundles come from the slices on the ends of a four-dimensional orbifold.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isParallel_imaginaryPair`,
  `FurtherProofs.Orbifold.QuaternionBundle.isParallel_imaginaryPair_values`: cylinders.
* `FurtherProofs.Orbifold.QuaternionBundle.End.isSliceBundle_imaginaryForms`,
  `FurtherProofs.Orbifold.QuaternionBundle.End.isSliceBundle_imaginaryValues`: ends.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open InstantonKnot (imaginaryPair)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

section Cylinder

variable [I.Boundaryless] {T : MetricFrame I X 3} (F : QuaternionBundle T)

/-- One-forms with imaginary values on a cylinder are pairs over the slices. -/
theorem isParallel_imaginaryPair : IsParallel F.cylinder.imaginaryForms F.imaginaryPairs.cylinder
    imaginaryPair.toLinearEquiv.toLinearMap :=
  F.onCover.isParallel_imaginaryPair

/-- So are the values of the deformation operator. -/
theorem isParallel_imaginaryPair_values : IsParallel F.cylinder.imaginaryValues
    F.imaginaryPairs.cylinder imaginaryPair.toLinearEquiv.toLinearMap :=
  F.onCover.isParallel_imaginaryPair_values

end Cylinder

variable {T : MetricFrame I X 4} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {F : QuaternionBundle T}

/-- **The one-forms on an end** are pairs over the slices. -/
theorem End.isSliceBundle_imaginaryForms (e : F.End J) :
    e.toEnd.IsSliceBundle F.imaginaryForms e.bundle.imaginaryPairs imaginaryPair :=
  ⟨e.bundle.cylinder.imaginaryForms, e.isIdentification.forms.restrict _ _,
    e.bundle.isParallel_imaginaryPair⟩

/-- **The values of the deformation operator on an end** are pairs over the slices. -/
theorem End.isSliceBundle_imaginaryValues (e : F.End J) :
    e.toEnd.IsSliceBundle F.imaginaryValues e.bundle.imaginaryPairs imaginaryPair :=
  ⟨e.bundle.cylinder.imaginaryValues, e.isIdentification.values.restrict _ _,
    e.bundle.isParallel_imaginaryPair_values⟩

end FurtherProofs.Orbifold.QuaternionBundle
