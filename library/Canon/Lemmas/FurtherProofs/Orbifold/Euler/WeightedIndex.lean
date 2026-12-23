/-
The values of the deformation operator on the ends of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndBundle

/-!
# The values of the deformation operator on an end

The operator `(d*, d⁺)` on the one-forms of a four-orbifold takes its values in pairs of a function
and a self-dual two-form.  On a cylindrical end these are pairs of a function and a one-form over
the slices.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.End.isIdentification_trivial`: trivial bundles on an end.
* `FurtherProofs.Orbifold.MetricFrame.End.isSliceBundle_values`: the values on an end.
-/

open scoped Manifold
open FurtherProofs.InstantonKnot (consForm)
open FurtherProofs.Orbifold.MetricBundle (trivial)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {T : MetricFrame I M 4}

/-- The trivial bundles over the cylinder and over the orbifold correspond. -/
theorem MetricFrame.End.isIdentification_trivial (e : T.End J) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] :
    (trivial e.frame V).cylinder.IsIdentification (trivial T V) e.map :=
  MetricBundle.cylinder_trivial (T := e.frame) (V := V) ▸ e.isIdentification.trivial

/-- **The values of the deformation operator on an end** are pairs over the slices. -/
theorem MetricFrame.End.isSliceBundle_values [J.Boundaryless] (e : T.End J) {F : MetricBundle T V}
    {F₁ : MetricBundle e.frame V} (h : F₁.cylinder.IsIdentification F e.map) :
    e.IsSliceBundle F.values (F₁.prod F₁.forms) (consForm 3 V).symm :=
  ⟨F₁.cylinder.values, h.values, F₁.cylinder_values ▸ F₁.isParallel_consForm.symm⟩

end FurtherProofs.Orbifold
