/-
One-forms with imaginary values over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Restrict

/-!
# One-forms with imaginary values over orbifolds

The one-forms with imaginary values in a bundle of quaternion algebras are the sections of a bundle.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.imaginaryForms`: the bundle.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isParallel_toForm`,
  `FurtherProofs.Orbifold.QuaternionBundle.isParallel_imaginaryPart`: the inclusion in all
  one-forms and the projection to the imaginary part are parallel.
-/

open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open InstantonKnot (ImaginaryForm imaginaryPart toForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- The bundle of the one-forms with imaginary values. -/
def imaginaryForms (F : QuaternionBundle T) : MetricBundle T (ImaginaryForm n) :=
  MetricBundle.restrict F.isInvariant_imaginary.forms

variable {F : QuaternionBundle T}

/-- The inclusion of the one-forms with imaginary values is parallel. -/
theorem isParallel_toForm : IsParallel F.imaginaryForms F.forms (toForm (n := n)).toLinearMap :=
  MetricBundle.isParallel_subtype F.isInvariant_imaginary.forms

/-- The projection to the one-forms with imaginary values is parallel. -/
theorem isParallel_imaginaryPart :
    IsParallel F.forms F.imaginaryForms (imaginaryPart (n := n)).toLinearMap :=
  MetricBundle.isParallel_projection F.isInvariant_imaginary.forms

/-- **Smooth one-forms with imaginary values** are connections. -/
theorem isConnection_toForm {w : X → ImaginaryForm n} (hw : F.imaginaryForms.IsSmooth w) :
    F.IsConnection fun x => toForm (w x) :=
  ⟨isParallel_toForm.isSmooth hw, fun _ => InstantonKnot.re_toForm _⟩

/-- A connection as a section of the bundle of one-forms with imaginary values. -/
theorem IsConnection.isSmooth_imaginaryPart {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.IsConnection A) : F.imaginaryForms.IsSmooth fun x => imaginaryPart (A x) :=
  isParallel_imaginaryPart.isSmooth hA.1

end FurtherProofs.Orbifold.QuaternionBundle
