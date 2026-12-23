/-
One-forms with imaginary values.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Restrict

/-!
# One-forms with imaginary values

The differences of two connections are the sections of the bundle of one-forms with imaginary
values.  Its fibre is a type of its own, so that the search for instances on spaces of sections does
not look into it.

## Main definitions

* `FurtherProofs.InstantonKnot.ImaginaryForm n`: the one-forms with imaginary values at a point.
* `FurtherProofs.InstantonKnot.toForm`, `FurtherProofs.InstantonKnot.imaginaryPart`: the
  inclusion in all one-forms and the projection.
* `FurtherProofs.InstantonKnot.QuaternionBundle.imaginaryForms`: their bundle.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.isConnection_toForm`: smooth sections are
  connections.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {n : ℕ}

/-- The one-forms with imaginary values at a point of a manifold of dimension `n`. -/
def ImaginaryForm (n : ℕ) : Type := valuesIn n imaginary

instance : NormedAddCommGroup (ImaginaryForm n) :=
  inferInstanceAs (NormedAddCommGroup (valuesIn n imaginary))

instance : InnerProductSpace ℝ (ImaginaryForm n) :=
  inferInstanceAs (InnerProductSpace ℝ (valuesIn n imaginary))

instance : FiniteDimensional ℝ (ImaginaryForm n) :=
  inferInstanceAs (FiniteDimensional ℝ (valuesIn n imaginary))

/-- The inclusion in all one-forms. -/
def toForm : ImaginaryForm n →ₗᵢ[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  (valuesIn n imaginary).subtypeₗᵢ

@[simp]
theorem re_toForm (a : ImaginaryForm n) (i : Fin n) : (toForm a i).re = 0 := a.2 i

/-- The imaginary part of a one-form. -/
def imaginaryPart : (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] ImaginaryForm n :=
  (valuesIn n imaginary).orthogonalProjectionOnto

theorem toForm_imaginaryPart {a : PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : ∀ i, (a i).re = 0) :
    toForm (imaginaryPart a) = a :=
  congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨a, h⟩ : valuesIn n imaginary))

@[simp]
theorem imaginaryPart_toForm (a : ImaginaryForm n) : imaginaryPart (toForm a) = a :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := valuesIn n imaginary) a

theorem norm_imaginaryPart_le (a : PiLp 2 fun _ : Fin n => ℍ[ℝ]) : ‖imaginaryPart a‖ ≤ ‖a‖ :=
  Submodule.norm_orthogonalProjectionOnto_apply_le _ a

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M n}

namespace QuaternionBundle

/-- The bundle of the one-forms with imaginary values. -/
def imaginaryForms (F : QuaternionBundle T) : MetricBundle T (ImaginaryForm n) :=
  MetricBundle.restrict F.isInvariant_imaginary.forms

variable {F : QuaternionBundle T} {w : M → ImaginaryForm n} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The inclusion of the one-forms with imaginary values is parallel. -/
theorem isParallel_toForm : IsParallel F.imaginaryForms F.forms (toForm (n := n)).toLinearMap :=
  MetricBundle.isParallel_subtype F.isInvariant_imaginary.forms

/-- The projection to the one-forms with imaginary values is parallel. -/
theorem isParallel_imaginaryPart :
    IsParallel F.forms F.imaginaryForms (imaginaryPart (n := n)).toLinearMap :=
  MetricBundle.isParallel_projection F.isInvariant_imaginary.forms

/-- **Smooth one-forms with imaginary values** are connections. -/
theorem isConnection_toForm (hw : F.imaginaryForms.IsSmooth w) :
    F.IsConnection fun x => toForm (w x) :=
  ⟨isParallel_toForm.isSmooth hw, fun _ => re_toForm _⟩

/-- A connection as a section of the bundle of one-forms with imaginary values. -/
theorem IsConnection.isSmooth_imaginaryPart (hA : F.IsConnection A) :
    F.imaginaryForms.IsSmooth fun x => imaginaryPart (A x) :=
  isParallel_imaginaryPart.isSmooth hA.1

end QuaternionBundle

end FurtherProofs.InstantonKnot
