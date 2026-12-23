/-
The self-dual two-form of a cylinder over a three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RoughProduct
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TwoForms

/-!
# The two-form of a cylinder

A one-form of length one on a slice gives a self-dual two-form of length one on the cylinder over
the slice, which does not depend on the time.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.UnitForm.twoForm`: the two-form.
-/

open scoped Manifold
open Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum.UnitForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J}

/-- **The two-form of the cylinder** which belongs to a one-form on the slice. -/
def twoForm (v : N.UnitForm) : N.bundle.cylinder.TwoForm where
  toFun p := v.toFun p.2
  norm_eq_one p := v.norm_eq_one p.2
  lpStructure := v.lpStructure
  commutator := N.valueTerm (.const ℝ v.commutator)
  jetStructure := v.jetStructure
  coeFn_lpStructure := v.coeFn_valueTerm
  jetValue_jetStructure := v.jetValue_jetStructure
  principalPart_jetStructure K := by
    have h := v.line_jetStructure K
    rwa [N.line_zero] at h

end FurtherProofs.Orbifold.SliceDatum.UnitForm
