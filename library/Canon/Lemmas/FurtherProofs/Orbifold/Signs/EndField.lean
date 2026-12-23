/-
Self-dual two-forms of length one on the ends of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndField
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.End
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryProduct
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComplexEnds

/-!
# Self-dual two-forms of length one on the ends

A one-form of length one on the slice of a cylindrical end of a four-orbifold belongs to a self-dual
two-form of length one on the end.  The products with such forms are complex structures on the ends.

## Main definitions

* `FurtherProofs.Orbifold.IsEndField Φ v w σ`: far out on the ends the self-dual two-form `w`
  is that of the one-forms `v`.

## Main results

* `FurtherProofs.Orbifold.IsEndField.isEndStructure`,
  `FurtherProofs.Orbifold.IsEndField.isEndStructure_imaginary`: the complex structures.
-/

open scoped Manifold ContDiff Quaternion
open Manifold
open FurtherProofs.Orbifold.MetricBundle (trivial)
open FurtherProofs.InstantonKnot (fieldForm formProduct formProduct_formProduct imaginaryProduct
  imaginaryProduct_imaginaryProduct)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  {T : MetricFrame I M 4} {κ : Type*}

/-- The self-dual two-form `w` is that of the one-forms `v` far out on the ends, and of length one
off the support of `σ`. -/
structure IsEndField (Φ : κ → T.End J) (v : ∀ k, (Φ k).Slice → PiLp 2 fun _ : Fin 3 => ℝ)
    (w : M → PiLp 2 fun _ : Fin 4 => ℝ) (σ : M → ℝ) : Prop where
  isBounded : (trivial T ℝ).values.IsBounded w
  isBoundedCutoff : T.IsBoundedCutoff σ
  hasCompactSupport : HasCompactSupport σ
  apply_zero (x : M) : w x 0 = 0
  norm_sq_add (x : M) : ‖w x‖ ^ 2 + σ x ^ 2 = 1
  exists_eq : ∃ R, ∀ (k : κ) (p : ℝ × (Φ k).Slice), R < (Φ k).sign * p.1 →
    w ((Φ k).map p) = fieldForm (v k p.2)

namespace IsEndField

variable {Φ : κ → T.End J} {v : ∀ k, (Φ k).Slice → PiLp 2 fun _ : Fin 3 => ℝ}
  {w : M → PiLp 2 fun _ : Fin 4 => ℝ} {σ : M → ℝ} (h : IsEndField Φ v w σ)
include h

/-- **The complex structure of one-forms** on the ends. -/
theorem isEndStructure (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    IsEndStructure (trivial T ℝ).values (formProduct V) w σ where
  isBounded := h.isBounded
  isBoundedCutoff := h.isBoundedCutoff
  hasCompactSupport := h.hasCompactSupport
  apply_apply x a := by
    rw [formProduct_formProduct (h.apply_zero x), ← neg_smul, ← h.norm_sq_add x]
    congr 1
    ring

/-- **The complex structure of imaginary one-forms** on the ends. -/
theorem isEndStructure_imaginary : IsEndStructure (trivial T ℝ).values imaginaryProduct w σ where
  isBounded := h.isBounded
  isBoundedCutoff := h.isBoundedCutoff
  hasCompactSupport := h.hasCompactSupport
  apply_apply x a := by
    rw [imaginaryProduct_imaginaryProduct (h.apply_zero x), ← neg_smul, ← h.norm_sq_add x]
    congr 1
    ring

end IsEndField

end FurtherProofs.Orbifold
