/-
Self-dual two-forms of length one on the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexEnds

/-!
# Self-dual two-forms of length one on the ends

A one-form of length one on the slice of a cylindrical end of a four-manifold belongs to a self-dual
two-form of length one on the end.  The products with such forms are complex structures on the ends.

## Main definitions

* `FurtherProofs.InstantonKnot.fieldForm v`: the self-dual two-form of a one-form on a slice.
* `FurtherProofs.InstantonKnot.IsEndField Φ v w σ`: far out on the ends the self-dual two-form `w`
  is that of the one-forms `v`.

## Main results

* `FurtherProofs.InstantonKnot.IsEndField.isEndStructure`,
  `FurtherProofs.InstantonKnot.IsEndField.isEndStructure_imaginary`: the complex structures.
-/

open scoped Manifold ContDiff Quaternion
open Manifold
open FurtherProofs.InstantonKnot.MetricBundle (trivial)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The self-dual two-form which belongs to a one-form on the slices. -/
def fieldForm (v : PiLp 2 fun _ : Fin 3 => ℝ) : PiLp 2 fun _ : Fin 4 => ℝ :=
  WithLp.toLp 2 (Fin.cons 0 v)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {κ : Type*}

/-- The self-dual two-form `w` is that of the one-forms `v` far out on the ends, and of length one
off the support of `σ`. -/
structure IsEndField (Φ : κ → T.End J) (v : ∀ k, (Φ k).Slice → PiLp 2 fun _ : Fin 3 => ℝ)
    (w : M → PiLp 2 fun _ : Fin 4 => ℝ) (σ : M → ℝ) : Prop where
  isBounded : (trivial T ℝ).values.IsBounded w
  isBoundedCutoff : IsBoundedCutoff T.frame σ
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

end FurtherProofs.InstantonKnot
