/-
Products with one-forms on a slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SlicePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SkewProduct

/-!
# Products with one-forms on a slice

A one-form on the slice of a cylinder gives a self-dual two-form, which acts on pairs of a function
and a one-form on the slice.

* `FurtherProofs.InstantonKnot.sliceProduct`: the product.
* `FurtherProofs.InstantonKnot.sliceProduct_sliceProduct`: one-forms of length one give complex
  structures.
* `FurtherProofs.InstantonKnot.sliceProduct_hessianSymbol`: they commute with the symbol of the
  extended Hessian.
-/

open scoped ContDiff
open FurtherProofs.InstantonKnot.MetricBundle (trivial)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section Slice

variable (V) in
/-- The product with the self-dual two-form which belongs to a one-form on the slice, on pairs of a
function and a one-form there. -/
def sliceProduct (w : PiLp 2 fun _ : Fin 3 => ℝ) :
    WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) →L[ℝ] WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) :=
  ((consForm 3 V).symm.toLinearEquiv.toLinearMap ∘ₗ formProduct V (fieldForm w) ∘ₗ
    (consForm 3 V).toLinearEquiv.toLinearMap).toContinuousLinearMap

/-- This product, read through the isomorphism with one-forms in dimension four. -/
theorem sliceProduct_symm (w : PiLp 2 fun _ : Fin 3 => ℝ) (a : PiLp 2 fun _ : Fin 4 => V) :
    sliceProduct V w ((consForm 3 V).symm a) =
      (consForm 3 V).symm (formProduct V (fieldForm w) a) :=
  congrArg (fun a => (consForm 3 V).symm (formProduct V (fieldForm w) a))
    ((consForm 3 V).apply_symm_apply a)

/-- One-forms of length one give complex structures. -/
theorem sliceProduct_sliceProduct {w : PiLp 2 fun _ : Fin 3 => ℝ} (hw : ‖w‖ = 1)
    (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    sliceProduct V w (sliceProduct V w p) = -p := by
  obtain ⟨a, rfl⟩ := (consForm 3 V).symm.surjective p
  rw [sliceProduct_symm, sliceProduct_symm, formProduct_formProduct (w := fieldForm w) rfl,
    show ‖fieldForm w‖ = 1 from (norm_headForm w).trans hw, one_pow, one_smul, map_neg]

/-- Products with one-forms of length one are isometries. -/
theorem norm_sliceProduct {w : PiLp 2 fun _ : Fin 3 => ℝ} (hw : ‖w‖ = 1)
    (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) : ‖sliceProduct V w p‖ = ‖p‖ := by
  obtain ⟨a, rfl⟩ := (consForm 3 V).symm.surjective p
  rw [sliceProduct_symm, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_formProduct rfl,
    formProduct_formProduct (w := fieldForm w) rfl,
    show ‖fieldForm w‖ = 1 from (norm_headForm w).trans hw, one_pow, one_smul, inner_neg_right,
    neg_neg]

/-- Products with one-forms commute with the symbol of the extended Hessian. -/
theorem sliceProduct_hessianSymbol (w : PiLp 2 fun _ : Fin 3 => ℝ) (i : Fin 3)
    (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    sliceProduct V w (hessianSymbol V i p) = hessianSymbol V i (sliceProduct V w p) := by
  obtain ⟨a, rfl⟩ := (consForm 3 V).symm.surjective p
  rw [← consForm_symm_valueSymbol, sliceProduct_symm, sliceProduct_symm,
    ← consForm_symm_valueSymbol, valueSymbol_formProduct]

variable {N : Type} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {S : MetricFrame J N 3} (F : MetricBundle S V) {v : N → PiLp 2 fun _ : Fin 3 => ℝ}
  (hv : (trivial S ℝ).forms.IsSmooth v) (hv1 : ∀ y, ‖v y‖ = 1)

omit [MeasurableSpace E'] [BorelSpace E'] in
include hv in
/-- Products with smooth one-forms are smooth. -/
theorem isSmooth_sliceProduct {u : N → WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)}
    (hu : (F.prod F.forms).IsSmooth u) :
    (F.prod F.forms).IsSmooth fun y => sliceProduct V (v y) (u y) := by
  have h1 : (trivial S.cylinder ℝ).values.IsSmooth fun p => fieldForm (v p.2) := by
    rw [← MetricBundle.cylinder_trivial, MetricBundle.cylinder_values]
    exact (trivial S ℝ).isParallel_headForm.isSmooth hv.comp_snd
  have h2 := F.cylinder.isParallelPairing_formProduct.isSmooth h1
    (F.isParallel_consForm.isSmooth hu.comp_snd)
  exact (F.isParallel_consForm.symm.isSmooth h2).slice 0

end Slice

end FurtherProofs.InstantonKnot
