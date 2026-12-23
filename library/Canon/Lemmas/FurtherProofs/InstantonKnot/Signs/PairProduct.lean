/-
The product with a one-form on pairs of a function and a one-form.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SkewProduct

/-!
# The product with a one-form on pairs

## Main results

* `FurtherProofs.InstantonKnot.pairProduct`: the product with the self-dual two-form which belongs
  to a one-form on the slice, on pairs of a function and a one-form there.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace BoundedContinuousFunction Quaternion
open Set Filter Manifold MeasureTheory UniformSpace Module

noncomputable section

namespace FurtherProofs.InstantonKnot

set_option maxSynthPendingDepth 3

/-- The product with the self-dual two-form which belongs to a one-form on the slice, on pairs of a
function and a one-form there. -/
def pairProduct (w : PiLp 2 fun _ : Fin 3 => ℝ) :
    pairsIn imaginary (valuesIn 3 imaginary) →ₗ[ℝ] pairsIn imaginary (valuesIn 3 imaginary) :=
  imaginaryPair.toLinearEquiv.toLinearMap ∘ₗ imaginaryProduct (fieldForm w) ∘ₗ
    imaginaryPair.symm.toLinearEquiv.toLinearMap

theorem pairProduct_imaginaryPair (w : PiLp 2 fun _ : Fin 3 => ℝ) (a : ImaginaryForm 4) :
    pairProduct w (imaginaryPair a) = imaginaryPair (imaginaryProduct (fieldForm w) a) :=
  congrArg (fun a => imaginaryPair (imaginaryProduct (fieldForm w) a))
    (imaginaryPair.symm_apply_apply a)

theorem pairProduct_pairProduct {w : PiLp 2 fun _ : Fin 3 => ℝ} (hw : ‖w‖ = 1)
    (p : pairsIn imaginary (valuesIn 3 imaginary)) : pairProduct w (pairProduct w p) = -p := by
  obtain ⟨a, rfl⟩ := imaginaryPair.surjective p
  rw [pairProduct_imaginaryPair, pairProduct_imaginaryPair,
    imaginaryProduct_imaginaryProduct (w := fieldForm w) rfl, ← map_neg]
  have h1 : ‖fieldForm w‖ = 1 := (norm_headForm w).trans hw
  rw [h1, one_pow, one_smul]

theorem inner_pairProduct (w : PiLp 2 fun _ : Fin 3 => ℝ)
    (p q : pairsIn imaginary (valuesIn 3 imaginary)) :
    ⟪pairProduct w p, q⟫ = -⟪p, pairProduct w q⟫ := by
  obtain ⟨a, rfl⟩ := imaginaryPair.surjective p
  obtain ⟨b, rfl⟩ := imaginaryPair.surjective q
  rw [pairProduct_imaginaryPair, pairProduct_imaginaryPair, imaginaryPair.inner_map_map,
    imaginaryPair.inner_map_map, ← toForm.inner_map_map, ← toForm.inner_map_map,
    toForm_imaginaryProduct, toForm_imaginaryProduct, inner_formProduct rfl]

theorem pairProduct_hessianSymbol (w : PiLp 2 fun _ : Fin 3 => ℝ) (i : Fin 3)
    (p : pairsIn imaginary (valuesIn 3 imaginary)) :
    pairProduct w ((hessianSymbol ℍ[ℝ] i).restrict (QuaternionBundle.hessianSymbol_mem i) p) =
      (hessianSymbol ℍ[ℝ] i).restrict (QuaternionBundle.hessianSymbol_mem i) (pairProduct w p) := by
  obtain ⟨a, rfl⟩ := imaginaryPair.surjective p
  rw [← imaginaryPair_imaginarySymbol, pairProduct_imaginaryPair, pairProduct_imaginaryPair,
    ← imaginaryPair_imaginarySymbol, imaginarySymbol_imaginaryProduct]

end FurtherProofs.InstantonKnot
