/-
The complex structure of the monopole equations along a field of unit covectors.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SliceProduct
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ComplexStructures

/-!
# The complex structure of a unit vector field

A smooth field `w` of one-forms of length one gives complex structures of the functions and
one-forms on a three-manifold, which commute with the symbol of the linearised monopole equations.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.isComplexField_sliceProduct`
-/

open WithLp

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {N : SliceDatum} {w : N.Slice → PiLp 2 fun _ : Fin 3 => ℝ}

/-- **Unit vector fields** give complex structures. -/
theorem isComplexField_sliceProduct (hw : (MetricBundle.trivial N.metric ℝ).forms.IsSmooth w)
    (hw1 : ∀ y, ‖w y‖ = 1) :
    IsComplexField N.pairs slicePairSymbol (structureOf fun y => sliceProduct ℝ (w y)) where
  isSmooth {u} hu := by
    obtain ⟨h1, h2⟩ := MetricBundle.isSmooth_prod.1 hu
    obtain ⟨-, h3⟩ := MetricBundle.isSmooth_prod.1 (N.isComplexField.isSmooth hu)
    exact MetricBundle.isSmooth_prod.2 ⟨isSmooth_sliceProduct _ hw h1, h3⟩
  apply_apply y p := by
    refine ofLp_injective 2 (Prod.ext (sliceProduct_sliceProduct (hw1 y) p.fst) ?_)
    change phase Complex.I (phase Complex.I p.snd) = -p.snd
    rw [← phase_mul, Complex.I_mul_I, map_neg, LinearMap.neg_apply, phase_one]
  norm_apply y p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2 p, WithLp.prod_norm_sq_eq_of_L2 (structureOf _ y p)]
    refine congrArg₂ (fun a b => a ^ 2 + b ^ 2) (norm_sliceProduct (hw1 y) p.fst)
      ((norm_phase Complex.I p.snd).trans ?_)
    rw [Complex.norm_I, mul_one]
  symbol_apply i y p := by
    rw [slicePairSymbol_apply, slicePairSymbol_apply]
    refine ofLp_injective 2 (Prod.ext (sliceProduct_hessianSymbol (w y) i p.fst) ?_)
    exact (mul_assoc _ _ _)

end FurtherProofs.MonopoleKnot.SliceDatum
