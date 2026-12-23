/-
Definitions and first lemmas: complex structures along a vector field.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceTurns

/-!
# Complex structures along a vector field: definitions and first lemmas

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.structureOf G`: the complex structure `G` of functions
  and one-forms, with that of spinors.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction
open Set Filter Manifold MeasureTheory MonopoleFloer UniformSpace WithLp

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear
  NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {N : SliceDatum}
  (G : N.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
    WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ))

/-- The complex structure `G` of functions and one-forms, with that of spinors. -/
def structureOf (y : N.Slice) : SlicePair →L[ℝ] SlicePair :=
  (prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)) ℍ[ℝ]).symm ∘L
    (G y).prodMap (phase Complex.I).toContinuousLinearMap ∘L
      prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)) ℍ[ℝ]

end FurtherProofs.MonopoleKnot.SliceDatum
