/-
Complex linear limits of the monopole equations for a field of complex structures on forms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ComplexLabels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceTurns

/-!
# Complex structures along a vector field

The signs of the linearised monopole equations come from operators which are complex linear, for the
complex structure of functions and one-forms which belongs to the first vector of the frame.  Any
smooth field of such structures serves as well, for example the one of a unit vector field.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.structureOf G`: the complex structure `G` of functions
  and one-forms, with that of spinors.
* `FurtherProofs.MonopoleKnot.SliceDatum.FieldTerm`: the complex linear limits.
* `FurtherProofs.MonopoleKnot.SliceDatum.FieldLabel`: monopoles and complex linear limits.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction
open Set Filter Manifold MeasureTheory MonopoleFloer UniformSpace WithLp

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

theorem turnTriple_structureOf (z : ℂ) (y : N.Slice) (p : SlicePair) :
    turnTriple z (structureOf G y p) = structureOf G y (turnTriple z p) := by
  refine ofLp_injective 2 (Prod.ext rfl ?_)
  show phase z (phase Complex.I p.snd) = phase Complex.I (phase z p.snd)
  rw [← phase_mul, mul_comm, phase_mul]

variable {G} (hG : IsComplexField N.pairs slicePairSymbol (structureOf G))

/-- The terms whose operators over the slice are complex linear for `G` and invertible over the
cylinder. -/
abbrev FieldTerm : Type :=
  {β : N.ZeroTerm // hG.IsLinearTerm N.isParallelSymbol_slicePairSymbol β ∧
    (N.line (.const ℝ β)).IsInvertible}

/-- Monopoles and complex linear operators. -/
abbrev FieldLabel : Type := N.Monopole ⊕ FieldTerm hG

/-- The term of order zero of a limit. -/
def FieldLabel.term : FieldLabel hG → N.ZeroTerm
  | .inl x => N.limitTerm x.2.smooth
  | .inr β => β.1

private theorem exists_carries (g : N.turns) : ∃ b b',
    CarriesTerm N.isParallelSymbol_slicePairSymbol.operator (N.turnSection g) b b' :=
  ⟨_, _, carriesTerm_limitTerm g isSmoothField_zero (isSmoothField_gaugeField
    (SeibergWitten.contMDiff_direction N.isLocalFrameOn N.field N.contMDiff_field N.field_ne_zero)
      (coe_mem_gaugeGroup g) isSmoothField_zero)⟩

theorem commute_sections (g : N.turns) : Commute (N.turnSection g) hG.sections :=
  LinearIsometryEquiv.ext fun v => DFunLike.ext _ _ fun y =>
    turnTriple_structureOf G (g.1 y) y (v y)

/-- Gauge transformations act on the complex linear operators. -/
instance : MulAction N.turns (FieldTerm hG) where
  smul g β := ⟨carriedTerm exists_carries g β.1,
    (carriesTerm_carriedTerm exists_carries g β.1).of_commute β.2.1 (commute_sections hG g),
    isInvertible_line_of_carriesTerm g (carriesTerm_carriedTerm exists_carries g β.1) β.2.2⟩
  one_smul β := Subtype.ext (carriedTerm_one exists_carries β.1)
  mul_smul g h β := Subtype.ext (carriedTerm_mul exists_carries g h β.1)

theorem FieldTerm.carriesTerm_smul (g : N.turns) (β : FieldTerm hG) :
    CarriesTerm N.isParallelSymbol_slicePairSymbol.operator (N.turnSection g) β.1 (g • β).1 :=
  carriesTerm_carriedTerm exists_carries g β.1

/-- The complex structure of the fields of class `L²_1` over the cylinder. -/
def fieldJetsI : N.spinc.pairs.jets →L[ℝ] N.spinc.pairs.jets :=
  N.pairJets.symm.toContinuousLinearMap ∘L hG.jetsI ∘L N.pairJets.toContinuousLinearMap

/-- The complex structure of the square integrable fields over the cylinder. -/
def fieldLpI :
    Lp PairSpace 2 N.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 N.metric.cylinder.volume :=
  N.pairLp.symm.toContinuousLinearMap ∘L hG.lpI ∘L N.pairLp.toContinuousLinearMap

end FurtherProofs.MonopoleKnot.SliceDatum
