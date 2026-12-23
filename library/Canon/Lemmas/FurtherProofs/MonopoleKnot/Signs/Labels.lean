/-
The limits of the linearised monopole equations on an end.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.RegularLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Detection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Ends
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowOperators

/-!
# Limits of the linearised monopole equations

On an end of a four-manifold the linearised equations tend to an operator over the cylinder which
does not depend on the time.  For the signs of the equations there are limits of two kinds: the
linearised equations at monopoles on the slice, and operators which are complex linear.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.Label`: the limits.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.isInvertible_line`: the operators over the cylinder are
  invertible at all limits.
-/

open scoped Manifold
open MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable (N : SliceDatum)

/-- The limits of the linearised equations on an end: monopoles and complex linear operators. -/
abbrev Label : Type := N.Monopole ⊕ N.ComplexTerm

variable {N}

/-- The term of order zero of a limit. -/
def Label.term : N.Label → N.ZeroTerm
  | .inl x => N.limitTerm x.2.smooth
  | .inr β => β.1

/-- The extended Hessian of a monopole is bounded below. -/
theorem exists_isHyperbolic_limitTerm (hN : N.HasRegularLines) (x : N.Monopole) : ∃ c > 0,
    IsHyperbolic N.isParallelSymbol_slicePairSymbol.operator (N.limitTerm x.2.smooth) c := by
  obtain ⟨c, hc, h⟩ := exists_isSliceOperator_hessian x.2.toIsMonopole
    (hN.isNondegenerate x.2.toIsMonopole).2
  set A := N.isParallelSymbol_slicePairSymbol.operator
  refine ⟨c, hc, isHyperbolic_of_isSymmetric (Q := N.hessian x.2.smooth - A)
    (N.limitTerm_coe x.2.smooth) ((isSymmetric_hessian x.2.smooth).sub
      (N.isParallelSymbol_slicePairSymbol.isSymmetric_operator inner_slicePairSymbol)) ?_⟩
  rw [add_sub_cancel]
  exact h.toIsPathBounded

/-- **The operators over the cylinder are invertible** at all limits. -/
theorem isInvertible_line (hN : N.HasRegularLines) (s : N.Label) :
    (N.line (.const ℝ s.term)).IsInvertible := by
  match s with
  | .inl x =>
    obtain ⟨c, hc, h⟩ := exists_isHyperbolic_limitTerm hN x
    exact (isInvertible_line_iff _).2 (N.isParallelSymbol_slicePairSymbol.isInvertible_evolution
      inner_slicePairSymbol slicePairSymbol_slicePairSymbol hc h)
  | .inr β => exact β.2.2

end FurtherProofs.MonopoleKnot.SliceDatum
