/-
Angular fields of a twisted diagram.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.BoundaryFibres
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Setup

/-!
# Angular fields of a twisted diagram

An angular field of a diagram with a twist has no zero in the support of the twist.  So at the
zeros of the field the surface projection of a twisted curve is a curve.

## Main definitions

* `BorderedFloer.Isotopy.IsAngularField`: these fields.
-/

open Set

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {V : H.Surface → ℂ}

variable (H V) in
/-- An angular field of the diagram without zeros in the support of the twist. -/
structure IsAngularField : Prop extends Strips.IsAngularField H.toAnalyticBorderedDiagram V where
  /-- It has no zero in the support. -/
  ne_zero_support : ∀ a ∈ H.twist.support, V a ≠ 0

/-- Its zeros off the puncture lie off the curves and off the support. -/
theorem IsAngularField.notMem_of_eq_zero (hV : IsAngularField H V) {a : H.Surface} (h0 : V a = 0)
    (hne : a ≠ H.puncture) : a ∉ H.alphaSet ∪ H.betaSet ∪ H.twist.support := by
  rintro (ha | ha)
  · exact hV.toIsAngularField.ne_zero ha hne h0
  · exact hV.ne_zero_support a ha h0

end BorderedFloer.Isotopy
