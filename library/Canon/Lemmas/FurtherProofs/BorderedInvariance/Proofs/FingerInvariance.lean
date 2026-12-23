/-
Births and small fingers do not change the generic type A modules.
-/
import Canon.Lemmas.FurtherProofs.BorderedCells.Proofs.CellCount
import Canon.Lemmas.FurtherProofs.BorderedInvariance.Proofs.Fingers
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.Proofs.BirthEnds

/-!
# Invariance under fingers

Each cell carries one curve, and the spaces of twisted curves of a birth have evenly many ends.  So
the type A modules before and after a birth are homotopy equivalent for generic structures, and
small fingers of the β-circles do not change the generic modules.

## Main results

* `BorderedFloer.Isotopy.BirthDisc.IsFinger.isHomotopyEquivalent`: the equivalence of a birth.
* `FurtherProofs.BorderedGlue.isFingerInvariant`: invariance under small fingers.
-/

open BorderedFloer FurtherProofs.BorderedCells

namespace BorderedFloer.Isotopy.BirthDisc.IsFinger

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {D : BirthDisc H}

/-- **The equivalence of a birth.** -/
theorem isHomotopyEquivalent (hD : D.IsFinger) (h : H.IsProvinciallyAdmissible)
    (h' : D.twisted.lower.IsProvinciallyAdmissible) :
    H.HoldsForGenericStructure fun J => ∀ M M', H.IsTypeAModule J M →
      D.twisted.lower.IsTypeAModule J M' → M.IsHomotopyEquivalent M' :=
  hD.isHomotopyEquivalent_of_hasEvenEnds h h' (holdsForGenericStructure_moduliSpace_eq_singleton H)
    (hD.holdsForGenericStructure_hasEvenEnds h h')

end BorderedFloer.Isotopy.BirthDisc.IsFinger

namespace FurtherProofs.BorderedGlue

variable {k : ℕ} {W : PointedMatchedCircle k} {M₀ : AInfinityModule (borderedDGA W)}

/-- **Small fingers** do not change the generic modules. -/
theorem isFingerInvariant (L : AnalyticBorderedDiagram W.reverse) [NeZero L.genus] :
    IsFingerInvariant L (HasGenericModule M₀) :=
  isFingerInvariant_hasGenericModule L fun _ _ hD h h' => hD.isHomotopyEquivalent h h'

end FurtherProofs.BorderedGlue
