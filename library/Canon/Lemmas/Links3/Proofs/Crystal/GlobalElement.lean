import Canon.Lemmas.Links3.Proofs.Crystal.Labelling
import Canon.Other.Proofs.Lemmas.QuantumGroup.GenericTensorBound

/-!
# The global crystal basis of the negative half

The proofs write `Canon.NegativeHalf.globalElement` for the member of the global crystal basis that
belongs to a label. It is the official element `Published3.BasisCrystal.globalElement` of the member
of `B(∞)` that belongs to the label.
-/

open QuantumGroup

namespace Published3.Links.CrystalLabelling

/-- **The global elements.** The isomorphism of the two forms of the negative half takes the global
element of a label to the official element `G(b)` for the member `b` of `B(∞)` of this label. -/
theorem ofOther_globalElement {I : Type} (C : CartanDatum I)
    (b : Canon.NegativeHalf.GlobalLabel C.toOther) :
    LusztigAlgebraB.ofOther C (Canon.NegativeHalf.globalElement C.toOther b) =
      BasisCrystal.globalElement (member (Canon.QuantumGroup.crystalLabelling C.toOther) b) :=
  ofOther_globalVec _ _ b

end Published3.Links.CrystalLabelling
