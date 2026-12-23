import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Other.Proofs.Lemmas.Category.Ribbon.TwistedPairing
import Canon.Published3.Category.PairingOtherSide
import Canon.TensorCat.RibbonStructure

/-!
# Pairings twisted into the opposite order

In a ribbon category the proofs turn a pairing `B ⊗ A ⟶ 𝟙` into a pairing `A ⊗ B ⟶ 𝟙` by the twist
of `A` and the braiding. This is the official pairing on the other side, for every ribbon category
in the sense of the proofs and for every official ribbon structure.

## Main results

* `Published3.Links.twistedPairing_eq`: in a ribbon category of the proofs.
* `Published3.Links.twistedPairing_ribbonStructure`: for an official ribbon structure.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {A B : C}

/-- In a ribbon category of the proofs the twisted pairing is the official pairing on the other side
for its twist, which is the twist of an official ribbon structure. -/
theorem twistedPairing_eq [Canon.RibbonCategory C] (e : B ⊗ A ⟶ 𝟙_ C) :
    ∃ r : TensorCat.RibbonStructure C, (∀ X, r.twistAut X = Canon.RibbonCategory.twist X) ∧
      Canon.RibbonCategory.twistedPairing e = pairingOtherSide r e :=
  ⟨⟨TensorCat.otherTwist C, TensorCat.isRibbon_otherTwist C⟩, fun _ => rfl, rfl⟩

/-- For an official ribbon structure the official pairing on the other side is the twisted pairing
of the corresponding ribbon category of the proofs. -/
theorem twistedPairing_ribbonStructure (r : TensorCat.RibbonStructure C) (e : B ⊗ A ⟶ 𝟙_ C) :
    letI := TensorCat.toOtherRibbonCategory r.twist r.isRibbon
    Canon.RibbonCategory.twistedPairing e = pairingOtherSide r e :=
  rfl

end Published3.Links
