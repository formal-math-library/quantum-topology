import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LeftDuality
import Canon.Published3.Ribbon.TwistedDuality

/-!
# The left duality of a ribbon category

The proofs on invariants of coloured tangles make the right dual of an object of a ribbon category a
dual on the other side by the braiding and the twist. This is the official left duality.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Pairings with the same coevaluation and the same evaluation are equal. -/
private theorem exactPairing_ext {X Y : C} {p q : ExactPairing X Y}
    (h : p.coevaluation' = q.coevaluation') (h' : p.evaluation' = q.evaluation') : p = q := by
  cases p
  cases q
  cases h
  cases h'
  rfl

/-- **The left duality.** In every ribbon category the pairing of the dual of an object with the
object is the official one: the two have the same coevaluation and the same evaluation. -/
theorem leftExactPairing_eq_twistedDuality [BraidedCategory C] [RightRigidCategory C]
    [Canon.RibbonCategory C] (X : C) :
    Canon.RibbonCategory.leftExactPairing X =
      twistedDuality ⟨TensorCat.otherTwist C, TensorCat.isRibbon_otherTwist C⟩ X :=
  exactPairing_ext (Canon.RibbonCategory.leftExactPairing_coevaluation X) rfl

end Published3.Links
