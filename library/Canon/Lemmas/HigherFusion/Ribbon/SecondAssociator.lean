/-
The associativity of the second product of a truncation follows from the other comparisons.
-/
import Canon.Lemmas.HigherFusion.Ribbon.StackAssociator

/-!
# The second associativity of an induced braided structure

Comparisons of a braided monoidal structure on the truncation of a twice delooped category with the
two compositions ask for an associator in both directions.  The second one follows from the first,
the unit laws and the interchange.

* `Supplements.isAssociator_of_isInterchange`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial HigherCat HigherFusion

noncomputable section

namespace Supplements

/-- On the truncation of a twice delooped category the associator is the comparison in the second
direction as soon as it is that in the first direction, the unit laws hold and the interchange of
the two directions is the braiding of the middle factors. -/
theorem isAssociator_of_isInterchange {Y : NUpleSimplicialSpace.{u} (2 + 1)} (hY : IsNFoldSegal Y)
    (hc : IsJConnected 1 Y) [m : MonoidalCategory (BraidedTruncation Y)]
    [BraidedCategory (BraidedTruncation Y)] {τ : EdgeProduct (firstDirection Y ⦋1⦌)}
    {ε : EdgeUnit (firstDirection Y ⦋1⦌)} {υ : @EdgeProduct (secondDirection Y ⦋1⦌) m}
    {η : @EdgeUnit (secondDirection Y ⦋1⦌) m} (hτ : τ.IsAssociator) (hε : τ.IsLeftUnitor ε)
    (hl : @EdgeProduct.IsLeftUnitor (secondDirection Y ⦋1⦌) m υ η)
    (hr : @EdgeProduct.IsRightUnitor (secondDirection Y ⦋1⦌) m υ η) (hi : IsInterchange Y τ υ) :
    @EdgeProduct.IsAssociator (secondDirection Y ⦋1⦌) m υ :=
  let A : AlongComparisons (𝟭 (BraidedTruncation Y)) :=
    { tensorIso := NatIso.ofComponents (fun t => τ.app t) fun f => τ.hom.naturality f
      unitIso := NatIso.ofComponents (fun t => ε.app t) fun f => ε.hom.naturality f
      stackIso := NatIso.ofComponents (fun t => υ.app t) fun f => υ.hom.naturality f
      stackUnitIso := NatIso.ofComponents (fun t => η.app t) fun f => η.hom.naturality f
      associator_eq := hτ
      leftUnitor_eq := hε
      stackLeftUnitor_eq := hl
      stackRightUnitor_eq := hr
      interchange_eq := hi }
  A.isAssociator_stackIso hY hc

end Supplements

end
