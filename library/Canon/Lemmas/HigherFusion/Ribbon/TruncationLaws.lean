import Canon.Lemmas.HigherFusion.Ribbon.Delooping.TruncationRigid

/-!
# Laws that comparisons for the truncation do not ask

Comparisons that exhibit a braided monoidal structure on the truncation of a triple Segal space
ask for the associator of the first product only.  When the space is connected in the two
delooping directions, the second product has the same associator.

## Main results

* `HigherFusion.BraidedTruncationComparisons.stackIso_isAssociator`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

/-- **The second product has the associator of the truncation**: for a connected triple Segal
space the associator is the composite of the comparisons of the second direction on the four faces
of a point of the level `(1, 3, 0)`. -/
theorem BraidedTruncationComparisons.stackIso_isAssociator
    {Y : NUpleSimplicialSpace.{0} (2 + 1)} [m : MonoidalCategory (BraidedTruncation Y)]
    [BraidedCategory (BraidedTruncation Y)] (B : BraidedTruncationComparisons Y)
    (hY : IsNFoldSegal Y) (hc : IsJConnected 1 Y) :
    @EdgeProduct.IsAssociator (secondDirection Y ⦋1⦌) m B.stackIso := fun t =>
  (B.along.isAssociator_stackIso hY hc t :)

end HigherFusion

end
