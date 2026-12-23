import Canon.HigherFusion.GappedBoundary.Fus
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.IdentityCompletion

/-!
# The integers as a full part of themselves

The group of integers, as a symmetric monoidal 3-category with identity morphisms only, is a full
sub-3-category of itself: a target for framed theories whose values are integers.

* `HigherFusion.PointModels.integersEmbedding`: the embedding.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion.PointModels

/-- The integers as a full part of themselves. -/
def integersEmbedding : FullEmbedding ((gammaConst 3).obj (AddCommMonCat.of ℤ))
    ((gammaConst 3).obj (AddCommMonCat.of ℤ)) where
  model := (gammaConst 3).obj (AddCommMonCat.of ℤ)
  model_complete := isSymmetricMonoidalComplete_gammaConst 3 ℤ
  toBase := 𝟙 _
  toBase_weakEquivalence _ _ := isWeakEquivalence_id _
  incl := 𝟙 _
  fullyFaithful x y := by
    rw [NatTrans.id_app, homSpaceMap_id]
    exact isDwyerKanEquivalence_id_hom _

end HigherFusion.PointModels

end
