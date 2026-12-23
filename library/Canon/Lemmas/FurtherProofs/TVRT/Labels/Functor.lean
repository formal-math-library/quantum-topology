import Canon.HigherFusion.GappedBoundary.CatCPresentation
import Canon.Lemmas.HigherCat.LoopActionUnit

/-!
# Labels of the 1-morphisms of `Cat_ℂ`

* `FurtherProofs.TVRT.labelFunctor`: the functor from right exact linear functors to the arrows
  that they label.
* `FurtherProofs.TVRT.isEquivalence_labelFunctor`: it is an equivalence.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion

noncomputable section

namespace FurtherProofs.TVRT

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

/-- The functor from right exact linear functors to the arrows that they label. -/
def labelFunctor (A B : CatCObj) :
    (A ⟶ B) ⥤ hoCat ((K.obj (1 : ℕ)).homSpace (P.obj A) (P.obj B)) where
  obj F := hoCat.mk (P.one F)
  map η := hoCat.homMk (P.two η)
  map_id F := P.isCatC.two_id F
  map_comp η θ := (P.isCatC.two_comp η θ).symm

/-- Labelling is an equivalence. -/
theorem isEquivalence_labelFunctor (A B : CatCObj) : (labelFunctor P A B).IsEquivalence where
  faithful := ⟨fun {F G} _ _ h => (P.isCatC.two_bijective F G).1 h⟩
  full := ⟨fun {F G} => (P.isCatC.two_bijective F G).2⟩
  essSurj := ⟨fun f => by
    obtain ⟨F, hF⟩ := P.isCatC.one_essSurj f.as
    exact ⟨F, hoCat.nonempty_iso_of_isEquivalentObj hF⟩⟩

end FurtherProofs.TVRT
