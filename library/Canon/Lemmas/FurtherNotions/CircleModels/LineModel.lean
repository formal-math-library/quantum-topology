/-
The constant theory in the two lines as a strict model of itself.
-/
import Canon.HigherFusion.GappedBoundary.CircleValue.StrictModel
import Canon.HigherFusion.GappedBoundary.NonBoundingValue
import Canon.Lemmas.FurtherTheory.BordismLooping.CoherentMorphism
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.FurtherNotions.CircleModels.LineStates

/-!
# The constant theory in the two lines is strict

The 3-category of the even and the odd line is injectively fibrant and has one cell over `⟨0⟩`. So a
strict theory with values in it is a strict model of itself.

* `FurtherNotions.CircleModels.imageTheory_lineTheory`
* `FurtherNotions.CircleModels.isStrictModel_lineTheory`
-/

open CategoryTheory HigherBord HigherCat HigherFusion
open AdditionalLemmas.Discs (lineTheory)

namespace FurtherNotions.CircleModels

/-- The constant theory is its image under the identity. -/
theorem imageTheory_lineTheory :
    imageTheory (𝟙 gradedLines) (symmMonoidalFun.ofNatTrans lineTheory) =
      symmMonoidalFun.ofNatTrans lineTheory :=
  (FurtherTheory.postcompObj_ofNatTrans lineTheory (𝟙 gradedLines)).trans
    (congrArg _ (Category.comp_id _))

/-- The constant theory is a strict model of itself. -/
theorem isStrictModel_lineTheory : AdditionalLemmas.CircleCore.IsStrictModel
    (symmMonoidalFun.ofNatTrans lineTheory) (𝟙 gradedLines) lineTheory :=
  ⟨AdditionalLemmas.isInjectivelyFibrant_gradedLines, AdditionalLemmas.nonempty_unique_gradedLines,
    fun _ _ => isWeakEquivalence_of_isIso _, congrArg SSet.π₀.mk imageTheory_lineTheory⟩

end FurtherNotions.CircleModels
