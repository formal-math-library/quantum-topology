import Canon.Lemmas.InfinityCat.BotDelta
import Canon.Lemmas.InfinityCat.TerminalColimit
import Mathlib.CategoryTheory.Adjunction.Opposites

/-!
# Split augmented simplicial objects

The category `BotDelta` has the nonempty finite linear orders as objects and the monotone maps
that preserve the least element as morphisms: it is the category obtained from `Δ` by adjoining an
initial vertex and extra degeneracies. A split augmented simplicial object of a quasicategory is
a diagram on `BotDeltaᵒᵖ`, with augmentation the value at the order with one element, and it
exhibits this value as the colimit of the simplicial object that it restricts to. As no hypothesis
is made on the quasicategory, every map of quasicategories preserves this colimit.

See more: Lurie, *Higher topos theory*, Lemma 6.1.3.16.

## Main results

* `InfinityCat.isColimitCocone_splitAugmented`
* `InfinityCat.exists_isColimitCocone_of_split`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace BotDelta

/-- The maps to the augmentation, as a transformation from the identity of `BotDeltaᵒᵖ`. -/
def toAugmentation :
    𝟭 BotDelta.{u}ᵒᵖ ⟶ (Functor.const BotDelta.{u}ᵒᵖ).obj (op augmentation) where
  app X := (isInitialAugmentation.to X.unop).op
  naturality _ _ _ := Quiver.Hom.unop_inj (isInitialAugmentation.hom_ext _ _)

end BotDelta

variable {X : SSet.{u}} [SSet.Quasicategory X]

/-- **Split augmented simplicial objects.** A diagram on `BotDeltaᵒᵖ` in a quasicategory restricts
to a simplicial object of which its value at the augmentation is the colimit. -/
theorem isColimitCocone_splitAugmented (D : nerve BotDelta.{u}ᵒᵖ ⟶ X) :
    IsColimitCocone
      (nerveMap BotDelta.addBot.{u}.op ▷ Δ[1] ≫ nerveHomotopy BotDelta.toAugmentation ≫ D)
      (D.app _ (nerveEquiv.symm (op BotDelta.augmentation))) :=
  isColimitCocone_precomp_of_adjunction_of_isTerminal BotDelta.adjunction.op
    (terminalOpOfInitial BotDelta.isInitialAugmentation) _ D

/-- A simplicial object that extends to a split augmented one has a colimit, with vertex the
augmentation, and every map of quasicategories carries this cocone to a colimit cocone. -/
theorem exists_isColimitCocone_of_split (V : NDelta.{u} 1 ⟶ X) (D : nerve BotDelta.{u}ᵒᵖ ⟶ X)
    (hD : nerveMap BotDelta.addBot.{u}.op ≫ D = V) :
    ∃ h : NDelta.{u} 1 ⊗ Δ[1] ⟶ X, ι₀ ≫ h = V ∧
      IsColimitCocone h (D.app _ (nerveEquiv.symm (op BotDelta.augmentation))) ∧
      ∀ (Y : SSet.{u}) [SSet.Quasicategory Y] (F : X ⟶ Y),
        IsColimitCocone (h ≫ F)
          (F.app _ (D.app _ (nerveEquiv.symm (op BotDelta.augmentation)))) := by
  refine ⟨_, ?_, isColimitCocone_splitAugmented D, fun Y _ F => ?_⟩
  · refine (ι₀_comp_assoc _ _).trans ?_
    rw [ι₀_nerveHomotopy_assoc]
    exact hD
  · simpa using! isColimitCocone_splitAugmented (D ≫ F)

end InfinityCat
