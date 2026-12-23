import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.LoopCalculus
import Canon.Lemmas.Links2.ModuleCategory.Regular

/-!
# Generators of bimodule categories

The proofs say that a 2-morphism of the Morita theory of braided tensor categories has a generator
on the right, or on the left, if it is given by a bimodule category that is free of rank one on this
side. This is the case exactly when the bimodule category is regular on this side. Every 2-morphism
is given by a bimodule category (`BraidedDualizability.LevelOne.exists_twoMor_eq`).

## Main results

* `Published2.Links.ModuleCategory.hasRightGenerator_iff`
* `Published2.Links.ModuleCategory.hasLeftGenerator_iff`
-/

open CategoryTheory MonoidalCategory PrTensor HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability BraidedDualizability.LevelOne BraidedDualizability.Reading

universe v u w w' u'

namespace Published2.Links.ModuleCategory

open Published2.ModuleCategory

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}
  {i j : (oneLabels P).Bicat C₀} {f g : i ⟶ j}

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction in
/-- The 2-morphism of a bimodule category has a right generator exactly when the right module
category is regular. -/
theorem hasRightGenerator_iff (M : S.Two ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)) :
    HasRightGenerator P (twoMor P C₀ M) ↔
      IsRegular ((oneLabels P).label C₀ g).1.carrierᴹᵒᵖ M.1.carrier :=
  Iff.trans ⟨fun h => h.generator rfl, fun h => ⟨M, rfl, h⟩⟩ (isRegular_mop_iff _ _).symm

/-- The 2-morphism of a bimodule category has a left generator exactly when the left module category
is regular. -/
theorem hasLeftGenerator_iff (M : S.Two ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)) :
    HasLeftGenerator P (twoMor P C₀ M) ↔
      IsRegular ((oneLabels P).label C₀ f).1.carrier M.1.carrier :=
  Iff.trans ⟨fun h => h.generator rfl, fun h => ⟨M, rfl, h⟩⟩ (isRegular_iff _ _).symm

end Published2.Links.ModuleCategory
