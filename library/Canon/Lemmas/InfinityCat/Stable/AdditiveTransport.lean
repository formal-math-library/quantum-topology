import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Maps of stable infinity-categories preserving colimits are additive

A map of stable infinity-categories that preserves colimits of small discrete diagrams preserves
binary coproducts on homotopy categories, so is additive there.

## Main result

* `InfinityCat.additive_mapHo_of_preservesDiscrete`
-/

universe w u

open CategoryTheory SSet Simplicial Limits

noncomputable section

namespace InfinityCat

variable {C D : SSet.{u}}

/-- **Additivity on homotopy categories.** -/
theorem additive_mapHo_of_preservesDiscrete [UnivLE.{w, u}] (hC : SSet.IsStableCategory C)
    (hD : SSet.IsStableCategory D) [Quasicategory C] (hCc : SSet.IsCocomplete.{w} C) {F : C ⟶ D}
    (hF : ∀ S : Type u, Small.{w} S → PreservesColimitsOfShape (DiscreteDiagram.sset S) F) :
    letI : Preadditive ((truncation 2).obj C).HomotopyCategory := hoPreadditive hC
    letI : Preadditive ((truncation 2).obj D).HomotopyCategory := hoPreadditive hD
    (SegalFibration.mapHo F).Additive := by
  have := hD.quasicategory
  let : Preadditive ((truncation 2).obj C).HomotopyCategory := hoPreadditive hC
  let : Preadditive ((truncation 2).obj D).HomotopyCategory := hoPreadditive hD
  have : HasBinaryBiproducts ((truncation 2).obj C).HomotopyCategory :=
    let : Preadditive (hoFunctor.obj C) := hoPreadditive hC
    hasBinaryBiproducts_hoFunctor hC
  have : HasZeroObject ((truncation 2).obj C).HomotopyCategory :=
    hasZeroObject_hoFunctor hC.exists_zero
  have : HasZeroObject ((truncation 2).obj D).HomotopyCategory :=
    hasZeroObject_hoFunctor hD.exists_zero
  have := DiscreteDiagram.preservesCoproducts F hCc hF (ULift.{w} WalkingPair)
  have : Limits.PreservesColimitsOfShape (Discrete WalkingPair) (SegalFibration.mapHo F) :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{w}) _
  have := DiscreteDiagram.preservesCoproducts F hCc hF (ULift.{w} PEmpty.{1})
  have : Limits.PreservesColimitsOfShape (Discrete.{0} PEmpty) (SegalFibration.mapHo F) :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{w}) _
  have : (SegalFibration.mapHo F).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_initial_object
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (SegalFibration.mapHo F)
  exact Functor.additive_of_preservesBinaryBiproducts _

end InfinityCat
