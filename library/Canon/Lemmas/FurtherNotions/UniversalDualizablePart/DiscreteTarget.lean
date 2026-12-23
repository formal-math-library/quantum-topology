import Canon.HigherCat.ModelObject
import Canon.Lemmas.CobordismGeneral.Localisation.DiagramTwoCells
import Canon.Lemmas.HigherCat.DiscreteObject
import Canon.Lemmas.InfinityCat.LocalizationEquivalence

/-!
# Coherent functors to diagrams of sets

In a model of (∞,n)-categories, coherent transformations between diagrams are more than the strict
ones.  When the target is a diagram of sets, they are the same: every coherent transformation to it
comes from exactly one strict transformation.

## Main results

* `FurtherNotions.bijective_diagramFunctor_map_discreteObject`: the bijection.
-/

universe u

open CategoryTheory InfinityCat HigherCat HigherCat.InftyNCat CobordismGeneral.Localisation

namespace FurtherNotions

/-- In a model of (∞,n)-categories, every coherent transformation from a diagram of (∞,n)-categories
to a diagram of sets comes from exactly one strict transformation. -/
theorem bijective_diagramFunctor_map_discreteObject {n : ℕ} {C : SSet.{u + 1}}
    {L : nerve (InftyNCat.{u} n) ⟶ C} (hL : IsModel L) {J : Type} [SmallCategory J]
    (A : J ⥤ InftyNCat.{u} n) (S : J ⥤ Type u) :
    Function.Bijective ((diagramFunctor J L).map : (A ⟶ S ⋙ discreteObject n) → _) := by
  obtain ⟨CSS, e, he, rfl⟩ := hL
  let L' : nerveQCat (InftyNCat.{u} n) ⟶ (⟨C, he.2.1⟩ : SSet.QCat.{u + 1}) :=
    ObjectProperty.homMk (CSS.loc ≫ e)
  exact bijective_diagramFunctor_map (W := levelwiseWeakEquivalences n) L'
    (isLocalizationAt_comp_of_isEquivalence CSS.isLocalization he) toDiscreteObject
    isInvertedBy_componentSet A fun _ => isIso_toDiscreteObject_app _

end FurtherNotions
