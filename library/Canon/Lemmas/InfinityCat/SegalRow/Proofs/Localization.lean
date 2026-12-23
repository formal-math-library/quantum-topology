import Canon.Lemmas.InfinityCat.Proofs.CatObjLocalization
import Canon.Lemmas.InfinityCat.ReplacementAdjunction
import Canon.Lemmas.InfinityCat.SegalRow.Proofs.Equivalence

/-!
# Infinity-categories are the localisation of complete Segal spaces

The infinity-category of infinity-categories is the localisation of the category of complete Segal
spaces at the levelwise weak equivalences, by the infinity-category of a complete Segal space.

## Main results

* `InfinityCat.isEquivalence_toSegalRow`: an infinity-category is that of its classifying diagram.
* `InfinityCat.isLocalizationAt_segalRow`: the localisation.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherFusion AdditionalLemmas AdditionalLemmas.SegalCompletion

namespace InfinityCat

/-- An infinity-category is equivalent to the infinity-category of its classifying diagram. -/
theorem isEquivalence_toSegalRow (X : CatObj.{u}) : CatObj.equivalences (toSegalRow.app X) := by
  have hX : HasFibrantRestrictions (simplicialRow.obj (classifying.obj X).obj) :=
    (InfinityTwo.isBifibrant_mapsTo (C := X.carrier)).hasFibrantRestrictions
  have hc := isCompleteSegalSpace_simplicialRow (classifying.obj X).property
  have : IsIso (toPoints X) := isIso_firstRowMap_toCoreDiagonal _
  exact (isEquivalence_of_isIso (toPoints X)).comp ((isEquivalence_firstRowMap_iff hX hc
    (hasFibrantRestrictions_replacement _) (isCompleteSegalSpace_replacement hc) _).2
      (isWeakEquivalence_replacementUnit_app_app _))

/-- **Infinity-categories are the localisation of complete Segal spaces** at the levelwise weak
equivalences. -/
theorem isLocalizationAt_segalRow : SSet.IsLocalizationAt
    (nerveEdges (levelwiseWeakEquivalences.{u} 1))
      (nerveMap segalRow ≫ CoherentNerve.ofNerve CatObj.{u}) :=
  have : (SimplicialNerve CatObj.{u}).Quasicategory := Straightening.quasicategory_catInfty
  isLocalizationAt_nerveMap_comp_of_zigzag CatObj.isLocalizationAt_ofNerve segalRow classifying
    (fun _ _ f hf => (isEquivalence_segalRow_map_iff f).2 hf)
    (fun X Y f hf K => (isEquivalence_iff_isWeakEquivalence_classifyingSegalSpace_map
      (C := X.carrier) (D := Y.carrier) f).1 hf (op K))
    toSegalHull fromSegalRow levelwiseWeakEquivalences_toSegalHull
      levelwiseWeakEquivalences_fromSegalRow toSegalRow (𝟙 _) isEquivalence_toSegalRow
        fun X => isEquivalence_of_isIso (𝟙 (segalRow.obj (classifying.obj X)).carrier)

end InfinityCat
