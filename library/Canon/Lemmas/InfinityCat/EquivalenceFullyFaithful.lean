import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.MappingClasses

/-!
# Equivalences of quasicategories are fully faithful

Composition with an equivalence is an equivalence of the quasicategories of maps out of any
simplicial set, so it is bijective on the morphisms between constant maps in their homotopy
categories, which are the homotopy classes of maps into mapping spaces.

## Main results

* `InfinityCat.IsEquivalence.isFullyFaithful_mapSpace`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

/-- An equivalence of quasicategories induces homotopy equivalences of mapping spaces. -/
theorem IsEquivalence.isFullyFaithful_mapSpace {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] {F : C ⟶ D} (hF : IsEquivalence F) : IsFullyFaithful F :=
  isFullyFaithful_of_bijective F fun K _ _ => by
    have := isEquivalence_hoFunctor_map (hF.ihom_map K)
    let L := Truncated.mapHomotopyCategory ((truncation 2).map (MappingClass.postcomp (K := K) F))
    have : L.IsEquivalence := this
    exact ⟨L.map_injective, L.map_surjective⟩

end InfinityCat
