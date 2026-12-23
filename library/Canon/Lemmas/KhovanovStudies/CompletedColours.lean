/-
Complexes over the completed dotted Temperley-Lieb category among colours.
-/
import Canon.FoamCategories.Kirby.BandSum.Complexes
import Canon.Lemmas.KhovanovStudies.CompletedComplexes

/-!
# Complexes of completed colours

The completion `cdTL` of the dotted Temperley-Lieb category is the idempotent completion of its
additive closure, the annular category.  Its bounded complexes up to homotopy are among the
ind-objects of `FoamCat.ComplexColour`, as direct summands of complexes of colours.

## Main results

* `KhovanovStudies.exists_fullyFaithful_ind_completedColour`: the fully faithful embedding.
* `KhovanovStudies.exists_retract_completedColour`: the summands.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

namespace KhovanovStudies

open FoamCat

variable (k : Type) [CommRing k]

/-- **Bounded complexes over `cdTL` are colours**: their homotopy category embeds fully
faithfully in the ind-objects of complexes of colours, and there the complexes over the annular
category are themselves. -/
theorem exists_fullyFaithful_ind_completedColour :
    ∃ F : BoundedHomotopyCategory (Karoubi (AnnularBarNatan k)) ⥤ Ind (ComplexColour k),
      F.Full ∧ F.Faithful ∧
        Nonempty
          (boundedKaroubiMap (AnnularBarNatan k) ⋙ F ≅ Ind.yoneda (C := ComplexColour k)) :=
  exists_fullyFaithful_ind_boundedKaroubi (AnnularBarNatan k)

/-- Every bounded complex over `cdTL` is a direct summand of a complex of colours. -/
theorem exists_retract_completedColour
    (K : BoundedHomotopyCategory (Karoubi (AnnularBarNatan k))) :
    ∃ (X : ComplexColour k) (s : K ⟶ (boundedKaroubiMap (AnnularBarNatan k)).obj X)
      (r : (boundedKaroubiMap (AnnularBarNatan k)).obj X ⟶ K), s ≫ r = 𝟙 K :=
  exists_retract_boundedKaroubiMap (AnnularBarNatan k) K

end KhovanovStudies
