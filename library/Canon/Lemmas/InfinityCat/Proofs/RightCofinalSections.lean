import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.CofinalOpposite
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Restriction of coCartesian sections along right cofinal maps

Left fibrations are local along right cofinal maps, so restriction of coCartesian sections along
one is an equivalence.

## Main results

* `InfinityCat.IsRightCofinal.isEquivalence_coCartesianSectionsRestrict`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {X S K L Z : SSet.{u}} {q : X ⟶ S}

/-- **Restriction of coCartesian sections along a right cofinal map is an equivalence.** -/
theorem IsRightCofinal.isEquivalence_coCartesianSectionsRestrict [Quasicategory S]
    [Quasicategory Z] (hq : IsCoCartesianFibration q) {j : K ⟶ L} (hj : IsRightCofinal j)
    (g : L ⊗ Z ⟶ S) : IsEquivalence (coCartesianSectionsRestrict q g j) := by
  have h : IsEquivalence (coCartesianSectionsRestrict q ((𝟙 L) ▷ Z ≫ g) j) := by
    refine isEquivalence_coCartesianSectionsRestrict_of_isLocalAlong (χ := g) hq (𝟙 L) j
      fun z T => ?_
    have hp := leftFibrations_markedFamiliesProj hq (lift (𝟙 L) (SSet.const z) ≫ g) T
    have := hp.kanComplex_mapOver (𝟙 L)
    have := hp.kanComplex_mapOver j
    rw [isLocalAlong_iff_isEquivalence_precomp]
    have e := (isEquivalence_iff_isWeakEquivalence _).2
      (Export.isWeakEquivalence_of_isHomotopyEquivalence (hj.isHomotopyEquivalence_restrict hp))
    have key : ∀ (p : K ⟶ L) (hpe : j ≫ 𝟙 L = p), p = j → IsEquivalence
        (mapOver.precomp j hpe (markedFamiliesProj q (lift (𝟙 L) (SSet.const z) ≫ g) T)) := by
      rintro _ hpe rfl
      exact e
    exact key _ rfl (Category.comp_id j)
  rw [id_whiskerRight, Category.id_comp] at h
  exact h

end InfinityCat
