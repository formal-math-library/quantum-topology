import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.RestrictionDescent

/-!
# Descent to a small model

Sections descend along a map over the base along which all left fibrations are local, and along
an equivalence of quasicategories.

## Main results

* `InfinityCat.MarkedPair.descends_of_isLocalAlong`: descent from locality.
* `InfinityCat.MarkedPair.descends_of_isEquivalence`: descent along an equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.MarkedPair

variable {X S K L : SSet.{u}} [Quasicategory S] {q : X ⟶ S}

/-- **Sections descend along a map along which all left fibrations are local.** -/
theorem descends_of_isLocalAlong (hq : IsCoCartesianFibration q) (c : L ⟶ S) (a : K ⟶ L)
    (h : ∀ V : Over S, leftFibrations V.hom →
      IsLocalAlong (Over.homMk a : Over.mk (a ≫ c) ⟶ Over.mk c) V) :
    Descends q c a := by
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  refine descends_of_isEquivalence_coCartesianSectionsRestrict hq.1 c a ?_
  rw [← whiskerRight_fst c Δ[0]]
  exact isEquivalence_coCartesianSectionsRestrict_of_isLocalAlong hq c a fun z T =>
    h _ (leftFibrations_markedFamiliesProj hq _ T)

/-- Sections descend along an equivalence. -/
theorem descends_of_isEquivalence (hq : IsCoCartesianFibration q) (v : L ⟶ S) {a : K ⟶ L}
    (ha : IsEquivalence a) : Descends q v a := by
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  have := hq.1
  have := quasicategory_coCartesianSections_of_innerFibration q (fst L Δ[0] ≫ v)
  have := quasicategory_coCartesianSections_of_innerFibration q
    (a ▷ Δ[0] ≫ fst L Δ[0] ≫ v)
  exact descends_of_isEquivalence_coCartesianSectionsRestrict hq.1 v a
    (isEquivalenceOver_coCartesianSectionsRestrict_of_isEquivalence hq _ ha).isEquivalence

end InfinityCat.MarkedPair
