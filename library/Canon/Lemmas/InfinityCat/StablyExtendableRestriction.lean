import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestriction
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction

/-!
# An equivalence of restriction extends coCartesian sections stably

If restriction of coCartesian sections along a monomorphism is an equivalence, with parameters in
a quasicategory, then coCartesian sections extend stably from its image at every vertex of the
parameters.  This turns a descent theorem into the hypothesis of locality.

## Main results

* `InfinityCat.isStablyExtendable_of_isEquivalence_restrict`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MarkedPair

variable {X S K L Z : SSet.{u}} {q : X ⟶ S}

/-- **If restriction of coCartesian sections along a monomorphism is an equivalence, coCartesian
sections extend stably from its image**, at every parameter. -/
theorem isStablyExtendable_of_isEquivalence_restrict [Quasicategory S] [Quasicategory Z]
    (hq : IsCoCartesianFibration q) (i : K ⟶ L) [Mono i] (g : L ⊗ Z ⟶ S)
    (h : IsEquivalence (coCartesianSectionsRestrict q g i)) (z : Z _⦋0⦌) :
    IsStablyExtendable q (Subcomplex.range i) (Set.univ : Set (L _⦋1⦌))
      (lift (𝟙 L) (SSet.const z) ≫ g) := by
  have := hq.1
  have hR := h.isEquivalenceOver hq.isCoCartesianFibration_familiesProj
    hq.isCoCartesianFibration_familiesProj (coCartesianSectionsRestrict_proj q g i)
  have : InnerFibration (coCartesianSectionsProj q g) := innerFibration_familiesProj hq.1
  have : InnerFibration (coCartesianSectionsProj q (i ▷ Z ≫ g)) := innerFibration_familiesProj hq.1
  refine MarkedPair.extends_iff_isStablyExtendable.1
    ((isEquivalence_restrict_iff_extends hq rfl (whiskerLeft_sectionFamily_of_pre ?_)).1
      (hR.isEquivalence_fibreMap z))
  rw [fibreMap, Subcomplex.lift_ι_assoc, Category.assoc, coCartesianSectionsRestrict,
    Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst, Category.assoc, Category.assoc]

end InfinityCat
