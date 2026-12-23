import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestack
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.PairFunctors
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.LocalClasses

/-!
# Classes of sheaves at pairs of maps

A class of sheaves on a product of prestacks in groupoids has a value at each pair of maps to the
factors, the pullback along the map to the product.  It depends on the maps up to isomorphism.

## Main definitions

* `LanglandsSpectral.RankOne.pairValue c F G`: the value of `c` at `(F, G)`.

## Main results

* `LanglandsSpectral.RankOne.pairValue_congr`: isomorphic maps.
* `LanglandsSpectral.RankOne.pullbackClass_pairValue`: inverse images.
* `LanglandsSpectral.RankOne.pairValue_comp`: composites of the second map.
* `LanglandsSpectral.RankOne.pairValue_comp_product`: classes that are multiplicative in the second
  component.
-/

universe u

open CategoryTheory SSet DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack
open SatakeTheory.MainEquivalence (prodSecondMap)

noncomputable section

namespace LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k] {T Z W Y Y' : ClassicalPrestack k}

attribute [local instance] DivisionRing.toRatAlgebra

/-- **Isomorphic maps** pull classes back alike. -/
theorem pullbackClass_toPrestackMap_congr {F G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    (h : Nonempty (F ⟶ G)) : pullbackClass (toPrestackMap F) = pullbackClass (toPrestackMap G) :=
  pullbackClass_eq_of_areNaturallyEquivalentOver (areNaturallyEquivalentOver_toPrestackMap h.some)

/-- The value of a class on `T × Z` at a pair of maps to `T` and `Z`. -/
def pairValue (c : SheafClasses (T.prod Z).toPrestack) (F : Y.toBasedCategory ⥤ᵇ T.toBasedCategory)
    (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) : SheafClasses Y.toPrestack :=
  pullbackClass (toPrestackMap (prodLift F G)) c

variable (c : SheafClasses (T.prod Z).toPrestack)

/-- The value depends on the maps up to isomorphism. -/
theorem pairValue_congr {F F' : Y.toBasedCategory ⥤ᵇ T.toBasedCategory}
    {G G' : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} (hF : Nonempty (F ⟶ F'))
    (hG : Nonempty (G ⟶ G')) : pairValue c F G = pairValue c F' G' :=
  congrArg (fun t : SheafClasses (T.prod Z).toPrestack →* SheafClasses Y.toPrestack => t c)
    (pullbackClass_toPrestackMap_congr (nonempty_hom_prodLift hF hG))

/-- **Inverse images** of values are the values at the composites. -/
theorem pullbackClass_pairValue (H : Y'.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (F : Y.toBasedCategory ⥤ᵇ T.toBasedCategory) (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    pullbackClass (toPrestackMap H) (pairValue c F G) = pairValue c (H.comp F) (H.comp G) := by
  rw [pairValue, pullbackClass_pullbackClass, ← toPrestackMap_comp]
  rfl

/-- **Composites** of the second map are values of the inverse image of the class. -/
theorem pairValue_comp (a : W.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (F : Y.toBasedCategory ⥤ᵇ T.toBasedCategory) (y : Y.toBasedCategory ⥤ᵇ W.toBasedCategory) :
    pairValue c F (y.comp a) =
      pairValue (pullbackClass (toPrestackMap (prodSecondMap T a)) c) F y := by
  have e : prodLift F (y.comp a) = (prodLift F y).comp (prodSecondMap T a) := rfl
  rw [pairValue, e, toPrestackMap_comp, ← pullbackClass_pullbackClass, pairValue]

variable {c}

/-- The value at a **product** of maps, for a class that is multiplicative in the second
component. -/
theorem pairValue_comp_product {m : (Z.prod Z).toBasedCategory ⥤ᵇ Z.toBasedCategory}
    (h : pullbackClass (toPrestackMap (prodSecondMap T m)) c =
      pullbackClass (toPrestackMap (prodSecondMap T (fiberProductFst Z.toFinal Z.toFinal))) c *
        pullbackClass (toPrestackMap (prodSecondMap T (fiberProductSnd Z.toFinal Z.toFinal))) c)
    (F : Y.toBasedCategory ⥤ᵇ T.toBasedCategory) (H : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory)
    (A B : Y'.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    pairValue c F (H.comp ((prodLift A B).comp m)) =
      pairValue c F (H.comp A) * pairValue c F (H.comp B) := by
  change pairValue c F ((prodLift (H.comp A) (H.comp B)).comp m) = _
  rw [pairValue_comp, h]
  exact (map_mul _ _ _).trans (congrArg₂ (· * ·)
    (pairValue_comp c _ F (prodLift (H.comp A) (H.comp B))).symm
    (pairValue_comp c _ F (prodLift (H.comp A) (H.comp B))).symm)

end LanglandsSpectral.RankOne

end
