import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.PastedSquares
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassicalFibration

/-!
# Pairs of points over the algebras over an extension

Let `P` and `R` be prestacks in groupoids on `k`-algebras and `K` an algebra over `k`.  Morphisms
from `P'` and `R'`, prestacks on `K`-algebras, to the restrictions of `P` and `R` give one from the
product of `P'` and `R'` to the restriction of that of `P` and `R`.  It is compatible with morphisms
of the second components, and has an inverse if the two have one.

## Main results

* `DerivedGeometry.ClassicalPrestack.nonempty_prodSecondMap_comp_hom`.
* `DerivedGeometry.ClassicalPrestack.nonempty_prodLift_comp_restrictPair_hom`.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

open SatakeTheory.MainEquivalence (prodSecondMap)

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K]
  {P Q R : ClassicalPrestack k} {P' Q' R' : ClassicalPrestack K}

/-- Pairs of points over `K`-algebras are compatible with morphisms of the second components. -/
theorem nonempty_prodSecondMap_comp_hom
    {E : P'.toBasedCategory ⥤ᵇ (P.restrictField K).toBasedCategory}
    {S : Q'.toBasedCategory ⥤ᵇ (Q.restrictField K).toBasedCategory}
    {F : R'.toBasedCategory ⥤ᵇ (R.restrictField K).toBasedCategory}
    {a : Q.toBasedCategory ⥤ᵇ R.toBasedCategory} {a' : Q'.toBasedCategory ⥤ᵇ R'.toBasedCategory}
    (ea : Nonempty (a'.comp F ⟶ S.comp (restrictFieldMap K a))) :
    Nonempty ((prodSecondMap P' a').comp (restrictPair
        ((fiberProductFst P'.toFinal R'.toFinal).comp E)
          ((fiberProductSnd P'.toFinal R'.toFinal).comp F)) ⟶
      (restrictPair ((fiberProductFst P'.toFinal Q'.toFinal).comp E)
        ((fiberProductSnd P'.toFinal Q'.toFinal).comp S)).comp
          (restrictFieldMap K (prodSecondMap P a))) := by
  rw [comp_restrictPair, restrictPair_comp_prodLift]
  exact nonempty_hom_restrictPair ⟨𝟙 _⟩
    ⟨BasedCategory.whiskerLeft (fiberProductSnd P'.toFinal Q'.toFinal) ea.some⟩

/-- Inverses of two morphisms to restrictions to `K`-algebras give one of the morphism of pairs. -/
theorem nonempty_prodLift_comp_restrictPair_hom
    {E : P'.toBasedCategory ⥤ᵇ (P.restrictField K).toBasedCategory}
    {E' : (P.restrictField K).toBasedCategory ⥤ᵇ P'.toBasedCategory}
    {F : R'.toBasedCategory ⥤ᵇ (R.restrictField K).toBasedCategory}
    {F' : (R.restrictField K).toBasedCategory ⥤ᵇ R'.toBasedCategory}
    (e : Nonempty (E'.comp E ⟶ BasedFunctor.id _)) (f : Nonempty (F'.comp F ⟶ BasedFunctor.id _)) :
    Nonempty ((prodLift ((restrictFieldMap K (fiberProductFst P.toFinal R.toFinal)).comp E')
      ((restrictFieldMap K (fiberProductSnd P.toFinal R.toFinal)).comp F')).comp
        (restrictPair ((fiberProductFst P'.toFinal R'.toFinal).comp E)
          ((fiberProductSnd P'.toFinal R'.toFinal).comp F)) ⟶ BasedFunctor.id _) := by
  have h : Nonempty (restrictPair (restrictFieldMap K (fiberProductFst P.toFinal R.toFinal))
      (restrictFieldMap K (fiberProductSnd P.toFinal R.toFinal)) ⟶
        BasedFunctor.id ((P.prod R).restrictField K).toBasedCategory) := by
    refine ⟨homToRestrictField
      { app := fun y => FiberProductPoint.Hom.mk (𝟙 _) (𝟙 _) ?_
        naturality := fun y z φ => FiberProductPoint.Hom.ext ?_ ?_ } fun y => ⟨rfl, P.p.map_id _⟩⟩
    · have h := SatakeTheory.DerivedFoundations.prod_iso_hom (y : ScalarPoint K (P.prod R)).point
      exact (congrArg (· ≫ _) (P.p.map_id _)).trans ((Category.id_comp _).trans (h.trans
        ((Category.comp_id _).symm.trans (congrArg (eqToHom _ ≫ ·) (R.p.map_id _).symm))))
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  rw [comp_restrictPair]
  exact ⟨(nonempty_hom_restrictPair
    ⟨BasedCategory.whiskerLeft (restrictFieldMap K (fiberProductFst P.toFinal R.toFinal)) e.some⟩
    ⟨BasedCategory.whiskerLeft (restrictFieldMap K (fiberProductSnd P.toFinal R.toFinal))
      f.some⟩).some ≫ h.some⟩

end DerivedGeometry.ClassicalPrestack
