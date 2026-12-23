import Canon.Lemmas.DerivedGeometry.SimplicialModules.FibreLocalisation
import Canon.Lemmas.DerivedGeometry.SimplicialModules.SheafDetection
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.InfinityCat.LocalizationEquivalence

/-!
# The fibre of the family is a localisation of the tuples over an algebra

## Main results

* `DerivedGeometry.FurtherTheory.isLocalizationAt_tuplesUnit`: the tuples with one position
  over a simplicial algebra localise at the vertical quasi-isomorphisms to the fibre of the family.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization SimplicialDifferential DerivedGeometry.SimplicialModuleTuple

noncomputable section

namespace DerivedGeometry.FurtherTheory

variable {k : Type u} [CommRing k] (A : SimplicialObject (CommAlgCat.{u} k))

/-- The fibre of the family over an algebra and one position is a localisation of the tuples
there. -/
theorem isLocalizationAt_tuplesUnit :
    IsLocalizationAt
      (nerveEdges ((verticalQuasiIso k).inverseImage
        (Functor.Fiber.fiberInclusion : (base k).Fiber (singleBase A) ⥤ _)))
      (fibreUnit A) := by
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  have : Quasicategory ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗
      NFin.{u + 1}) := quasicategory_of_iso (asIso (nerveBase k))
  have : InnerFibration (simplicialModuleFamilyProj k) :=
    (isCoCartesianFibration_of_isStableVertical k (isStableVertical_verticalQuasiIso k)).1
  have : Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  have : Quasicategory (relativeLocalization (proj k) (quasiIsoEdges k)) :=
    inferInstanceAs (Quasicategory (simplicialModuleFamily k))
  have hedges : nerveEdges (verticalQuasiIso k) = verticalClass (proj k) (quasiIsoEdges k) :=
    funext fun x => propext (nerveEdges_verticalQuasiIso_iff k x)
  have hL : IsLocalizationAt (nerveEdges (verticalQuasiIso k))
      (relativeLocalization.unit (proj k) (quasiIsoEdges k)) :=
    hedges ▸ isLocalizationAt_relativeLocalization_unit _ _
  let q : simplicialModuleFamily k ⟶
      nerve (SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}) :=
    simplicialModuleFamilyProj k ≫ inv (nerveBase k)
  have hLq : relativeLocalization.unit (proj k) (quasiIsoEdges k) ≫ q = nerveMap (base k) := by
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ inv (nerveBase k)) (unit_comp_proj (k := k)))).trans ?_
    rw [← nerveMap_base_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  let i : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1} := singleBase A
  have hloc := isLocalizationAt_fibreLift (fun X {i} f => X.exists_isStronglyCocartesian f)
    (isStableVertical_verticalQuasiIso k) hLq hL i
  have hv : (inv (nerveBase k)).app (op ⦋0⦌) (fibreVertex A) = nerveEquiv.symm i :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id (nerveBase k)) (op ⦋0⦌)) _
  let j : (fibre q (nerveEquiv.symm i) : SSet.{u + 1}) ⟶
      (fibre (simplicialModuleFamilyProj k) (fibreVertex A) : SSet.{u + 1}) :=
    Subcomplex.lift (fibre q (nerveEquiv.symm i)).ι (range_le_fibre _ _ _ (by
      refine (cancel_mono (inv (nerveBase k))).1 ?_
      refine (Category.assoc _ _ _).trans ?_
      exact (fibre_ι_comp q (nerveEquiv.symm i)).trans
        ((congrArg SSet.const hv.symm).trans (const_comp _ _).symm)))
  let j' : (fibre (simplicialModuleFamilyProj k) (fibreVertex A) : SSet.{u + 1}) ⟶
      (fibre q (nerveEquiv.symm i) : SSet.{u + 1}) :=
    Subcomplex.lift (fibre (simplicialModuleFamilyProj k) (fibreVertex A)).ι
      (range_le_fibre _ _ _ (by
        refine (Category.assoc _ _ _).symm.trans ?_
        rw [fibre_ι_comp, const_comp]
        exact congrArg SSet.const hv))
  have : IsIso j := ⟨j', (cancel_mono (fibre q (nerveEquiv.symm i)).ι).1
      ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (Subcomplex.lift_ι _ _)).trans
        ((Subcomplex.lift_ι _ _).trans (Category.id_comp _).symm))),
    (cancel_mono (fibre (simplicialModuleFamilyProj k) (fibreVertex A)).ι).1
      ((Category.assoc _ _ _).trans ((congrArg (j' ≫ ·) (Subcomplex.lift_ι _ _)).trans
        ((Subcomplex.lift_ι _ _).trans (Category.id_comp _).symm)))⟩
  have hj : fibreLift hLq i ≫ j = fibreUnit A := by
    refine (cancel_mono (fibre (simplicialModuleFamilyProj k) (fibreVertex A)).ι).1 ?_
    exact (Category.assoc _ _ _).trans ((congrArg (fibreLift hLq i ≫ ·)
      (Subcomplex.lift_ι _ _)).trans ((fibreLift_ι hLq i).trans (Subcomplex.lift_ι _ _).symm))
  have : InnerFibration q :=
    (exists_fibre_localization (fun X {i} f => X.exists_isStronglyCocartesian f)
      (isStableVertical_verticalQuasiIso k) hLq hL).1.1
  have : Quasicategory (fibre q (nerveEquiv.symm i) : SSet.{u + 1}) :=
    quasicategory_fibre q (nerveEquiv.symm i)
  exact hj ▸ isLocalizationAt_comp_of_isEquivalence hloc (isEquivalence_of_isIso j)

end DerivedGeometry.FurtherTheory

end
