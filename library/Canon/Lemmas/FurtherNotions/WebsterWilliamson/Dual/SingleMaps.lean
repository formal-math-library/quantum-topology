import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ShiftedExtensions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SquareMaps

/-!
# Maps of exact functors at objects in one degree

At an object in one degree a map of exact functors is given by its value at the object, and the
identity of the derived category is the functor that the identity induces.

## Main results

* `FurtherNotions.WebsterWilliamson.mapDerivedPlus_app_comp_shiftSingleIso`: maps of exact functors.
* `FurtherNotions.WebsterWilliamson.mapDerivedPlusId_app_shift_single`: the identity.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] (s : ℤ) (V : A)

/-- A map of exact functors at an object in one degree. -/
theorem mapDerivedPlus_app_comp_shiftSingleIso {F G : A ⥤ B} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (α : F ⟶ G) :
    (NatTrans.mapDerivedPlus α).app (((Plus.singleFunctor A 0).obj V)⟦s⟧) ≫
        (shiftSingleIso G s V).hom =
      (shiftSingleIso F s V).hom ≫ ((Plus.singleFunctor B 0).map (α.app V))⟦s⟧' := by
  have h₁ := NatTrans.shift_app_comm (NatTrans.mapDerivedPlus α) s ((Plus.singleFunctor A 0).obj V)
  have h₂ := congrArg (shiftFunctor _ s).map (mapDerivedPlus_app_comp_singlePlusIso V α)
  rw [Functor.map_comp, Functor.map_comp] at h₂
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

instance : NatTrans.CommShift (Functor.mapDerivedId (A := A)).hom ℤ := by
  let i : (𝟭 A).mapHomologicalComplex (ComplexShape.up ℤ) ⟶ 𝟭 (CochainComplex A ℤ) :=
    { app K := 𝟙 K
      naturality _ _ f := (Category.comp_id f).trans (Category.id_comp f).symm }
  have : NatTrans.CommShift i ℤ := by
    refine ⟨fun n ↦ NatTrans.ext (funext fun K ↦ HomologicalComplex.hom_ext _ _ fun m ↦ ?_)⟩
    simp only [NatTrans.comp_app, Functor.commShiftIso_id_hom_app]
    rfl
  apply CochainComplex.commShift_of_whiskerLeft_Q
  rw [show Functor.whiskerLeft Q (Functor.mapDerivedId (A := A)).hom =
      (𝟭 A).mapDerivedCategoryFactors.hom ≫ Functor.whiskerRight i Q ≫ (Functor.leftUnitor Q).hom ≫
        (Functor.rightUnitor Q).inv from
    NatTrans.ext (funext fun K ↦ (WebsterWilliamson.mapDerivedId_app_Q K).trans
      ((congrArg (_ ≫ ·) ((congrArg₂ (· ≫ ·) (Q.map_id K) (Category.comp_id _)).trans
        (Category.comp_id _))).trans (Category.comp_id _)).symm)]
  infer_instance

instance : NatTrans.CommShift (Functor.mapDerivedPlusId A).hom ℤ := by
  apply commShift_of_whiskerRight_faithful _ Plus.ι
  rw [show Functor.whiskerRight (Functor.mapDerivedPlusId A).hom Plus.ι =
      (mapDerivedPlusι (𝟭 A)).hom ≫ Functor.whiskerLeft Plus.ι Functor.mapDerivedId.hom ≫
        (Functor.rightUnitor _).hom ≫ (Functor.leftUnitor _).inv from
    NatTrans.ext (funext fun X ↦ (ι_map_mapDerivedPlusId_app X).trans
      ((Category.id_comp _).trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
        (Category.comp_id _))).symm)]
  infer_instance

theorem mapDerivedPlusId_app_single :
    (Functor.mapDerivedPlusId A).hom.app ((Plus.singleFunctor A 0).obj V) =
      (singlePlusIso (𝟭 A)).hom.app V := by
  refine Plus.ι.map_injective ((ι_map_mapDerivedPlusId_app _).trans (Eq.trans ?_
    (ι_map_singlePlusIso (𝟭 A) V).symm))
  have h : (singleComplexIso (𝟭 A) V).hom = 𝟙 _ := HomologicalComplex.to_single_hom_ext
    ((singleComplexIso_hom_f (𝟭 A) V).trans (Iso.hom_inv_id _))
  refine (WebsterWilliamson.mapDerivedId_app_Q _).trans (Eq.trans ?_
    (congrArg (_ ≫ ·) ((congrArg Q.map h).trans (Q.map_id _))).symm)
  exact (Category.comp_id _).symm

/-- The identity of the derived category at an object in one degree. -/
theorem mapDerivedPlusId_app_shift_single :
    (Functor.mapDerivedPlusId A).hom.app (((Plus.singleFunctor A 0).obj V)⟦s⟧) =
      (shiftSingleIso (𝟭 A) s V).hom := by
  have h₁ := NatTrans.shift_app_comm (Functor.mapDerivedPlusId A).hom s
    ((Plus.singleFunctor A 0).obj V)
  rw [Functor.commShiftIso_id_hom_app, mapDerivedPlusId_app_single] at h₁
  exact (Category.comp_id _).symm.trans h₁.symm

end FurtherNotions.WebsterWilliamson
