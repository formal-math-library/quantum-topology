import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.Existence
import Canon.Lemmas.InfinityCat.PrLLimits.ProductPresentable
import Canon.Lemmas.LanglandsStatement.Proofs.SurjectionFamilyPresentable
import Canon.Lemmas.LanglandsStatement.RestrictionFamilyTransfer
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# The colimit of a family of restrictions

A diagram over the non-empty finite sets with presentable values whose restrictions have left
adjoints is a family in `Pr^L`.  Its colimit is its infinity-category of Cartesian sections, that
is, the limit of the restrictions (Lurie, *Higher topos theory*, Corollary 5.5.3.4 and
Theorem 5.5.3.18).

## Main results

* `LanglandsStatement.surjectionBase_hom_ext`: maps to the base are determined by edges.
* `LanglandsStatement.exists_isPresentable_fibre_restrictionFamily`: presentable fibres.
* `LanglandsStatement.exists_isFamilyColimit_restrictionFamily`: the colimit.
-/

universe w u

open CategoryTheory SSet Simplicial Limits Opposite

noncomputable section

namespace LanglandsStatement

open InfinityCat InfinityCat.Monadicity

/-- The underlying simplicial set of a quasicategory is a quasicategory. -/
local instance quasicategory_qcatColimit (E : SSet.QCat.{u + 1}) : Quasicategory E.obj :=
  E.property

/-- Maps into the base of the families over surjections are determined by their values on
edges. -/
theorem surjectionBase_hom_ext {Z : SSet.{u + 1}} {f g : Z ⟶ surjectionBase.{u}}
    (h : ∀ z : Z _⦋1⦌, f.app _ z = g.app _ z) : f = g := by
  refine opEquivalence.fullyFaithfulFunctor.map_injective
    ((cancel_mono (opFunctorCompOpFunctorIso.hom.app (nerve SurjectionIndex.{u}))).1
      (nerve_hom_ext_of_edges fun z => ?_))
  obtain ⟨z, rfl⟩ := opObjEquiv.symm.surjective z
  exact congrArg (fun x => (opFunctorCompOpFunctorIso.hom.app (nerve SurjectionIndex.{u})).app _
    (opObjEquiv.symm x)) (h z)

variable {D : SurjectionIndex.{u} ⥤ SSet.{u + 1}}

/-- The fibres of a family with presentable values are presentable. -/
theorem exists_isPresentable_fibre_restrictionFamily (hD : ∀ I, Quasicategory (D.obj I))
    (hDp : ∀ I, InfinityCat.IsPresentable.{w} (D.obj I)) (s : (surjectionBase.{u}) _⦋0⦌) :
    ∃ _ : Quasicategory (fibre (restrictionFamily.proj D) s : SSet.{u + 1}),
      InfinityCat.IsPresentable.{w} (fibre (restrictionFamily.proj D) s : SSet.{u + 1}) := by
  obtain ⟨I, rfl⟩ := exists_eq_objVertex s
  have hF := quasicategory_fibre_restrictionFamily hD (opObjEquiv.symm (objVertex I))
  obtain ⟨e, -⟩ := exists_iso_fibre_restrictionFamily D I
  let c : Fan fun _ : PUnit.{1} => D.obj I := Fan.mk _ fun _ => e.inv
  have : Quasicategory c.pt := hF
  exact ⟨hF, isPresentable_of_isLimit_fan.{w} (c := c)
    (Fan.IsLimit.mk c (fun t => t.proj PUnit.unit ≫ e.hom)
      (fun t _ => (Category.assoc _ _ _).trans
        ((congrArg (t.proj PUnit.unit ≫ ·) e.hom_inv_id).trans (Category.comp_id _)))
      fun t m hm => (Iso.comp_inv_eq e).1 (hm PUnit.unit))
    fun _ => hDp I⟩

/-- **The colimit of a family of restrictions in `Pr^L`** is its
infinity-category of Cartesian sections. -/
theorem exists_isFamilyColimit_restrictionFamily (hD : ∀ I, Quasicategory (D.obj I))
    (hDp : ∀ I, InfinityCat.IsPresentable.{u} (D.obj I))
    (hl : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
      ∃ l : (⟨D.obj J, hD J⟩ : SSet.QCat.{u + 1}) ⟶ ⟨D.obj I, hD I⟩,
        Nonempty (InfinityCat.Adjunction l (ObjectProperty.homMk (D.map f) :
          (⟨D.obj I, hD I⟩ : SSet.QCat.{u + 1}) ⟶ ⟨D.obj J, hD J⟩))) :
    ∃ (C : SSet.QCat.{u + 1}) (j : restrictionFamily D ⟶ C.obj),
      IsFamilyColimit.{u} (restrictionFamily.proj D) j := by
  have hS : (surjectionBase.{u}).Quasicategory := SSet.JoyalHorn.quasicategory_op
  have := innerFibration_restrictionFamily_proj hD
  have hR : (restrictionFamily D).Quasicategory :=
    quasicategory_of_innerFibration (restrictionFamily.proj D)
  have hfib := exists_isPresentable_fibre_restrictionFamily hD hDp
  have hsect := exists_isPresentable_cartesianSections_surjectionBase
    (isCoCartesianFibration_restrictionFamily_proj hD hl) hfib
    (fun s t f T hT => preservesSmallColimits_restrictionFamily_transport hD s t f
      (hfib s).choose (hfib t).choose T hT)
  exact exists_isFamilyColimit (S := ⟨surjectionBase.{u}, hS⟩) (R := ⟨restrictionFamily D, hR⟩)
    (p := restrictionFamily.proj D) (fun _ _ _ h => surjectionBase_hom_ext h)
    (isCoCartesianFibration_restrictionFamily_proj hD hl) hfib
    (fun s t f T hT => preservesSmallColimits_restrictionFamily_transport hD s t f
      (hfib s).choose (hfib t).choose T hT)
    hsect.1 hsect.2 (fun E hE => have := E.property; hasColimitsOfShape_surjectionBase hE)
    (fun E hE L hL => have := E.property
      have := (cartesianSectionsQCat (restrictionFamily.proj D)).property
      preservesColimitsOfShape_surjectionBase hL)

end LanglandsStatement

end
