import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.LocalComplex
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.Single
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.Constant
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.DirectHypercohomology

/-!
# Direct images of the constant sheaf with its Frobenius map

Let `h` be a map that commutes with Frobenius maps, such that the derived direct image of an inverse
image is the given complex. Then the derived direct image of the constant sheaf is the constant
sheaf, with the same Frobenius map.

## Main result

* `FurtherNotions.WebsterWilliamson.nonempty_directPlus_constant_iso`
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson WebsterWilliamson WebsterWilliamson.FrobeniusSheaf

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- When the unit of an adjunction is invertible, so is a map whose adjoint is. -/
theorem isIso_of_homEquiv_symm {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) [IsIso adj.unit] {X : C} {Y : D} {f : X ⟶ R.obj Y}
    (h : IsIso ((adj.homEquiv _ _).symm f)) : IsIso f := by
  rw [← (adj.homEquiv _ _).apply_symm_apply f, adj.homEquiv_unit]
  infer_instance

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

variable {X I : TopCat.{0}} {φ : X ⟶ X} {χ : I ⟶ I} (h : X ⟶ I) (hh : φ ≫ h = h ≫ χ)

/-- The map from the constant sheaf to the direct image of the constant sheaf. -/
def constantDirect : constant χ ⟶ (directImage h hh).obj (constant φ) :=
  let adj := constantSheafAdj (Opens.grothendieckTopology I) (ModuleCat.{0} ℂ) isTerminalTop
  let adj' := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ) isTerminalTop
  { f := (adj.homEquiv (ModuleCat.of ℂ ℂ) _).symm (adj'.unit.app (ModuleCat.of ℂ ℂ))
    h := by
      let f : (constant χ).V ⟶ ((directImage h hh).obj (constant φ)).V :=
        (adj.homEquiv (ModuleCat.of ℂ ℂ) _).symm (adj'.unit.app (ModuleCat.of ℂ ℂ))
      have h₁ : adj.unit.app (ModuleCat.of ℂ ℂ) ≫ (ClassicalLanglands.globalSections ℂ I).map f =
          adj'.unit.app (ModuleCat.of ℂ ℂ) :=
        (adj.homEquiv_unit _ _ f).symm.trans ((adj.homEquiv _ _).apply_symm_apply _)
      have h₂ : adj'.unit.app (ModuleCat.of ℂ ℂ) ≫
          (ClassicalLanglands.globalSections ℂ X).map (constant φ).str =
            adj'.unit.app (ModuleCat.of ℂ ℂ) :=
        (adj'.homEquiv_unit _ _ _).symm.trans ((adj'.homEquiv _ _).apply_symm_apply _)
      have h₃ : (ClassicalLanglands.globalSections ℂ I).map
          ((directImage h hh).obj (constant φ)).str =
            (ClassicalLanglands.globalSections ℂ X).map (constant φ).str :=
        (Category.comp_id _).symm.trans ((Category.comp_id _).symm.trans
          (((directImageGlobalSectionsIso h hh).hom.app (constant φ)).h.trans
            ((Category.id_comp _).trans (Category.comp_id _))))
      refine (adj.homEquiv _ _).injective ((adj.homEquiv_naturality_right _ _).trans
        (Eq.trans ?_ (adj.homEquiv_naturality_right _ _).symm))
      exact (congrArg (· ≫ _) ((adj.homEquiv _ _).apply_symm_apply _)).trans (h₁.trans
        ((h₂.symm.trans (congrArg (_ ≫ ·) h₃.symm)).trans
          (congrArg (· ≫ _) ((adj.homEquiv _ _).apply_symm_apply _)).symm)) }

/-- This map is invertible when the direct image undoes the inverse image. -/
theorem isIso_constantDirect
    (hu : IsIso (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) h).unit) :
    IsIso (constantDirect h hh) := by
  let adj := constantSheafAdj (Opens.grothendieckTopology I) (ModuleCat.{0} ℂ) isTerminalTop
  let adj' := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ) isTerminalTop
  let p := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) h
  have h₁ : (pullbackConstantSheafIso ℂ h).hom.app (ModuleCat.of ℂ ℂ) =
      (p.homEquiv _ _).symm (constantDirect h hh).f :=
    leftAdjointUniq_comp_hom_app adj p adj' (ModuleCat.of ℂ ℂ)
  have h₂ : IsIso ((Endofunctor.Coalgebra.forget _).map (constantDirect h hh)) :=
    isIso_of_homEquiv_symm p
      (h₁ ▸ ((pullbackConstantSheafIso ℂ h).app (ModuleCat.of ℂ ℂ)).isIso_hom)
  exact isIso_of_reflects_iso _ (Endofunctor.Coalgebra.forget _)

instance : PreservesFiniteLimits (directImage h hh) := by
  have := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ)
    h).rightAdjoint_preservesLimits.{0, 0}
  have : PreservesFiniteLimits (directImage h hh ⋙ Endofunctor.Coalgebra.forget _) :=
    comp_preservesFiniteLimits (Endofunctor.Coalgebra.forget _)
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) h)
  exact ⟨fun J _ _ ↦
    have := reflectsLimitsOfShape_of_reflectsIsomorphisms (J := J)
      (G := Endofunctor.Coalgebra.forget (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) χ))
    preservesLimitsOfShape_of_reflects_of_preserves _ (Endofunctor.Coalgebra.forget _)⟩

/-- If the unit of inverse and direct image is invertible, the direct image of the constant sheaf is
the constant sheaf, with the same Frobenius map. -/
theorem nonempty_directPlus_constant_iso (hu : IsIso (directImageAdjunction ℂ h).unit) :
    Nonempty ((directPlus h hh).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ)) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj (constant χ)) := by
  have h₁ := isIso_constantDirect h hh (isIso_unit_of_derived
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) h) (directImageAdjunction ℂ h) hu)
  have h₂ : IsIso ((directImage h hh).toRightDerivedPlusSingle.app (constant φ)) :=
    isIso_toRightDerivedPlusSingle_of_isZero _ fun n hn ↦ by
      let U := Endofunctor.Coalgebra.forget (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) χ)
      obtain ⟨c, -⟩ := exists_forgetPlus_constant_iso φ
      obtain ⟨c', -⟩ := exists_forgetPlus_constant_iso χ
      have h₃ := (U.map_isZero (isZero_homology_single (constant χ) hn)).of_iso
        ((U.mapDerivedPlusHomologyIso n).symm.app _ ≪≫
          (DerivedCategory.Plus.homologyFunctor _ n).mapIso
            ((forgetPlusDirectImageIso h hh).app _ ≪≫
              (directImagePlus ℂ h).mapIso (c ≪≫ (pullConstantIso h).symm) ≪≫
                (asIso (directImageAdjunction ℂ h).unit).symm.app _ ≪≫ c'.symm) ≪≫
          (U.mapDerivedPlusHomologyIso n).app _)
      exact (IsZero.iff_id_eq_zero _).2 (U.map_injective (h₃.eq_of_src _ _))
  exact ⟨((DerivedCategory.Plus.singleFunctor _ 0).mapIso (asIso (constantDirect h hh)) ≪≫
    asIso ((directImage h hh).toRightDerivedPlusSingle.app (constant φ))).symm⟩

end FurtherNotions.WebsterWilliamson
