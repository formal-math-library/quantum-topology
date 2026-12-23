import Canon.Lemmas.GeometricCanonicalBasis.ModulePullback
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory

/-!
# Sheaves of modules form a Grothendieck abelian category

For a sheaf of rings on a site whose objects lie one universe above its morphisms, such as the small
pro-étale site of a scheme, the sheaves of modules form a Grothendieck abelian category. So there
are enough injective sheaves of modules.
-/

universe u

open CategoryTheory Limits Opposite

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type (u + 1)} [Category.{u} C]

/-- Morphisms of presheaves of modules agree if they agree on all sections. -/
theorem presheafOfModules_hom_ext {R : Cᵒᵖ ⥤ RingCat.{u + 1}} {M N : PresheafOfModules.{u + 1} R}
    {f g : M ⟶ N} (h : ∀ (X : C) (m : M.obj (op X)),
      freeYonedaEquiv.symm m ≫ f = freeYonedaEquiv.symm m ≫ g) : f = g := by
  ext ⟨X⟩ m
  have := congrArg freeYonedaEquiv (h X m)
  rwa [freeYonedaEquiv_comp, freeYonedaEquiv_comp, Equiv.apply_symm_apply] at this

variable {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u + 1}) [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

/-- The sheaf of modules associated to the free presheaf of modules on the presheaf represented by
an object of the site. -/
noncomputable def sheafFreeYoneda [HasWeakSheafify J AddCommGrpCat.{u + 1}] (X : C) :
    SheafOfModules.{u + 1} R :=
  (PresheafOfModules.sheafification.{u + 1} (𝟙 R.obj)).obj
    ((PresheafOfModules.free R.obj).obj (uliftYoneda.{u + 1}.obj X))

/-- The free sheaves of modules on the objects of the site separate morphisms. -/
theorem isSeparating_sheafFreeYoneda [HasWeakSheafify J AddCommGrpCat.{u + 1}] :
    ObjectProperty.IsSeparating (.ofObj (sheafFreeYoneda R)) := by
  intro M N f g hfg
  apply (SheafOfModules.forget.{u + 1} R).map_injective
  refine presheafOfModules_hom_ext fun X m ↦ ?_
  apply ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ _).symm.injective
  have := hfg _ (ObjectProperty.ofObj_apply _ X)
    (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ _).symm
      (freeYonedaEquiv.symm m))
  erw [Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_right_symm]
  exact this

variable [HasSheafify J AddCommGrpCat.{u + 1}]

/-- Filtered colimits of sheaves of modules are exact. -/
theorem hasExactColimitsOfShape_sheafOfModules (K : Type (u + 1)) [SmallCategory K]
    [IsFiltered K] : HasExactColimitsOfShape K (SheafOfModules.{u + 1} R) := by
  have : HasExactColimitsOfShape K (PresheafOfModules.{u + 1} R.obj) :=
    HasExactColimitsOfShape.domain_of_functor K (PresheafOfModules.toPresheaf.{u + 1} R.obj)
  exact (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).hasExactColimitsOfShape K

/-- Sheaves of modules over a sheaf of rings form a Grothendieck abelian category. -/
theorem isGrothendieckAbelian_sheafOfModules :
    IsGrothendieckAbelian.{u + 1} (SheafOfModules.{u + 1} R) where
  hasSeparator := ⟨_, (isSeparating_sheafFreeYoneda R).isSeparator_coproduct⟩
  ab5OfSize := ⟨fun K _ _ ↦ hasExactColimitsOfShape_sheafOfModules R K⟩

end ComparisonTheorems.GeometricCanonicalBasis
