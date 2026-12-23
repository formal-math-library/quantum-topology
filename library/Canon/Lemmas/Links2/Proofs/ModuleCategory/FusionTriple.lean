import Canon.Other.Proofs.Subfactor.FusionTriple
import Canon.TensorCat.InternalHomObject
import Canon.TensorCat.UnitaryModule

/-!
# Fusion categories, module categories and objects

The notions with which the proofs state that a λ-lattice comes from a fusion category, a module
category and an object agree with the official ones.

## Main results

* `Published2.Links.FusionTriple.isInternalEnd_iff`: internal endomorphism objects.
* `Published2.Links.FusionTriple.unitaryModuleStructureEquiv`: unitary module categories.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ u₁ u₂

namespace Published2.Links.FusionTriple

/-- For every monoidal category acting on a category, an object is an internal `Hom(X, X)` in the
sense of the proofs exactly when it officially is one. -/
theorem isInternalEnd_iff {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂}
    [Category.{v₁} M] [MonoidalLeftAction C M] {X : M} {A : C} :
    Canon.IsInternalEnd X A ↔ TensorCat.IsInternalHomObject C X X A := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨A, fun _ => e.homEquiv.symm, fun f g => (e.comp_homEquiv_symm g f).symm⟩, rfl⟩
  · rintro ⟨h, rfl⟩
    refine ⟨⟨(h.homEquiv _).symm, fun f g => (h.homEquiv _).symm_apply_eq.2 ?_⟩⟩
    exact (congrArg (f ≫ ·) ((h.homEquiv _).apply_symm_apply g)).symm.trans
      (h.homEquiv_naturality f _).symm

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₁} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]

variable {C M} in
/-- The two daggers of a unitary structure in the sense of the proofs are C*-positive: every
`f† ∘ f` is `g† ∘ g` for an endomorphism `g`. -/
def IsPositive (U : Canon.UnitaryModuleStructure C M) : Prop :=
  (∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ g : X ⟶ X, f ≫ U.dagger f = g ≫ U.dagger g) ∧
    ∀ ⦃X Y : M⦄ (f : X ⟶ Y), ∃ g : X ⟶ X, f ≫ U.moduleDagger f = g ≫ U.moduleDagger g

open TensorCat in
/-- Over a fusion category, a unitary structure on a finite semisimple module category in the sense
of the proofs, with C*-positive daggers, is officially a pair of daggers that make the two
categories a unitary fusion category and a unitary module category. -/
def unitaryModuleStructureEquiv [IsFusion ℂ C] [IsModuleCategory ℂ C M]
    (h : IsFiniteAbelian ℂ M ∧ IsSemisimple M) :
    {U : Canon.UnitaryModuleStructure C M // IsPositive U} ≃
      {d : DaggerCategory C × DaggerCategory M //
        let _ := d.1; let _ := d.2; ∃ _ : IsUnitaryFusion C, IsUnitaryModuleCategory C M} where
  toFun U :=
    let ⟨U, hU⟩ := U
    let dC : DaggerCategory C :=
      ⟨⟨⟨U.dagger, U.dagger_add⟩, U.dagger_smul⟩, U.dagger_comp, U.dagger_dagger⟩
    let dM : DaggerCategory M := ⟨⟨⟨U.moduleDagger, U.moduleDagger_add⟩, U.moduleDagger_smul⟩,
      U.moduleDagger_comp, U.moduleDagger_moduleDagger⟩
    have hC : IsUnitaryFusion C := ⟨U.eq_zero_of_dagger_comp_self, fun f => hU.1 f,
      U.dagger_tensorHom, U.dagger_associator, U.dagger_leftUnitor, U.dagger_rightUnitor⟩
    ⟨(dC, dM), hC, ⟨h, U.eq_zero_of_moduleDagger_comp_self, hU.2, U.moduleDagger_actionHom,
      U.moduleDagger_actionAssocIso, U.moduleDagger_actionUnitIso⟩⟩
  invFun d :=
    let dC := d.1.1
    let dM := d.1.2
    ⟨{ dagger := dC.dagger
       dagger_comp := dC.dagger_comp
       dagger_dagger := dC.dagger_dagger
       dagger_add := map_add _
       dagger_smul := map_smulₛₗ _
       eq_zero_of_dagger_comp_self := d.2.1.eq_zero_of_dagger_comp_self
       dagger_tensorHom := d.2.1.dagger_tensorHom
       dagger_associator := d.2.1.dagger_associator
       dagger_leftUnitor := d.2.1.dagger_leftUnitor
       dagger_rightUnitor := d.2.1.dagger_rightUnitor
       moduleDagger := dM.dagger
       moduleDagger_comp := dM.dagger_comp
       moduleDagger_moduleDagger := dM.dagger_dagger
       moduleDagger_add := map_add _
       moduleDagger_smul := map_smulₛₗ _
       eq_zero_of_moduleDagger_comp_self := d.2.2.eq_zero_of_dagger_comp_self
       moduleDagger_actionHom := d.2.2.dagger_actionHom
       moduleDagger_actionAssocIso := d.2.2.dagger_actionAssocIso
       moduleDagger_actionUnitIso := d.2.2.dagger_actionUnitIso },
      fun _ _ f => d.2.1.exists_comp_dagger_eq f, d.2.2.cstarPositive⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Published2.Links.FusionTriple
