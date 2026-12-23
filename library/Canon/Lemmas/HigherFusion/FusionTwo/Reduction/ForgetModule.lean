/-
The forgetful module 2-functor of augmented objects.
-/
import Canon.HigherFusion.FusionTwo.ModuleComposite
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Action

/-!
# Forgetting the augmentation

* `HigherFusion.Reduction.forgetAlg`: the forgetful pseudofunctor.
* `HigherFusion.Reduction.forgetModule`: it is a module 2-functor to the regular module.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

variable {M : Type u} [Bicategory.{w, v} M] (MC : MonoidalBicategory M) {e : M} {a : e ⟶ e}
  (μ : a ≫ a ⟶ a) (η : 𝟙 e ⟶ a)

/-- The underlying object of an augmented object. -/
def forgetAlg : (endMonad MC.toTensorAssociator μ η).Alg ⥤ᵖ M where
  obj m := m.obj
  map f := f.1
  map₂ θ := θ
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left f _ _ θ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_whisker_right θ h := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_associator f g h := by
    change (α_ f.1 g.1 h.1).hom = 𝟙 _ ≫ 𝟙 (f.1 ≫ g.1) ▷ h.1 ≫ (α_ f.1 g.1 h.1).hom ≫
      f.1 ◁ 𝟙 (g.1 ≫ h.1) ≫ 𝟙 _
    simp
  map₂_left_unitor f := by
    change (λ_ f.1).hom = 𝟙 _ ≫ 𝟙 _ ▷ f.1 ≫ (λ_ f.1).hom
    simp
  map₂_right_unitor f := by
    change (ρ_ f.1).hom = 𝟙 _ ≫ f.1 ◁ 𝟙 _ ≫ (ρ_ f.1).hom
    simp

/-- The comparison with the action. -/
def forgetχ : ((Pseudofunctor.id M).prod (forgetAlg MC μ η)).comp MC.tensor ⟶
    (algModule MC μ η).act.comp (forgetAlg MC μ η) where
  app _ := 𝟙 _
  naturality _ := ρ_ _ ≪≫ (λ_ _).symm
  naturality_naturality {_ _ f g} θ :=
    (idχ (ModuleTwoCategory.regular MC)).naturality_naturality (f := f.1 ×ₘ f.2.1)
      (g := g.1 ×ₘ g.2.1) (θ.1 ×ₘ θ.2)
  naturality_id p := (idχ (ModuleTwoCategory.regular MC)).naturality_id (p.1, p.2.obj)
  naturality_comp f g := (idχ (ModuleTwoCategory.regular MC)).naturality_comp
    (f.1 ×ₘ f.2.1) (g.1 ×ₘ g.2.1)

/-- Forgetting the augmentation commutes with the actions. -/
def forgetModule : ModuleTwoFunctor (algModule MC μ η) (ModuleTwoCategory.regular MC) where
  toPseudofunctor := forgetAlg MC μ η
  χ := forgetχ MC μ η
  χ_isEquivalence p := idχ_isEquivalence (ModuleTwoCategory.regular MC) (p.1, p.2.obj)
  ω a b m := idω (ModuleTwoCategory.regular MC) a b m.obj
  ω_naturality f g x := idω_naturality (ModuleTwoCategory.regular MC) f g x.1
  γ m := idγ (ModuleTwoCategory.regular MC) m.obj
  γ_naturality x := idγ_naturality (ModuleTwoCategory.regular MC) x.1
  assoc_axiom a b c m := id_assoc_axiom (ModuleTwoCategory.regular MC) a b c m.obj
  unit_axiom a m := id_unit_axiom (ModuleTwoCategory.regular MC) a m.obj

end HigherFusion.Reduction
