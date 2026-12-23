import Canon.HigherFusion.FusionTwo.EndTensor
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ChangeComposite
import Canon.Lemmas.HigherFusion.FusionTwo.Module.CompositeAssocCells
import Canon.Lemmas.HigherFusion.FusionTwo.Module.IdentitySquare

/-!
# Module transformations that change comparisons

Lemmas that show that the comparisons of module transformations are changes: the action of an
identity, the comparison of a module 2-functor at an identity, and unitors.

## Main results

* `HigherFusion.ModuleTwoFunctor.χNat_isChange`: the comparison at an arrow isomorphic to an
  identity is a change.
* `HigherFusion.ModuleTwoFunctor.comp_comparison_hom'`: the comparison of a composite.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]

/-- The unit constraint of `actLeft`. -/
theorem ActionData.actLeft_mapId (A : ActionData MC N) (c : C) (o : N) :
    (A.actLeft c).mapId o = A.actIdIso c o := by
  refine Iso.ext ?_
  change A.act.map₂ (𝟙 _) ≫ _ = _
  rw [PrelaxFunctor.map₂_id]
  exact Category.id_comp _

/-- A comparison changed along an isomorphism, with the identity comparison. -/
theorem ActionData.changed_isChange (A : ActionData MC N) (c : C) {o o' : N}
    {χ χ' : A.actObj c o ⟶ o'} (e : χ ≅ χ') :
    IsChange (A.actLeft c) (whiskerRightIso e (𝟙 o') ≪≫
        (ρ_ χ' ≪≫ (λ_ χ').symm ≪≫ whiskerRightIso (A.actIdIso c o).symm χ')).hom e.hom
      (Iso.refl (𝟙 o)) (Iso.refl (𝟙 o')) := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [← A.actLeft_mapId c o]
  exact IsChange.eq_change (T := A.actLeft c) e.hom

namespace ModuleTwoFunctor

variable {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}

/-- The squares of `χ` at a 1-morphism isomorphic to an identity. -/
theorem χNat_isChange (G : ModuleTwoFunctor B D) (c : C) {n : N} {t : n ⟶ n} (u : t ≅ 𝟙 n) :
    (G.χNat (𝟙 c) t).inv ≫
        ((D.actLeft c).map₂ (G.map₂ u.hom ≫ (G.mapId n).hom) ≫
          ((D.actLeft c).mapId (G.obj n)).hom) ▷ G.χApp c n ≫ (λ_ (G.χApp c n)).hom =
      G.χApp c n ◁ (G.map₂ ((B.actLeft c).map₂ u.hom ≫ ((B.actLeft c).mapId n).hom) ≫
          (G.mapId (B.actObj c n)).hom) ≫ (ρ_ (G.χApp c n)).hom := by
  have h₁ := χNat_natural G (𝟙 (𝟙 c)) u.hom
  have h₂ := χNat_id G c n
  rw [ActionData.actLeft_mapId, ActionData.actLeft_mapId]
  have e₁ : ∀ {o : P} {x y z : o ⟶ o} (p : x ⟶ y) (q : y ⟶ z),
      D.act.map₂ (f := 𝟙 c ×ₘ x) (g := 𝟙 c ×ₘ z) (𝟙 (𝟙 c) ×ₘ (p ≫ q)) =
        D.act.map₂ (f := 𝟙 c ×ₘ x) (g := 𝟙 c ×ₘ y) (𝟙 (𝟙 c) ×ₘ p) ≫
          D.act.map₂ (𝟙 (𝟙 c) ×ₘ q) := fun p q => by
    rw [← PrelaxFunctor.map₂_comp]
    exact congrArg D.act.map₂ (Prod.ext (Category.comp_id _).symm rfl)
  change (G.χNat (𝟙 c) t).inv ≫
      (D.act.map₂ (f := 𝟙 c ×ₘ G.map t) (g := 𝟙 c ×ₘ 𝟙 (G.obj n))
          (𝟙 (𝟙 c) ×ₘ (G.map₂ u.hom ≫ (G.mapId n).hom)) ≫
        (D.actIdIso c (G.obj n)).hom) ▷ G.χApp c n ≫ (λ_ (G.χApp c n)).hom =
    G.χApp c n ◁ (G.map₂ (B.act.map₂ (f := 𝟙 c ×ₘ t) (g := 𝟙 c ×ₘ 𝟙 n) (𝟙 (𝟙 c) ×ₘ u.hom) ≫
      (B.actIdIso c n).hom) ≫ (G.mapId (B.actObj c n)).hom) ≫ (ρ_ (G.χApp c n)).hom
  rw [Iso.inv_comp_eq, e₁, G.map₂_comp]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc] at h₂ ⊢
  rw [← reassoc_of% h₁, reassoc_of% h₂]
  simp

variable {F F' F'' : ModuleTwoFunctor A B}

/-- The comparison of a composite is that of the pasting, with the composition constraint of the
action. -/
theorem comp_comparison_hom' (θ : F ⟶ F') (φ : F' ⟶ F'') (c : C) (m : M) :
    ((θ ≫ φ).comparison c m).hom =
      (pasteNat (θ.comparison c m) (φ.comparison c m)).hom ≫
        ((B.actLeft c).mapComp (θ.trans.app m) (φ.trans.app m)).inv ▷ F''.χApp c m := by
  rw [comp_comparison_hom, ActionData.actLeft_mapComp_inv]
  rfl

/-- A transformation with components `ρ ≫ λ⁻¹` as squares is an identity square. -/
theorem unitors_isIdSquare {a b : P} (f : a ⟶ b) :
    IsIdSquare (ρ_ f ≪≫ (λ_ f).symm).hom (Iso.refl (𝟙 a)) (Iso.refl (𝟙 b)) :=
  IsIdSquare.refl f

end ModuleTwoFunctor

end HigherFusion
