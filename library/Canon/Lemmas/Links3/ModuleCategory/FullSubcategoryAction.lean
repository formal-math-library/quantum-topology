/-
Actions of monoidal categories restricted to full subcategories.
-/
import Canon.TensorCat.BimoduleStructure
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Actions on full subcategories

An action of a monoidal category on a category `X` restricts to every full subcategory of `X` that
it preserves: `Published3.FullSubcategoryAction.leftAction` for left actions,
`Published3.FullSubcategoryAction.rightAction` for right actions and
`Published3.FullSubcategoryAction.bimoduleStructure` for two commuting actions.
-/

namespace Published3.FullSubcategoryAction

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction TensorCat

universe v₁ v₂ u₁ u₂

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {X : Type u₂} [Category.{v₂} X]
  (P : ObjectProperty X)

/-- A left action on a category restricts to a full subcategory that it preserves. -/
@[instance_reducible]
def leftAction [MonoidalLeftAction D X] (h : ∀ (d : D) (x : X), P x → P (d ⊙ₗ x)) :
    MonoidalLeftAction D P.FullSubcategory where
  actionObj d x := ⟨d ⊙ₗ x.obj, h d x.obj x.property⟩
  actionHomLeft f x := ObjectProperty.homMk (f ⊵ₗ x.obj)
  actionHomRight d _ _ g := ObjectProperty.homMk (d ⊴ₗ g.hom)
  actionHom f g := ObjectProperty.homMk (f ⊙ₗₘ g.hom)
  actionAssocIso d d' x := P.isoMk (αₗ d d' x.obj)
  actionUnitIso x := P.isoMk (λₗ x.obj)
  actionHom_def f g := P.hom_ext (MonoidalLeftAction.actionHom_def f g.hom)
  actionHomRight_id d x := P.hom_ext (MonoidalLeftAction.actionHomRight_id d x.obj)
  id_actionHomLeft d x := P.hom_ext (MonoidalLeftAction.id_actionHomLeft d x.obj)
  actionHom_comp f₁ f₂ g₁ g₂ :=
    P.hom_ext (MonoidalLeftAction.actionHom_comp f₁ f₂ g₁.hom g₂.hom)
  actionAssocIso_hom_naturality f g k :=
    P.hom_ext (MonoidalLeftAction.actionAssocIso_hom_naturality f g k.hom)
  actionUnitIso_hom_naturality f :=
    P.hom_ext (MonoidalLeftAction.actionUnitIso_hom_naturality f.hom)
  whiskerLeft_actionHomLeft c _ _ f x :=
    P.hom_ext (MonoidalLeftAction.whiskerLeft_actionHomLeft c f x.obj)
  whiskerRight_actionHomLeft c f x :=
    P.hom_ext (MonoidalLeftAction.whiskerRight_actionHomLeft c f x.obj)
  associator_actionHom c₁ c₂ c₃ x :=
    P.hom_ext (MonoidalLeftAction.associator_actionHom c₁ c₂ c₃ x.obj)
  leftUnitor_actionHom c x := P.hom_ext (MonoidalLeftAction.leftUnitor_actionHom c x.obj)
  rightUnitor_actionHom c x := P.hom_ext (MonoidalLeftAction.rightUnitor_actionHom c x.obj)

/-- A right action on a category restricts to a full subcategory that it preserves. -/
@[instance_reducible]
def rightAction [MonoidalRightAction D X] (h : ∀ (d : D) (x : X), P x → P (x ⊙ᵣ d)) :
    MonoidalRightAction D P.FullSubcategory where
  actionObj x d := ⟨x.obj ⊙ᵣ d, h d x.obj x.property⟩
  actionHomLeft g d := ObjectProperty.homMk (g.hom ⊵ᵣ d)
  actionHomRight x _ _ f := ObjectProperty.homMk (x.obj ⊴ᵣ f)
  actionHom g f := ObjectProperty.homMk (g.hom ⊙ᵣₘ f)
  actionAssocIso x d d' := P.isoMk (αᵣ x.obj d d')
  actionUnitIso x := P.isoMk (ρᵣ x.obj)
  actionHom_def g f := P.hom_ext (MonoidalRightAction.actionHom_def g.hom f)
  actionHomRight_id d x := P.hom_ext (MonoidalRightAction.actionHomRight_id d x.obj)
  id_actionHomLeft d x := P.hom_ext (MonoidalRightAction.id_actionHomLeft d x.obj)
  actionHom_comp g₁ g₂ f₁ f₂ :=
    P.hom_ext (MonoidalRightAction.actionHom_comp g₁.hom g₂.hom f₁ f₂)
  actionAssocIso_hom_naturality k f g :=
    P.hom_ext (MonoidalRightAction.actionAssocIso_hom_naturality k.hom f g)
  actionUnitIso_hom_naturality f :=
    P.hom_ext (MonoidalRightAction.actionUnitIso_hom_naturality f.hom)
  actionHomRight_whiskerRight f c x :=
    P.hom_ext (MonoidalRightAction.actionHomRight_whiskerRight f c x.obj)
  whiskerRight_actionHomLeft c _ _ f x :=
    P.hom_ext (MonoidalRightAction.whiskerRight_actionHomLeft c f x.obj)
  actionHom_associator c₁ c₂ c₃ x :=
    P.hom_ext (MonoidalRightAction.actionHom_associator c₁ c₂ c₃ x.obj)
  actionHom_leftUnitor c x := P.hom_ext (MonoidalRightAction.actionHom_leftUnitor c x.obj)
  actionHom_rightUnitor c x := P.hom_ext (MonoidalRightAction.actionHom_rightUnitor c x.obj)

/-- A bimodule category structure restricts to a full subcategory that both actions preserve. -/
@[instance_reducible]
def bimoduleStructure {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
    (S : BimoduleStructure D E X)
    (hl : letI := S.leftAction; ∀ (d : D) (x : X), P x → P (d ⊙ₗ x))
    (hr : letI := S.rightAction; ∀ (e : E) (x : X), P x → P (x ⊙ᵣ e)) :
    BimoduleStructure D E P.FullSubcategory :=
  letI := S.leftAction
  letI := S.rightAction
  { leftAction := leftAction P hl
    rightAction := rightAction P hr
    middle := fun d x e => P.isoMk (S.middle d x.obj e)
    middle_hom_naturality := fun f g h => P.hom_ext (S.middle_hom_naturality f g.hom h)
    pentagon_left := fun d d' x e => P.hom_ext (S.pentagon_left d d' x.obj e)
    pentagon_right := fun d x e e' => P.hom_ext (S.pentagon_right d x.obj e e') }

end Published3.FullSubcategoryAction
