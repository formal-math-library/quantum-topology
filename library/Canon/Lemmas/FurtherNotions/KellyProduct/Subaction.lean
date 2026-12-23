/-
Actions on full subcategories.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Mathlib.CategoryTheory.Monoidal.Free.Basic

/-!
# Actions on full subcategories

Let a monoidal category `A` act on `M`, and let `P` and `Q` be properties of objects of `A` and `M`
such that `P` is monoidal and the action takes `P` and `Q` to `Q`.

* `FurtherNotions.KellyProduct.rightAction`, `FurtherNotions.KellyProduct.leftAction`: the action on the
  full subcategories.
* `FurtherNotions.KellyProduct.rightLinearOver`, `FurtherNotions.KellyProduct.leftLinearOver`: the
  inclusions commute with the actions.
* `FurtherNotions.KellyProduct.exists_small_isMonoidal`, `FurtherNotions.KellyProduct.exists_small_closed`:
  small properties of objects are contained in small ones to which this applies.
-/

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v₁ u₁ v₂ u₂

namespace FurtherNotions.KellyProduct

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {P : ObjectProperty A} [P.IsMonoidal]
  {M : Type u₂} [Category.{v₂} M] {Q : ObjectProperty M}

/-- A right action restricts to full subcategories that it preserves. -/
@[instance_reducible]
def rightAction [MonoidalRightAction A M] (h : ∀ m a, Q m → P a → Q (m ⊙ᵣ a)) :
    MonoidalRightAction P.FullSubcategory Q.FullSubcategory where
  actionObj m a := ⟨m.obj ⊙ᵣ a.obj, h _ _ m.property a.property⟩
  actionHomRight m _ _ f := ObjectProperty.homMk (m.obj ⊴ᵣ f.hom)
  actionHomLeft f a := ObjectProperty.homMk (f.hom ⊵ᵣ a.obj)
  actionHom f g := ObjectProperty.homMk (f.hom ⊙ᵣₘ g.hom)
  actionAssocIso m a a' := Q.isoMk (αᵣ m.obj a.obj a'.obj)
  actionUnitIso m := Q.isoMk (ρᵣ m.obj)
  actionHom_def _ _ := ObjectProperty.hom_ext _ (MonoidalRightAction.actionHom_def _ _)
  actionHom_comp _ _ _ _ := ObjectProperty.hom_ext _ (MonoidalRightAction.actionHom_comp _ _ _ _)
  actionAssocIso_hom_naturality _ _ _ := ObjectProperty.hom_ext _
    (MonoidalRightAction.actionAssocIso_hom_naturality _ _ _)
  actionUnitIso_hom_naturality _ := ObjectProperty.hom_ext _
    (MonoidalRightAction.actionUnitIso_hom_naturality _)
  actionHomRight_whiskerRight _ _ _ := ObjectProperty.hom_ext _
    (MonoidalRightAction.actionHomRight_whiskerRight _ _ _)
  whiskerRight_actionHomLeft _ _ _ _ _ := ObjectProperty.hom_ext _
    (MonoidalRightAction.whiskerRight_actionHomLeft _ _ _)
  actionHom_associator _ _ _ _ := ObjectProperty.hom_ext _
    (MonoidalRightAction.actionHom_associator _ _ _ _)
  actionHom_leftUnitor _ _ := ObjectProperty.hom_ext _
    (MonoidalRightAction.actionHom_leftUnitor _ _)
  actionHom_rightUnitor _ _ := ObjectProperty.hom_ext _
    (MonoidalRightAction.actionHom_rightUnitor _ _)

/-- A left action restricts to full subcategories that it preserves. -/
@[instance_reducible]
def leftAction [MonoidalLeftAction A M] (h : ∀ a m, P a → Q m → Q (a ⊙ₗ m)) :
    MonoidalLeftAction P.FullSubcategory Q.FullSubcategory where
  actionObj a m := ⟨a.obj ⊙ₗ m.obj, h _ _ a.property m.property⟩
  actionHomRight a _ _ f := ObjectProperty.homMk (a.obj ⊴ₗ f.hom)
  actionHomLeft f m := ObjectProperty.homMk (f.hom ⊵ₗ m.obj)
  actionHom f g := ObjectProperty.homMk (f.hom ⊙ₗₘ g.hom)
  actionAssocIso a a' m := Q.isoMk (αₗ a.obj a'.obj m.obj)
  actionUnitIso m := Q.isoMk (λₗ m.obj)
  actionHom_def _ _ := ObjectProperty.hom_ext _ (MonoidalLeftAction.actionHom_def _ _)
  actionHom_comp _ _ _ _ := ObjectProperty.hom_ext _ (MonoidalLeftAction.actionHom_comp _ _ _ _)
  actionAssocIso_hom_naturality _ _ _ := ObjectProperty.hom_ext _
    (MonoidalLeftAction.actionAssocIso_hom_naturality _ _ _)
  actionUnitIso_hom_naturality _ := ObjectProperty.hom_ext _
    (MonoidalLeftAction.actionUnitIso_hom_naturality _)
  whiskerLeft_actionHomLeft _ _ _ _ _ := ObjectProperty.hom_ext _
    (MonoidalLeftAction.whiskerLeft_actionHomLeft _ _ _)
  whiskerRight_actionHomLeft _ _ _ := ObjectProperty.hom_ext _
    (MonoidalLeftAction.whiskerRight_actionHomLeft _ _ _)
  associator_actionHom _ _ _ _ := ObjectProperty.hom_ext _
    (MonoidalLeftAction.associator_actionHom _ _ _ _)
  leftUnitor_actionHom _ _ := ObjectProperty.hom_ext _
    (MonoidalLeftAction.leftUnitor_actionHom _ _)
  rightUnitor_actionHom _ _ := ObjectProperty.hom_ext _
    (MonoidalLeftAction.rightUnitor_actionHom _ _)

/-- The inclusion of a full subcategory that is preserved by a right action is linear. -/
def rightLinearOver [MonoidalRightAction A M] (h : ∀ m a, Q m → P a → Q (m ⊙ᵣ a)) :
    letI := rightAction h
    TensorCat.RightLinearOver P.ι Q.ι :=
  letI := rightAction h
  { iso := fun _ _ => Iso.refl _
    naturality_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
    naturality_right := fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
    associativity := fun y x x' => by
      simp
      rfl
    unitality := fun y => by
      have h : Functor.OplaxMonoidal.η P.ι = 𝟙 (𝟙_ A) := rfl
      simp [h]
      rfl }

/-- The inclusion of a full subcategory that is preserved by a left action is linear. -/
def leftLinearOver [MonoidalLeftAction A M] (h : ∀ a m, P a → Q m → Q (a ⊙ₗ m)) :
    letI := leftAction h
    TensorCat.LeftLinearOver P.ι Q.ι :=
  letI := leftAction h
  { iso := fun _ _ => Iso.refl _
    naturality_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
    naturality_right := fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
    associativity := fun x x' y => by
      simp
      rfl
    unitality := fun y => by
      have h : Functor.OplaxMonoidal.η P.ι = 𝟙 (𝟙_ A) := rfl
      simp [h]
      rfl }

omit [P.IsMonoidal] in
variable (P) in
/-- A small property of objects is contained in a small monoidal one. -/
theorem exists_small_isMonoidal [ObjectProperty.Small.{w} P] :
    ∃ P' : ObjectProperty A, ObjectProperty.Small.{w} P' ∧ P'.IsMonoidal ∧ P ≤ P' := by
  let c (i : Shrink.{w} (Subtype P)) : A := ((equivShrink _).symm i).1
  refine ⟨.ofObj (FreeMonoidalCategory.projectObj c), inferInstance,
    { prop_unit := ObjectProperty.ofObj_apply _ FreeMonoidalCategory.unit
      prop_tensor := ?_ }, fun a ha => ?_⟩
  · rintro _ _ ⟨x⟩ ⟨y⟩
    exact ⟨x.tensor y⟩
  · rw [ObjectProperty.ofObj_iff]
    exact ⟨.of (equivShrink _ ⟨a, ha⟩), by simp [FreeMonoidalCategory.projectObj, c]⟩

omit [P.IsMonoidal] [MonoidalCategory A] in
variable (P Q) in
/-- A small property of objects is contained in a small one that is preserved by an operation with
small parameters. -/
theorem exists_small_closed [ObjectProperty.Small.{w} P] [ObjectProperty.Small.{w} Q]
    (t : A → M → M) : ∃ Q' : ObjectProperty M, ObjectProperty.Small.{w} Q' ∧ Q ≤ Q' ∧
      ∀ a m, P a → Q' m → Q' (t a m) := by
  let r (x : Subtype Q × List (Subtype P)) : M := x.2.foldr (fun a m => t a.1 m) x.1.1
  refine ⟨.ofObj r, inferInstance, fun m hm => ObjectProperty.ofObj_apply r (⟨m, hm⟩, []), ?_⟩
  rintro a _ ha ⟨x⟩
  exact ObjectProperty.ofObj_apply r (x.1, ⟨a, ha⟩ :: x.2)

end FurtherNotions.KellyProduct
