import Canon.Bridge.Proofs.FactorizationHomology.Reduction.Action

/-!
# Left and right braided module categories

The proofs use left module categories of a braided category, the official notions right ones. A
right action gives a left one through the braiding. Every left action, and every family of loops of
the proofs for it, arises in this way from exactly one right action with an official braided module
structure.

## Main statements

* `Published2.Links.Category.bijective_leftActionOfRight`: the actions.
* `Published2.Links.Category.bijective_loopsOfRight`: the braided module structures.
-/

universe v v' u u'

open CategoryTheory MonoidalCategory
open FactorizationHomology.Bridge

noncomputable section

namespace Published2.Links.Category

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v'} M]

section Left

open MonoidalLeftAction

variable (A M) [MonoidalLeftAction A M]

/-- The right action `m ⊙ᵣ a = a ⊙ₗ m` of a braided category that acts on the left. -/
@[instance_reducible]
def rightActionOfLeft : MonoidalRightAction A M where
  actionObj m a := a ⊙ₗ m
  actionHomRight m _ _ f := f ⊵ₗ m
  actionHomLeft g a := a ⊴ₗ g
  actionHom g f := f ⊙ₗₘ g
  actionAssocIso m a b := (actionRight A m).mapIso (β_ b a).symm ≪≫ αₗ b a m
  actionUnitIso m := λₗ m
  actionHom_def g f := actionHom_def' f g
  actionHomRight_id a m := id_actionHomLeft a m
  id_actionHomLeft a m := actionHomRight_id a m
  actionHom_comp g₁ g₂ f₁ f₂ := actionHom_comp f₁ f₂ g₁ g₂
  actionAssocIso_hom_naturality {m m' a a' b b'} h f g := by
    change ((f ⊗ₘ g) ⊙ₗₘ h) ≫ (β_ b' a').inv ⊵ₗ m' ≫ (αₗ b' a' m').hom =
      ((β_ b a).inv ⊵ₗ m ≫ (αₗ b a m).hom) ≫ (g ⊙ₗₘ (f ⊙ₗₘ h))
    rw [Category.assoc, ← actionAssocIso_hom_naturality, actionHom_def', actionHom_def',
      Category.assoc, Category.assoc, ← comp_actionHomLeft_assoc, ← action_exchange_assoc,
      ← comp_actionHomLeft_assoc]
    congr 2
    simp
  actionUnitIso_hom_naturality f := actionUnitIso_hom_naturality f
  actionHomRight_whiskerRight {a b} f c m := by
    change (f ▷ c) ⊵ₗ m = ((β_ c a).inv ⊵ₗ m ≫ (αₗ c a m).hom) ≫ c ⊴ₗ (f ⊵ₗ m) ≫
      (αₗ c b m).inv ≫ (β_ c b).hom ⊵ₗ m
    have h := whiskerLeft_actionHomLeft (D := M) c f m
    rw [Category.assoc, reassoc_of% h.symm, ← comp_actionHomLeft, ← comp_actionHomLeft,
      BraidedCategory.braiding_naturality_right, Iso.inv_hom_id_assoc]
  whiskerRight_actionHomLeft c {a b} f m := by
    change (c ◁ f) ⊵ₗ m = ((β_ a c).inv ⊵ₗ m ≫ (αₗ a c m).hom) ≫ f ⊵ₗ (c ⊙ₗ m) ≫
      (αₗ b c m).inv ≫ (β_ b c).hom ⊵ₗ m
    have h := whiskerRight_actionHomLeft (D := M) c f m
    rw [Category.assoc, reassoc_of% h.symm, ← comp_actionHomLeft, ← comp_actionHomLeft,
      BraidedCategory.braiding_naturality_left, Iso.inv_hom_id_assoc]
  actionHom_associator a b c m := by
    change (α_ a b c).hom ⊵ₗ m ≫ ((β_ (b ⊗ c) a).inv ⊵ₗ m ≫ (αₗ (b ⊗ c) a m).hom) ≫
        (β_ c b).inv ⊵ₗ (a ⊙ₗ m) ≫ (αₗ c b (a ⊙ₗ m)).hom =
      ((β_ c (a ⊗ b)).inv ⊵ₗ m ≫ (αₗ c (a ⊗ b) m).hom) ≫
        c ⊴ₗ ((β_ b a).inv ⊵ₗ m ≫ (αₗ b a m).hom)
    have e₁ : (αₗ (b ⊗ c) a m).hom ≫ (β_ c b).inv ⊵ₗ (a ⊙ₗ m) =
        ((β_ c b).inv ▷ a) ⊵ₗ m ≫ (αₗ (c ⊗ b) a m).hom := by
      rw [whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    have e₂ : (αₗ c (a ⊗ b) m).hom ≫ c ⊴ₗ ((β_ b a).inv ⊵ₗ m) =
        (c ◁ (β_ b a).inv) ⊵ₗ m ≫ (αₗ c (b ⊗ a) m).hom := by
      rw [whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    rw [actionHomRight_comp, Category.assoc, Category.assoc, reassoc_of% e₁, reassoc_of% e₂,
      ← associator_actionHom]
    simp only [← comp_actionHomLeft_assoc]
    congr 2
    have h := BraidedCategory.yang_baxter c b a
    have h' : (α_ c b a).inv ≫ (β_ c b).hom ▷ a ≫ (β_ (b ⊗ c) a).hom =
        c ◁ (β_ b a).hom ≫ (β_ c (a ⊗ b)).hom ≫ (α_ a b c).hom := by
      rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h
    rw [← cancel_mono (c ◁ (β_ b a).hom ≫ (β_ c (a ⊗ b)).hom ≫ (α_ a b c).hom)]
    conv_lhs => rw [← h']
    simp
  actionHom_leftUnitor a m := by
    change (λ_ a).hom ⊵ₗ m = ((β_ a (𝟙_ A)).inv ⊵ₗ m ≫ (αₗ a (𝟙_ A) m).hom) ≫ a ⊴ₗ (λₗ m).hom
    rw [Category.assoc, ← rightUnitor_actionHom, ← comp_actionHomLeft]
    simp
  actionHom_rightUnitor a m := by
    change (ρ_ a).hom ⊵ₗ m = ((β_ (𝟙_ A) a).inv ⊵ₗ m ≫ (αₗ (𝟙_ A) a m).hom) ≫ (λₗ _).hom
    rw [Category.assoc, ← leftUnitor_actionHom, ← comp_actionHomLeft]
    simp

end Left

section Ext

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {M : Type u'} [Category.{v'} M]

/-- Left actions are equal if their data are. -/
theorem leftAction_ext {L L' : MonoidalLeftAction A M}
    (h : L.toMonoidalLeftActionStruct = L'.toMonoidalLeftActionStruct) : L = L' := by
  cases L
  cases L'
  congr

/-- Right actions are equal if their data are. -/
theorem rightAction_ext {R R' : MonoidalRightAction A M}
    (h : R.toMonoidalRightActionStruct = R'.toMonoidalRightActionStruct) : R = R' := by
  cases R
  cases R'
  congr

end Ext

variable (A M)

open MonoidalLeftAction MonoidalRightAction in
/-- **Left and right actions of a braided category correspond.** Every left action is that of
exactly one right action. -/
theorem bijective_leftActionOfRight :
    Function.Bijective fun _ : MonoidalRightAction A M => leftActionOfRight A M := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun _ => rightActionOfLeft A M, fun R => ?_, fun L => ?_⟩
  · exact rightAction_ext (congrArg
      (fun x => ({ R.toMonoidalRightActionStruct with actionAssocIso := x } :
        MonoidalRightActionStruct A M))
      (funext fun m => funext fun a => funext fun b => Iso.ext (by
        change m ⊴ᵣ (β_ b a).inv ≫ m ⊴ᵣ (β_ b a).hom ≫ (αᵣ m a b).hom = (αᵣ m a b).hom
        rw [MonoidalRightAction.actionHomRight_inv_hom_assoc])))
  · exact leftAction_ext (congrArg
      (fun x => ({ L.toMonoidalLeftActionStruct with actionAssocIso := x } :
        MonoidalLeftActionStruct A M))
      (funext fun a => funext fun b => funext fun m => Iso.ext (by
        change (β_ a b).hom ⊵ₗ m ≫ (β_ a b).inv ⊵ₗ m ≫ (αₗ a b m).hom = (αₗ a b m).hom
        rw [MonoidalLeftAction.hom_inv_actionHomLeft_assoc])))

section Loops

open MonoidalRightAction

variable {A M} [MonoidalRightAction A M]

attribute [local instance] leftActionOfRight

/-- The official braided module structure of a family of loops of the proofs: the loops read
backwards. -/
def braidedOfLoops (I : Canon.BraidedModuleCategory A M) : TensorCat.BraidedModuleCategory A M where
  aut m a := (I.loop a m).symm
  aut_naturality {m m' x x'} f g := by
    have h₁ : m' ⊴ᵣ g ≫ (I.loop x' m').hom = (I.loop x m').hom ≫ m' ⊴ᵣ g :=
      I.loop_naturality_left g m'
    have h₂ : f ⊵ᵣ x ≫ (I.loop x m').hom = (I.loop x m).hom ≫ f ⊵ᵣ x :=
      I.loop_naturality_right x f
    change (f ⊙ᵣₘ g) ≫ (I.loop x' m').inv = (I.loop x m).inv ≫ (f ⊙ᵣₘ g)
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, actionHom_def, Category.assoc, h₁,
      reassoc_of% h₂]
  aut_action m x y := by
    have h : (I.loop y (m ⊙ᵣ x)).hom = (αᵣ m x y).inv ≫ m ⊴ᵣ (β_ x y).hom ≫ (αᵣ m y x).hom ≫
        (I.loop y m).hom ⊵ᵣ x ≫ (αᵣ m y x).inv ≫ m ⊴ᵣ (β_ y x).hom ≫ (αᵣ m x y).hom := by
      refine (I.loop_action y x m).trans ?_
      change ((αᵣ m x y).inv ≫ m ⊴ᵣ (β_ y x).inv) ≫ m ⊴ᵣ (β_ y x).hom ≫
        (m ⊴ᵣ (β_ x y).hom ≫ (αᵣ m y x).hom) ≫ (I.loop y m).hom ⊵ᵣ x ≫
        ((αᵣ m y x).inv ≫ m ⊴ᵣ (β_ x y).inv) ≫ m ⊴ᵣ (β_ x y).hom ≫
        m ⊴ᵣ (β_ y x).hom ≫ (αᵣ m x y).hom = _
      simp
    change (I.loop y (m ⊙ᵣ x)).inv = _
    rw [← cancel_epi (I.loop y (m ⊙ᵣ x)).hom, Iso.hom_inv_id, h]
    simp
  aut_tensor m x y := by
    have hn : m ⊴ᵣ (β_ x y).hom ≫ (I.loop (y ⊗ x) m).hom =
        (I.loop (x ⊗ y) m).hom ≫ m ⊴ᵣ (β_ x y).hom := I.loop_naturality_left (β_ x y).hom m
    have h : (I.loop (y ⊗ x) m).hom = m ⊴ᵣ (β_ x y).inv ≫ (αᵣ m x y).hom ≫
        (I.loop x m).hom ⊵ᵣ y ≫ (I.loop y (m ⊙ᵣ x)).hom ≫ (αᵣ m x y).inv ≫ m ⊴ᵣ (β_ y x).inv := by
      refine (I.loop_tensor y x m).trans ?_
      change m ⊴ᵣ ((β_ x y).inv ≫ (β_ y x).inv) ≫ (m ⊴ᵣ (β_ y x).hom ≫ (αᵣ m x y).hom) ≫
        (I.loop x m).hom ⊵ᵣ y ≫ (I.loop y (m ⊙ᵣ x)).hom ≫ (αᵣ m x y).inv ≫ m ⊴ᵣ (β_ y x).inv = _
      simp
    have h' : (I.loop (x ⊗ y) m).hom = (αᵣ m x y).hom ≫ (I.loop x m).hom ⊵ᵣ y ≫
        (I.loop y (m ⊙ᵣ x)).hom ≫ (αᵣ m x y).inv ≫ m ⊴ᵣ (β_ y x).inv ≫ m ⊴ᵣ (β_ x y).inv := by
      rw [← cancel_mono (m ⊴ᵣ (β_ x y).hom), ← hn, h]
      simp
    change (I.loop (x ⊗ y) m).inv = m ⊴ᵣ (β_ x y).hom ≫ m ⊴ᵣ (β_ y x).hom ≫ (αᵣ m x y).hom ≫
      (I.loop y (m ⊙ᵣ x)).inv ≫ (I.loop x m).inv ⊵ᵣ y ≫ (αᵣ m x y).inv
    rw [← cancel_epi (I.loop (x ⊗ y) m).hom, Iso.hom_inv_id, h']
    simp

/-- **Braided module structures correspond.** On a right module category every family of loops of
the proofs, for the left action, is that of exactly one official braided module structure. -/
theorem bijective_loopsOfRight :
    Function.Bijective fun E : TensorCat.BraidedModuleCategory A M => loopsOfRight E := by
  refine Function.bijective_iff_has_inverse.2 ⟨braidedOfLoops, fun E => ?_, fun I => ?_⟩
  · rfl
  · rfl

end Loops

end Published2.Links.Category
