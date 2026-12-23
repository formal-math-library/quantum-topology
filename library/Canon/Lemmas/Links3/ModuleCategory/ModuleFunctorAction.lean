/-
The two actions on the category of module functors between bimodule categories.
-/
import Canon.CategoryTheory.Monoidal.Module.Category
import Canon.Lemmas.TensorCat.TCSep.ActCenter
import Canon.TensorCat.BimoduleStructure

/-!
# Actions on a category of module functors

Let `M` be a `(C, D)`-bimodule category and `L` a `(C, E)`-bimodule category. The category
`Fun_C(M, L)` of `C`-module functors has two actions:

* `Published3.ModuleFunctorAction.leftAction`: `D` acts on the left by `d ⊙ₗ F = F (- ⊙ᵣ d)`,
* `Published3.ModuleFunctorAction.rightAction`: `E` acts on the right by `F ⊙ᵣ e = F - ⊙ᵣ e`.

The two actions commute on the nose (`Published3.ModuleFunctorAction.bimoduleStructure`).
-/

namespace Published3.ModuleFunctorAction

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe v u

variable {C D E M L : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} E] [MonoidalCategory E] [Category.{v} M] [Category.{v} L]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
  [MonoidalLeftAction C L] [MonoidalRightAction E L] [BimoduleCategory C E L]

attribute [local instance] BimoduleCategory.leftLinearActionRight

/-- Let `M` be a `(C, D)`-bimodule category and `L` a `C`-module category. Then `D` acts on the
left on the category of `C`-module functors from `M` to `L`: `(d ⊙ₗ F) m = F (m ⊙ᵣ d)`. -/
@[instance_reducible]
def leftAction : MonoidalLeftAction D (ModuleFunctor C M L) where
  actionObj d F := ⟨MonoidalRightAction.actionRight M d ⋙ F.toFunctor⟩
  actionHomLeft {d d'} g F :=
    ⟨Functor.whiskerRight ((MonoidalRightAction.curriedAction D M).map g) F.toFunctor, fun c m => by
      change F.toFunctor.map ((c ⊙ₗ m) ⊴ᵣ g) ≫
          F.toFunctor.map (BimoduleCategory.middleAssocIso c m d').hom ≫
            δₗ F.toFunctor c (m ⊙ᵣ d') =
        (F.toFunctor.map (BimoduleCategory.middleAssocIso c m d).hom ≫
          δₗ F.toFunctor c (m ⊙ᵣ d)) ≫ c ⊴ₗ F.toFunctor.map (m ⊴ᵣ g)
      rw [Category.assoc, ← δₗ_naturality_right, ← Functor.map_comp_assoc,
        ← Functor.map_comp_assoc, BimoduleCategory.actionHomRight_middleAssocIso_hom]⟩
  actionHomRight d F G η :=
    ⟨Functor.whiskerLeft (MonoidalRightAction.actionRight M d) η.natTrans, fun c m => by
      change η.natTrans.app ((c ⊙ₗ m) ⊙ᵣ d) ≫
          G.toFunctor.map (BimoduleCategory.middleAssocIso c m d).hom ≫
            δₗ G.toFunctor c (m ⊙ᵣ d) =
        (F.toFunctor.map (BimoduleCategory.middleAssocIso c m d).hom ≫
          δₗ F.toFunctor c (m ⊙ᵣ d)) ≫ c ⊴ₗ η.natTrans.app (m ⊙ᵣ d)
      rw [Category.assoc, ← NatTrans.naturality_assoc, η.comm]⟩
  actionAssocIso d d' F := ModuleFunctor.isoMk
    (NatIso.ofComponents (fun m => F.toFunctor.mapIso (αᵣ m d d')) fun {m m'} f => by
      change F.toFunctor.map (f ⊵ᵣ (d ⊗ d')) ≫ F.toFunctor.map _ =
        F.toFunctor.map _ ≫ F.toFunctor.map ((f ⊵ᵣ d) ⊵ᵣ d')
      rw [← Functor.map_comp, ← Functor.map_comp]
      simp) fun c m => by
      change F.toFunctor.map (αᵣ (c ⊙ₗ m) d d').hom ≫
          F.toFunctor.map ((BimoduleCategory.middleAssocIso c m d).hom ⊵ᵣ d') ≫
            F.toFunctor.map (BimoduleCategory.middleAssocIso c (m ⊙ᵣ d) d').hom ≫
              δₗ F.toFunctor c ((m ⊙ᵣ d) ⊙ᵣ d') =
        (F.toFunctor.map (BimoduleCategory.middleAssocIso c m (d ⊗ d')).hom ≫
          δₗ F.toFunctor c (m ⊙ᵣ (d ⊗ d'))) ≫ c ⊴ₗ F.toFunctor.map (αᵣ m d d').hom
      rw [Category.assoc, ← δₗ_naturality_right]
      simp only [← Functor.map_comp_assoc]
      rw [BimoduleCategory.pentagon_right]
  actionUnitIso F := ModuleFunctor.isoMk
    (NatIso.ofComponents (fun m => F.toFunctor.mapIso (ρᵣ m)) fun {m m'} f => by
      change F.toFunctor.map (f ⊵ᵣ 𝟙_ D) ≫ F.toFunctor.map _ =
        F.toFunctor.map _ ≫ F.toFunctor.map f
      rw [← Functor.map_comp, ← Functor.map_comp]
      simp) fun c m => by
      change F.toFunctor.map (ρᵣ (c ⊙ₗ m)).hom ≫ δₗ F.toFunctor c m =
        (F.toFunctor.map (BimoduleCategory.middleAssocIso c m (𝟙_ D)).hom ≫
          δₗ F.toFunctor c (m ⊙ᵣ 𝟙_ D)) ≫ c ⊴ₗ F.toFunctor.map (ρᵣ m).hom
      rw [Category.assoc, ← δₗ_naturality_right, ← Functor.map_comp_assoc,
        BimoduleCategory.triangle_right]
  actionHom_def _ _ := rfl
  actionHomRight_id _ _ := rfl
  id_actionHomLeft d F := by ext m; simp
  actionHom_comp {d d' d'' F F' F''} f₁ f₂ g₁ g₂ := by
    ext m
    change F.toFunctor.map (m ⊴ᵣ (f₁ ≫ f₂)) ≫ g₁.natTrans.app (m ⊙ᵣ d'') ≫
      g₂.natTrans.app (m ⊙ᵣ d'') = (F.toFunctor.map (m ⊴ᵣ f₁) ≫ g₁.natTrans.app (m ⊙ᵣ d')) ≫
        F'.toFunctor.map (m ⊴ᵣ f₂) ≫ g₂.natTrans.app (m ⊙ᵣ d'')
    simp
  actionAssocIso_hom_naturality {d₁ d₂ d₃ d₄ F G} f g h := by
    ext m
    change (F.toFunctor.map (m ⊴ᵣ (f ⊗ₘ g)) ≫ h.natTrans.app (m ⊙ᵣ (d₂ ⊗ d₄))) ≫
        G.toFunctor.map (αᵣ m d₂ d₄).hom =
      F.toFunctor.map (αᵣ m d₁ d₃).hom ≫ F.toFunctor.map ((m ⊴ᵣ f) ⊵ᵣ d₃) ≫
        F.toFunctor.map ((m ⊙ᵣ d₂) ⊴ᵣ g) ≫ h.natTrans.app ((m ⊙ᵣ d₂) ⊙ᵣ d₄)
    have hN := MonoidalRightAction.actionAssocIso_hom_naturality (𝟙 m) f g
    simp only [MonoidalRightAction.actionHom_def, MonoidalRightAction.id_actionHomLeft,
      Category.id_comp] at hN
    rw [Category.assoc, ← h.natTrans.naturality, ← Functor.map_comp_assoc, hN]
    simp only [Functor.map_comp, Category.assoc]
  actionUnitIso_hom_naturality {F G} f := by
    ext m
    exact f.natTrans.naturality (ρᵣ m).hom
  whiskerLeft_actionHomLeft d d' d'' f F := by
    ext m
    change F.toFunctor.map (m ⊴ᵣ (d ◁ f)) = F.toFunctor.map (αᵣ m d d').hom ≫
      F.toFunctor.map ((m ⊙ᵣ d) ⊴ᵣ f) ≫ F.toFunctor.map (αᵣ m d d'').inv
    rw [← Functor.map_comp, ← Functor.map_comp]
    simp
  whiskerRight_actionHomLeft {d d'} d'' f F := by
    ext m
    change F.toFunctor.map (m ⊴ᵣ (f ▷ d'')) = F.toFunctor.map (αᵣ m d d'').hom ≫
      F.toFunctor.map ((m ⊴ᵣ f) ⊵ᵣ d'') ≫ F.toFunctor.map (αᵣ m d' d'').inv
    rw [← Functor.map_comp, ← Functor.map_comp]
    simp
  associator_actionHom d₁ d₂ d₃ F := by
    ext m
    change F.toFunctor.map (m ⊴ᵣ (α_ d₁ d₂ d₃).hom) ≫ F.toFunctor.map (αᵣ m d₁ (d₂ ⊗ d₃)).hom ≫
      F.toFunctor.map (αᵣ (m ⊙ᵣ d₁) d₂ d₃).hom = F.toFunctor.map (αᵣ m (d₁ ⊗ d₂) d₃).hom ≫
        F.toFunctor.map ((αᵣ m d₁ d₂).hom ⊵ᵣ d₃)
    simp only [← Functor.map_comp]
    simp
  leftUnitor_actionHom d F := by
    ext m
    change F.toFunctor.map (m ⊴ᵣ (λ_ d).hom) = F.toFunctor.map (αᵣ m (𝟙_ D) d).hom ≫
      F.toFunctor.map ((ρᵣ m).hom ⊵ᵣ d)
    rw [← Functor.map_comp]
    simp
  rightUnitor_actionHom d F := by
    ext m
    change F.toFunctor.map (m ⊴ᵣ (ρ_ d).hom) = F.toFunctor.map (αᵣ m d (𝟙_ D)).hom ≫
      F.toFunctor.map (ρᵣ (m ⊙ᵣ d)).hom
    rw [← Functor.map_comp]
    simp

/-- Let `M` be a `C`-module category and `L` a `(C, E)`-bimodule category. Then `E` acts on the
right on the category of `C`-module functors from `M` to `L`: `(F ⊙ᵣ e) m = F m ⊙ᵣ e`. -/
@[instance_reducible]
def rightAction : MonoidalRightAction E (ModuleFunctor C M L) where
  actionObj F e := ⟨F.toFunctor ⋙ MonoidalRightAction.actionRight L e⟩
  actionHomLeft {F G} η e :=
    ⟨Functor.whiskerRight η.natTrans (MonoidalRightAction.actionRight L e), fun c m => by
      change η.natTrans.app (c ⊙ₗ m) ⊵ᵣ e ≫ δₗ G.toFunctor c m ⊵ᵣ e ≫
          (BimoduleCategory.middleAssocIso c (G.toFunctor.obj m) e).hom =
        (δₗ F.toFunctor c m ⊵ᵣ e ≫
          (BimoduleCategory.middleAssocIso c (F.toFunctor.obj m) e).hom) ≫
            c ⊴ₗ η.natTrans.app m ⊵ᵣ e
      rw [← MonoidalRightAction.comp_actionHomLeft_assoc, η.comm,
        MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc,
        actionHomRight_actionHomLeft_comp_middleAssocIso_hom]⟩
  actionHomRight F e e' g :=
    ⟨Functor.whiskerLeft F.toFunctor ((MonoidalRightAction.curriedAction E L).map g),
      fun c m => by
        change F.toFunctor.obj (c ⊙ₗ m) ⊴ᵣ g ≫ δₗ F.toFunctor c m ⊵ᵣ e' ≫
            (BimoduleCategory.middleAssocIso c (F.toFunctor.obj m) e').hom =
          (δₗ F.toFunctor c m ⊵ᵣ e ≫
            (BimoduleCategory.middleAssocIso c (F.toFunctor.obj m) e).hom) ≫
              c ⊴ₗ F.toFunctor.obj m ⊴ᵣ g
        rw [Category.assoc, ← BimoduleCategory.actionHomRight_middleAssocIso_hom,
          MonoidalRightAction.action_exchange_assoc]⟩
  actionAssocIso F e e' := ModuleFunctor.isoMk
    (NatIso.ofComponents (fun m => αᵣ (F.toFunctor.obj m) e e') fun {m m'} f => by
      change F.toFunctor.map f ⊵ᵣ (e ⊗ e') ≫ _ = _ ≫ (F.toFunctor.map f ⊵ᵣ e) ⊵ᵣ e'
      simp) fun c m => by
      change (αᵣ (F.toFunctor.obj (c ⊙ₗ m)) e e').hom ≫ (δₗ F.toFunctor c m ⊵ᵣ e ≫
          (BimoduleCategory.middleAssocIso c (F.toFunctor.obj m) e).hom) ⊵ᵣ e' ≫
            (BimoduleCategory.middleAssocIso c (F.toFunctor.obj m ⊙ᵣ e) e').hom =
        (δₗ F.toFunctor c m ⊵ᵣ (e ⊗ e') ≫
          (BimoduleCategory.middleAssocIso c (F.toFunctor.obj m) (e ⊗ e')).hom) ≫
            c ⊴ₗ (αᵣ (F.toFunctor.obj m) e e').hom
      rw [Category.assoc, BimoduleCategory.pentagon_right]
      simp
  actionUnitIso F := ModuleFunctor.isoMk
    (NatIso.ofComponents (fun m => ρᵣ (F.toFunctor.obj m)) fun {m m'} f => by
      change F.toFunctor.map f ⊵ᵣ 𝟙_ E ≫ _ = _ ≫ F.toFunctor.map f
      simp) fun c m => by
      change (ρᵣ (F.toFunctor.obj (c ⊙ₗ m))).hom ≫ δₗ F.toFunctor c m =
        (δₗ F.toFunctor c m ⊵ᵣ 𝟙_ E ≫
          (BimoduleCategory.middleAssocIso c (F.toFunctor.obj m) (𝟙_ E)).hom) ≫
            c ⊴ₗ (ρᵣ (F.toFunctor.obj m)).hom
      rw [Category.assoc, BimoduleCategory.triangle_right]
      simp
  actionHom_def _ _ := rfl
  actionHomRight_id e F := by
    ext m
    exact MonoidalRightAction.actionHomRight_id e (F.toFunctor.obj m)
  id_actionHomLeft e F := by
    ext m
    exact MonoidalRightAction.id_actionHomLeft e (F.toFunctor.obj m)
  actionHom_comp f₁ f₂ g₁ g₂ := by
    ext m
    have h := MonoidalRightAction.actionHom_comp (f₁.natTrans.app m) (f₂.natTrans.app m) g₁ g₂
    simp only [MonoidalRightAction.actionHom_def] at h
    exact h
  actionAssocIso_hom_naturality f g h := by
    ext m
    have h' := MonoidalRightAction.actionAssocIso_hom_naturality (f.natTrans.app m) g h
    simp only [MonoidalRightAction.actionHom_def] at h'
    exact h'
  actionUnitIso_hom_naturality f := by
    ext m
    exact MonoidalRightAction.actionUnitIso_hom_naturality (f.natTrans.app m)
  actionHomRight_whiskerRight f e F := by
    ext m
    exact MonoidalRightAction.actionHomRight_whiskerRight f e (F.toFunctor.obj m)
  whiskerRight_actionHomLeft e _ _ f F := by
    ext m
    exact MonoidalRightAction.whiskerRight_actionHomLeft e f (F.toFunctor.obj m)
  actionHom_associator e₁ e₂ e₃ F := by
    ext m
    exact MonoidalRightAction.actionHom_associator e₁ e₂ e₃ (F.toFunctor.obj m)
  actionHom_leftUnitor e F := by
    ext m
    exact MonoidalRightAction.actionHom_leftUnitor e (F.toFunctor.obj m)
  actionHom_rightUnitor e F := by
    ext m
    exact MonoidalRightAction.actionHom_rightUnitor e (F.toFunctor.obj m)

/-- Let `M` be a `(C, D)`-bimodule category and `L` a `(C, E)`-bimodule category. The category of
`C`-module functors from `M` to `L` is a `(D, E)`-bimodule category: `(d ⊙ₗ F ⊙ᵣ e) m` is
`F (m ⊙ᵣ d) ⊙ᵣ e`, and the middle associativity constraint has identity components. -/
@[instance_reducible]
def bimoduleStructure : BimoduleStructure D E (ModuleFunctor C M L) where
  leftAction := leftAction
  rightAction := rightAction
  middle d F e := ModuleFunctor.isoMk (Functor.associator _ _ _) fun c m => by
    change 𝟙 (F.toFunctor.obj ((c ⊙ₗ m) ⊙ᵣ d) ⊙ᵣ e) ≫
        F.toFunctor.map (BimoduleCategory.middleAssocIso c m d).hom ⊵ᵣ e ≫
          δₗ F.toFunctor c (m ⊙ᵣ d) ⊵ᵣ e ≫
            (BimoduleCategory.middleAssocIso c (F.toFunctor.obj (m ⊙ᵣ d)) e).hom =
      ((F.toFunctor.map (BimoduleCategory.middleAssocIso c m d).hom ≫
          δₗ F.toFunctor c (m ⊙ᵣ d)) ⊵ᵣ e ≫
        (BimoduleCategory.middleAssocIso c (F.toFunctor.obj (m ⊙ᵣ d)) e).hom) ≫
          c ⊴ₗ 𝟙 (F.toFunctor.obj (m ⊙ᵣ d) ⊙ᵣ e)
    simp
  middle_hom_naturality {d d' F G e e'} f g h := by
    ext m
    change ((F.toFunctor.map (m ⊴ᵣ f) ≫ g.natTrans.app (m ⊙ᵣ d')) ⊵ᵣ e ≫
        G.toFunctor.obj (m ⊙ᵣ d') ⊴ᵣ h) ≫ 𝟙 (G.toFunctor.obj (m ⊙ᵣ d') ⊙ᵣ e') =
      𝟙 (F.toFunctor.obj (m ⊙ᵣ d) ⊙ᵣ e) ≫ F.toFunctor.map (m ⊴ᵣ f) ⊵ᵣ e ≫
        g.natTrans.app (m ⊙ᵣ d') ⊵ᵣ e ≫ G.toFunctor.obj (m ⊙ᵣ d') ⊴ᵣ h
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.comp_id,
      Category.id_comp]
  pentagon_left d d' F e := by
    ext m
    change F.toFunctor.map (αᵣ m d d').hom ⊵ᵣ e ≫ 𝟙 _ ≫ 𝟙 _ =
      𝟙 _ ≫ F.toFunctor.map (αᵣ m d d').hom ⊵ᵣ e
    simp
  pentagon_right d F e e' := by
    ext m
    change 𝟙 _ ≫ (αᵣ (F.toFunctor.obj (m ⊙ᵣ d)) e e').hom =
      (αᵣ (F.toFunctor.obj (m ⊙ᵣ d)) e e').hom ≫
        𝟙 (F.toFunctor.obj (m ⊙ᵣ d) ⊙ᵣ e) ⊵ᵣ e' ≫ 𝟙 _
    simp

end Published3.ModuleFunctorAction
