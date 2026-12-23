/-
The interchange of endotransformations of the identity of a module 2-category.
-/
import Canon.HigherFusion.FusionTwo.EndMonoidal
import Canon.Lemmas.HigherFusion.FusionTwo.UnitSwap

/-!
# The interchange in the module endofunctors

In the monoidal 2-category of module endofunctors the interchange of two endotransformations `f`
and `g` of the identity has as components the naturality squares of `g` at the components of `f`.

* `HigherFusion.Reduction.whiskerLeft_endSwap`: the interchange under the right unitor.
* `HigherFusion.Reduction.endSwap_app`: its components in the module endofunctors.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

/-- The interchange, whiskered by the right unitor at the unit, is the two readings composed. -/
theorem whiskerLeft_endSwap {M : Type u₁} [Bicategory.{w₁, v₁} M] {S : TensorAssociator M}
    (U : TensorUnit S) (θ : U.lApp U.unit ≅ U.rApp U.unit) (f g : U.unit ⟶ U.unit) :
    U.rApp U.unit ◁ (U.endSwap θ f g).hom =
      (U.endTensorLeftFirst θ f g ≪≫ (U.endTensorRightFirst θ f g).symm).hom := by
  let e := UnitBraiding.unitEquivalence U
  generalize hX : (U.endTensorLeftFirst θ f g ≪≫ (U.endTensorRightFirst θ f g).symm) = X
  have : (precomp U.unit (U.rApp U.unit)).IsEquivalence :=
    (e.symm.precompEquivalence U.unit).isEquivalence_functor
  obtain ⟨x, hx⟩ := (precomp U.unit (U.rApp U.unit)).map_surjective X.hom
  have hx' : U.rApp U.unit ◁ x = X.hom := hx
  rw [show (U.endSwap θ f g).hom = x from ?_, hx']
  simp only [TensorUnit.endSwap, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  rw [show (U.endTensorLeftFirst θ f g).hom ≫ (U.endTensorRightFirst θ f g).inv = X.hom from
    congrArg Iso.hom hX, ← hx']
  calc _ = 𝟙 _ ⊗≫ ((U.rCounitIso U.unit).inv ▷ (f ≫ g) ≫ (U.rInvApp U.unit ≫ U.rApp U.unit) ◁ x)
        ⊗≫ (U.rCounitIso U.unit).hom ▷ (g ≫ f) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ x ⊗≫ ((U.rCounitIso U.unit).inv ≫ (U.rCounitIso U.unit).hom) ▷ (g ≫ f) ⊗≫
        𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

section Components

variable {k A} {f g : LinearModuleEnd.unit k A ⟶ LinearModuleEnd.unit k A} (m : M)

/-- The component of a 2-morphism of module endofunctors at an object. -/
abbrev component {F G : LinearModuleEnd k A} {p q : F ⟶ G} (x : p ⟶ q) :
    p.hom.trans.app m ⟶ q.hom.trans.app m :=
  x.hom.1.as.app m

/-- The square of the right unitor at the unit. -/
theorem component_rNat : component m ((LinearModuleEnd.tensorUnit k A).rNat f).hom =
    ((f.hom.trans.app m ◁ 𝟙 (𝟙 m) ≫ (ρ_ (f.hom.trans.app m)).hom) ▷ 𝟙 m) ≫
      (ρ_ (f.hom.trans.app m)).hom ≫ (λ_ (f.hom.trans.app m)).inv :=
  rfl

/-- The square of the left unitor at the unit. -/
theorem component_lNat : component m ((LinearModuleEnd.tensorUnit k A).lNat g).hom =
    ((𝟙 (𝟙 m) ▷ g.hom.trans.app m ≫ (λ_ (g.hom.trans.app m)).hom) ▷ 𝟙 m) ≫
      (ρ_ (g.hom.trans.app m)).hom ≫ (λ_ (g.hom.trans.app m)).inv :=
  rfl

/-- Pairing `(f, 1)` with `(1, g)`. -/
theorem component_tensorator_left : component m
      (tensorator (LinearModuleEnd.tensorAssociator k A).tensor f (𝟙 _) (𝟙 _) g ≪≫
        (LinearModuleEnd.tensorAssociator k A).tensorHomIso (ρ_ f) (λ_ g)).hom =
    (ρ_ (f.hom.trans.app m)).hom ▷ (𝟙 m ≫ g.hom.trans.app m) ≫
      f.hom.trans.app m ◁ (λ_ (g.hom.trans.app m)).hom := by
  change (((((α_ (f.hom.trans.app m) (𝟙 m) (𝟙 m ≫ g.hom.trans.app m)).hom ≫
      f.hom.trans.app m ◁ (((α_ (𝟙 m) (𝟙 m) (g.hom.trans.app m)).inv ≫
        ((λ_ (𝟙 m)).hom ≫ (ρ_ (𝟙 m)).inv) ▷ g.hom.trans.app m) ≫
        (α_ (𝟙 m) (𝟙 m) (g.hom.trans.app m)).hom)) ≫
      (α_ (f.hom.trans.app m) (𝟙 m) (𝟙 m ≫ g.hom.trans.app m)).inv) ≫
        (f.hom.trans.app m ≫ 𝟙 m) ◁ 𝟙 (𝟙 m ≫ g.hom.trans.app m)) ≫
        𝟙 (f.hom.trans.app m ≫ 𝟙 m) ▷ (𝟙 m ≫ g.hom.trans.app m)) ≫
      (ρ_ (f.hom.trans.app m)).hom ▷ (𝟙 m ≫ g.hom.trans.app m) ≫
        f.hom.trans.app m ◁ (λ_ (g.hom.trans.app m)).hom = _
  bicategory

/-- Pairing `(1, g)` with `(f, 1)`. -/
theorem component_tensorator_right : component m
      (tensorator (LinearModuleEnd.tensorAssociator k A).tensor (𝟙 _) f g (𝟙 _) ≪≫
        (LinearModuleEnd.tensorAssociator k A).tensorHomIso (λ_ f) (ρ_ g)).hom =
    ((λ_ (g.hom.trans.app m)).hom ▷ (f.hom.trans.app m ≫ 𝟙 m) ≫
      g.hom.trans.app m ◁ (ρ_ (f.hom.trans.app m)).hom) ≫
        (g.hom.trans.naturality (f.hom.trans.app m)).inv := by
  let a : m ⟶ m := f.hom.trans.app m
  let b : m ⟶ m := g.hom.trans.app m
  let τ : a ≫ b ≅ b ≫ a := g.hom.trans.naturality (f.hom.trans.app m)
  change (((((α_ (𝟙 m) b (a ≫ 𝟙 m)).hom ≫
      𝟙 m ◁ (((α_ b a (𝟙 m)).inv ≫ τ.inv ▷ 𝟙 m) ≫ (α_ a b (𝟙 m)).hom)) ≫
      (α_ (𝟙 m) a (b ≫ 𝟙 m)).inv) ≫ (𝟙 m ≫ a) ◁ 𝟙 (b ≫ 𝟙 m)) ≫
        𝟙 (𝟙 m ≫ a) ▷ (b ≫ 𝟙 m)) ≫
      (λ_ a).hom ▷ (b ≫ 𝟙 m) ≫ a ◁ (ρ_ b).hom =
    ((λ_ b).hom ▷ (a ≫ 𝟙 m) ≫ b ◁ (ρ_ a).hom) ≫ τ.inv
  bicategory

/-- The left unitor read on the right one: the identification of the unitors cancels. -/
theorem component_leftSquare (θ : (LinearModuleEnd.tensorUnit k A).lApp (LinearModuleEnd.unit k A) ≅
      (LinearModuleEnd.tensorUnit k A).rApp (LinearModuleEnd.unit k A)) : component m
      (whiskerRightIso θ.symm g ≪≫ ((LinearModuleEnd.tensorUnit k A).lNat g).symm ≪≫
        whiskerLeftIso _ θ).hom =
    (λ_ (g.hom.trans.app m)).hom ≫ (ρ_ (g.hom.trans.app m)).inv ≫
      (λ_ (g.hom.trans.app m)).inv ▷ 𝟙 m := by
  let b : m ⟶ m := g.hom.trans.app m
  let u : 𝟙 m ⟶ 𝟙 m := component m θ.hom
  let u' : 𝟙 m ⟶ 𝟙 m := component m θ.inv
  have hu : u' ≫ u = 𝟙 (𝟙 m) := congrArg (component m) θ.inv_hom_id
  have hn : b ◁ u ≫ ((ρ_ b).hom ≫ (λ_ b).inv) = ((ρ_ b).hom ≫ (λ_ b).inv) ≫ u ▷ b :=
    θ.hom.hom.1.as.naturality b
  change u' ▷ b ≫ (((λ_ b).hom ≫ (ρ_ b).inv) ≫ ((λ_ b).inv ≫ 𝟙 (𝟙 m) ▷ b) ▷ 𝟙 m) ≫
      (𝟙 m ≫ b) ◁ u = (λ_ b).hom ≫ (ρ_ b).inv ≫ (λ_ b).inv ▷ 𝟙 m
  calc _ = 𝟙 _ ⊗≫ u' ▷ b ≫ ((λ_ b).hom ≫ (ρ_ b).inv) ≫ (b ◁ u ≫ ((ρ_ b).hom ≫ (λ_ b).inv)) ⊗≫
        𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (u' ≫ u) ▷ b ⊗≫ 𝟙 _ := by rw [hn]; bicategory
    _ = _ := by rw [hu]; bicategory

end Components

/-- The interchange of two endotransformations of the identity, at an object. -/
theorem endSwap_app
    (θ : (LinearModuleEnd.tensorUnit k A).lApp (LinearModuleEnd.unit k A) ≅
      (LinearModuleEnd.tensorUnit k A).rApp (LinearModuleEnd.unit k A))
    (f g : LinearModuleEnd.unit k A ⟶ LinearModuleEnd.unit k A) (m : M) :
    ((LinearModuleEnd.tensorUnit k A).endSwap θ f g).hom.hom.1.as.app m =
      (g.hom.trans.naturality (f.hom.trans.app m)).hom := by
  let U := LinearModuleEnd.tensorUnit k A
  let a : m ⟶ m := f.hom.trans.app m
  let b : m ⟶ m := g.hom.trans.app m
  let τ : a ≫ b ≅ b ≫ a := g.hom.trans.naturality (f.hom.trans.app m)
  let R := U.endTensorRightFirst θ f g
  let L : U.rApp U.unit ≫ f ≫ g ≅ _ := U.endTensorLeftFirst θ f g
  have h : 𝟙 m ◁ component m (U.endSwap θ f g).hom ≫ component m R.hom = component m L.hom := by
    exact congrArg (component m) ((Iso.eq_comp_inv _).1 (whiskerLeft_endSwap U θ f g))
  have hR : component m R.hom ≫ component m R.inv = 𝟙 _ :=
    congrArg (component m) R.hom_inv_id
  have hτ : 𝟙 m ◁ τ.hom ≫ component m R.hom = component m L.hom := by
    change 𝟙 m ◁ τ.hom ≫ ((α_ (𝟙 m) b a).inv ≫ component m (whiskerRightIso θ.symm g ≪≫
        (U.lNat g).symm ≪≫ whiskerLeftIso _ θ).hom ▷ a ≫ (α_ (𝟙 m ≫ b) (𝟙 m) a).hom ≫
        (𝟙 m ≫ b) ◁ component m (U.rNat f).inv ≫ (α_ (𝟙 m ≫ b) (a ≫ 𝟙 m) (𝟙 m)).inv ≫
        component m (tensorator (LinearModuleEnd.tensorAssociator k A).tensor (𝟙 _) f g (𝟙 _) ≪≫
          (LinearModuleEnd.tensorAssociator k A).tensorHomIso (λ_ f) (ρ_ g)).hom ▷ 𝟙 m) =
      (α_ (𝟙 m) a b).inv ≫ component m (U.rNat f).inv ▷ b ≫ (α_ (a ≫ 𝟙 m) (𝟙 m) b).hom ≫
        (a ≫ 𝟙 m) ◁ component m (whiskerRightIso θ.symm g ≪≫
          (U.lNat g).symm ≪≫ whiskerLeftIso _ θ).hom ≫
        (α_ (a ≫ 𝟙 m) (𝟙 m ≫ b) (𝟙 m)).inv ≫
        component m (tensorator (LinearModuleEnd.tensorAssociator k A).tensor f (𝟙 _) (𝟙 _) g ≪≫
          (LinearModuleEnd.tensorAssociator k A).tensorHomIso (ρ_ f) (λ_ g)).hom ▷ 𝟙 m
    have hr : component m (U.rNat f).inv =
        ((λ_ a).hom ≫ (ρ_ a).inv) ≫ ((ρ_ a).inv ≫ a ◁ 𝟙 (𝟙 m)) ▷ 𝟙 m := rfl
    rw [hr, component_leftSquare, component_tensorator_left, component_tensorator_right]
    change _ = _
    calc _ = 𝟙 _ ⊗≫ (τ.hom ≫ τ.inv) ⊗≫ 𝟙 ((a ≫ b) ≫ 𝟙 m) := by bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  have : IsIso (component m R.hom) :=
    ⟨component m R.inv, hR, congrArg (component m) R.inv_hom_id⟩
  exact (whiskerLeft_iff _ _).1 ((cancel_mono (component m R.hom)).1 (h.trans hτ.symm))

end HigherFusion.Reduction

end
