import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Coherence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.EndBraiding

/-!
# The interchange in the module endofunctors with the opposite product

In the monoidal 2-category of module endofunctors whose product `F ⊗ G` is `G` followed by `F`, the
interchange of two endotransformations `f` and `g` of the identity has as components the inverses of
the naturality squares of `f` at the components of `g`.

* `FurtherProofs.EmergentFermions.endSwap_oppEnd_app`
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

section Components

variable {k A} {f g : LinearModuleEnd.unit k A ⟶ LinearModuleEnd.unit k A} (m : M)

/-- Pairing `(f, 1)` with `(1, g)`. -/
theorem component_oppTensorator_left : component m
      (tensorator (OppEnd.tensorAssociator k A).tensor f (𝟙 _) (𝟙 _) g ≪≫
        (OppEnd.tensorAssociator k A).tensorHomIso (ρ_ f) (λ_ g)).hom =
    ((λ_ (f.hom.trans.app m)).hom ▷ (g.hom.trans.app m ≫ 𝟙 m) ≫
      f.hom.trans.app m ◁ (ρ_ (g.hom.trans.app m)).hom) ≫
        (f.hom.trans.naturality (g.hom.trans.app m)).inv := by
  let a : m ⟶ m := f.hom.trans.app m
  let b : m ⟶ m := g.hom.trans.app m
  let τ : b ≫ a ≅ a ≫ b := f.hom.trans.naturality (g.hom.trans.app m)
  change (((((α_ (𝟙 m) a (b ≫ 𝟙 m)).hom ≫
      𝟙 m ◁ (((α_ a b (𝟙 m)).inv ≫ τ.inv ▷ 𝟙 m) ≫ (α_ b a (𝟙 m)).hom)) ≫
      (α_ (𝟙 m) b (a ≫ 𝟙 m)).inv) ≫ (𝟙 m ≫ b) ◁ 𝟙 (a ≫ 𝟙 m)) ≫
        𝟙 (𝟙 m ≫ b) ▷ (a ≫ 𝟙 m)) ≫
      (λ_ b).hom ▷ (a ≫ 𝟙 m) ≫ b ◁ (ρ_ a).hom =
    ((λ_ a).hom ▷ (b ≫ 𝟙 m) ≫ a ◁ (ρ_ b).hom) ≫ τ.inv
  bicategory

/-- Pairing `(1, g)` with `(f, 1)`. -/
theorem component_oppTensorator_right : component m
      (tensorator (OppEnd.tensorAssociator k A).tensor (𝟙 _) f g (𝟙 _) ≪≫
        (OppEnd.tensorAssociator k A).tensorHomIso (λ_ f) (ρ_ g)).hom =
    (ρ_ (g.hom.trans.app m)).hom ▷ (𝟙 m ≫ f.hom.trans.app m) ≫
      g.hom.trans.app m ◁ (λ_ (f.hom.trans.app m)).hom := by
  change (((((α_ (g.hom.trans.app m) (𝟙 m) (𝟙 m ≫ f.hom.trans.app m)).hom ≫
      g.hom.trans.app m ◁ (((α_ (𝟙 m) (𝟙 m) (f.hom.trans.app m)).inv ≫
        ((λ_ (𝟙 m)).hom ≫ (ρ_ (𝟙 m)).inv) ▷ f.hom.trans.app m) ≫
        (α_ (𝟙 m) (𝟙 m) (f.hom.trans.app m)).hom)) ≫
      (α_ (g.hom.trans.app m) (𝟙 m) (𝟙 m ≫ f.hom.trans.app m)).inv) ≫
        (g.hom.trans.app m ≫ 𝟙 m) ◁ 𝟙 (𝟙 m ≫ f.hom.trans.app m)) ≫
        𝟙 (g.hom.trans.app m ≫ 𝟙 m) ▷ (𝟙 m ≫ f.hom.trans.app m)) ≫
      (ρ_ (g.hom.trans.app m)).hom ▷ (𝟙 m ≫ f.hom.trans.app m) ≫
        g.hom.trans.app m ◁ (λ_ (f.hom.trans.app m)).hom = _
  bicategory

/-- The left unitor read on the right one: the identification of the unitors cancels. -/
theorem component_oppLeftSquare
    (θ : (OppEnd.tensorUnit k A).lApp (LinearModuleEnd.unit k A) ≅
      (OppEnd.tensorUnit k A).rApp (LinearModuleEnd.unit k A)) : component m
      (whiskerRightIso θ.symm g ≪≫ ((OppEnd.tensorUnit k A).lNat g).symm ≪≫
        whiskerLeftIso _ θ).hom =
    (λ_ (g.hom.trans.app m)).hom ≫ (ρ_ (g.hom.trans.app m)).inv ≫
      (ρ_ (g.hom.trans.app m)).inv ▷ 𝟙 m := by
  let b : m ⟶ m := g.hom.trans.app m
  let u : 𝟙 m ⟶ 𝟙 m := component m θ.hom
  let u' : 𝟙 m ⟶ 𝟙 m := component m θ.inv
  have hu : u' ≫ u = 𝟙 (𝟙 m) := congrArg (component m) θ.inv_hom_id
  have hn : b ◁ u ≫ ((ρ_ b).hom ≫ (λ_ b).inv) = ((ρ_ b).hom ≫ (λ_ b).inv) ≫ u ▷ b :=
    θ.hom.hom.1.as.naturality b
  change u' ▷ b ≫ (((λ_ b).hom ≫ (ρ_ b).inv) ≫ ((ρ_ b).inv ≫ b ◁ 𝟙 (𝟙 m)) ▷ 𝟙 m) ≫
      (b ≫ 𝟙 m) ◁ u = (λ_ b).hom ≫ (ρ_ b).inv ≫ (ρ_ b).inv ▷ 𝟙 m
  calc _ = 𝟙 _ ⊗≫ u' ▷ b ≫ ((λ_ b).hom ≫ (ρ_ b).inv) ≫ (b ◁ u ≫ ((ρ_ b).hom ≫ (λ_ b).inv)) ⊗≫
        𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (u' ≫ u) ▷ b ⊗≫ 𝟙 _ := by rw [hn]; bicategory
    _ = _ := by rw [hu]; bicategory

/-- The interchange, for endotransformations of the identity 2-functor. -/
theorem component_endSwap_oppEnd
    (θ : (OppEnd.tensorUnit k A).lApp (LinearModuleEnd.unit k A) ≅
      (OppEnd.tensorUnit k A).rApp (LinearModuleEnd.unit k A))
    (f g : LinearModuleEnd.unit k A ⟶ LinearModuleEnd.unit k A) (m : M) :
    component m ((OppEnd.tensorUnit k A).endSwap θ f g).hom =
      (f.hom.trans.naturality (g.hom.trans.app m)).inv := by
  let U := OppEnd.tensorUnit k A
  let a : m ⟶ m := f.hom.trans.app m
  let b : m ⟶ m := g.hom.trans.app m
  let τ : b ≫ a ≅ a ≫ b := f.hom.trans.naturality (g.hom.trans.app m)
  let R := U.endTensorRightFirst θ f g
  let L : U.rApp U.unit ≫ f ≫ g ≅ _ := U.endTensorLeftFirst θ f g
  have h : 𝟙 m ◁ component m (U.endSwap θ f g).hom ≫ component m R.hom = component m L.hom := by
    exact congrArg (component m) ((Iso.eq_comp_inv _).1 (whiskerLeft_endSwap U θ f g))
  have hR : component m R.hom ≫ component m R.inv = 𝟙 _ :=
    congrArg (component m) R.hom_inv_id
  have hτ : 𝟙 m ◁ τ.inv ≫ component m R.hom = component m L.hom := by
    change 𝟙 m ◁ τ.inv ≫ ((α_ (𝟙 m) b a).inv ≫ component m (whiskerRightIso θ.symm g ≪≫
        (U.lNat g).symm ≪≫ whiskerLeftIso _ θ).hom ▷ a ≫ (α_ (b ≫ 𝟙 m) (𝟙 m) a).hom ≫
        (b ≫ 𝟙 m) ◁ component m (U.rNat f).inv ≫ (α_ (b ≫ 𝟙 m) (𝟙 m ≫ a) (𝟙 m)).inv ≫
        component m (tensorator (OppEnd.tensorAssociator k A).tensor (𝟙 _) f g (𝟙 _) ≪≫
          (OppEnd.tensorAssociator k A).tensorHomIso (λ_ f) (ρ_ g)).hom ▷ 𝟙 m) =
      (α_ (𝟙 m) a b).inv ≫ component m (U.rNat f).inv ▷ b ≫ (α_ (𝟙 m ≫ a) (𝟙 m) b).hom ≫
        (𝟙 m ≫ a) ◁ component m (whiskerRightIso θ.symm g ≪≫
          (U.lNat g).symm ≪≫ whiskerLeftIso _ θ).hom ≫
        (α_ (𝟙 m ≫ a) (b ≫ 𝟙 m) (𝟙 m)).inv ≫
        component m (tensorator (OppEnd.tensorAssociator k A).tensor f (𝟙 _) (𝟙 _) g ≪≫
          (OppEnd.tensorAssociator k A).tensorHomIso (ρ_ f) (λ_ g)).hom ▷ 𝟙 m
    have hr : component m (U.rNat f).inv =
        ((λ_ a).hom ≫ (ρ_ a).inv) ≫ ((λ_ a).inv ≫ 𝟙 (𝟙 m) ▷ a) ▷ 𝟙 m := rfl
    rw [hr, component_oppLeftSquare, component_oppTensorator_left, component_oppTensorator_right]
    change 𝟙 m ◁ τ.inv ≫ (α_ (𝟙 m) b a).inv ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ (_ ≫ τ.inv) ▷ 𝟙 m
    bicategory
  have : IsIso (component m R.hom) :=
    ⟨component m R.inv, hR, congrArg (component m) R.inv_hom_id⟩
  exact (whiskerLeft_iff _ _).1 ((cancel_mono (component m R.hom)).1 (h.trans hτ.symm))

end Components

/-- **The interchange of two endotransformations of the identity in the opposite product**, at an
object. -/
theorem endSwap_oppEnd_app
    (θ : (OppEnd.monoidal k A).tensorUnit.lApp (OppEnd.monoidal k A).tensorUnit.unit ≅
      (OppEnd.monoidal k A).tensorUnit.rApp (OppEnd.monoidal k A).tensorUnit.unit)
    (f g : (OppEnd.monoidal k A).tensorUnit.unit ⟶ (OppEnd.monoidal k A).tensorUnit.unit) (m : M) :
    ((OppEnd.monoidal k A).tensorUnit.endSwap θ f g).hom.hom.1.as.app m =
      (f.hom.trans.naturality (g.hom.trans.app m)).inv :=
  component_endSwap_oppEnd θ f g m

end FurtherProofs.EmergentFermions

end
