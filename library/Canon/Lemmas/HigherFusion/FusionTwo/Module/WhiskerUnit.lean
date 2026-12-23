import Canon.Lemmas.HigherFusion.FusionTwo.Module.UnitorOmega
import Canon.Lemmas.HigherFusion.FusionTwo.Module.WhiskerNaturality

/-!
# Whiskering by an identity

A module transformation restricted along an identity, or mapped by one, has its own comparison,
read through the isomorphisms between the 1-morphisms `χ`.

## Main results

* `HigherFusion.ModuleTwoFunctor.preComparison_id`,
  `HigherFusion.ModuleTwoFunctor.postComparison_id`: the two correspondences.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

open ModuleTwoFunctorData ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F G : ModuleTwoFunctor A B}

/-- Restricting along the identity. -/
theorem preComparison_id (θ : Transformation F G) (c : C) (m : M) :
    (preComparison (ModuleTwoFunctor.id A) θ c m).hom ≫
        B.actHom (𝟙 c) (θ.trans.app m) ◁ (leftUnitχIso G c m).hom =
      (leftUnitχIso F c m).hom ▷ θ.trans.app (A.actObj c m) ≫ (θ.comparison c m).hom := by
  let f := F.χApp c m
  let g := G.χApp c m
  let t := θ.trans.app (A.actObj c m)
  let u : A.actObj c m ⟶ A.actObj c m := 𝟙 _
  let T₀ := B.actHom (𝟙 c) (θ.trans.app m)
  let κ : f ≫ t ⟶ T₀ ≫ g := (θ.comparison c m).hom
  change ((α_ f (F.map u) t).hom ≫ f ◁ (θ.trans.naturality u).hom ≫ (α_ f t (G.map u)).inv ≫
      κ ▷ G.map u ≫ (α_ T₀ g (G.map u)).hom) ≫
      T₀ ◁ (g ◁ (G.mapId _).hom ≫ (ρ_ g).hom) =
    (f ◁ (F.mapId _).hom ≫ (ρ_ f).hom) ▷ t ≫ κ
  calc
    _ = 𝟙 _ ⊗≫ f ◁ (θ.trans.naturality u).hom ⊗≫
          (κ ▷ G.map u ≫ (T₀ ≫ g) ◁ (G.mapId _).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ ((θ.trans.naturality u).hom ≫ t ◁ (G.mapId _).hom) ⊗≫ κ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      dsimp only [u]
      rw [θ.trans.naturality_id]; bicategory

/-- The image under the identity. -/
theorem postComparison_id (θ : Transformation F G) (c : C) (m : M) :
    (postComparison θ (ModuleTwoFunctor.id B) c m).hom ≫
        B.actHom (𝟙 c) (θ.trans.app m) ◁ (rightUnitχIso G c m).hom =
      (rightUnitχIso F c m).hom ▷ θ.trans.app (A.actObj c m) ≫ (θ.comparison c m).hom := by
  let f := F.χApp c m
  let g := G.χApp c m
  let t := θ.trans.app (A.actObj c m)
  let T₀ := B.actHom (𝟙 c) (θ.trans.app m)
  let κ : f ≫ t ⟶ T₀ ≫ g := (θ.comparison c m).hom
  change ((α_ (𝟙 _) f t).hom ≫ 𝟙 _ ◁ (𝟙 _ ≫ κ ≫ 𝟙 _) ≫ (α_ (𝟙 _) T₀ g).inv ≫
      ((λ_ T₀).hom ≫ (ρ_ T₀).inv) ▷ g ≫ (α_ T₀ (𝟙 _) g).hom) ≫ T₀ ◁ (λ_ g).hom =
    (λ_ f).hom ▷ t ≫ κ
  bicategory

end HigherFusion.ModuleTwoFunctor
