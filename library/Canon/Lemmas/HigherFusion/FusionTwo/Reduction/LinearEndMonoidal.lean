/-
The dual of a module with a free retraction is a linear monoidal 2-category.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.HigherFusion.FusionTwo.EndMonoidal
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.LinearEndHom

/-!
# Composition in the dual is linear

Composition of linear module 2-functors is linear in each variable on module modifications, so
with a free retraction the dual is a linear monoidal 2-category.

* `HigherFusion.Reduction.FreeRetraction.isLinear_monoidal`: the dual is linear.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction.FreeRetraction

open ModuleTwoFunctor

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M] {A : ModuleTwoCategory MC M} [A.IsLinear k]
  (R : FreeRetraction k A) (hM : ∀ a b : M, Linear.IsFiniteSemisimple k (a ⟶ b))

include R hM in
/-- **Composition makes the dual a linear monoidal 2-category.** -/
theorem isLinear_monoidal : (LinearModuleEnd.monoidal k A).IsLinear k where
  toLocallyLinear := R.locallyLinear_linearEnd hM
  map₂_add_smul_right {a b a' b' f g f' g'} η θ θ' c := InducedBicategory.hom₂_ext <|
    modification_ext fun m => by
      change a'.1.map₂ (η.hom.1.as.app m) ▷ f'.hom.trans.app (b.1.obj m) ≫
          a'.1.map (g.hom.trans.app m) ◁
            (θ.hom.1.as.app (b.1.obj m) + c • θ'.hom.1.as.app (b.1.obj m)) =
        a'.1.map₂ (η.hom.1.as.app m) ▷ f'.hom.trans.app (b.1.obj m) ≫
            a'.1.map (g.hom.trans.app m) ◁ θ.hom.1.as.app (b.1.obj m) +
          c • (a'.1.map₂ (η.hom.1.as.app m) ▷ f'.hom.trans.app (b.1.obj m) ≫
            a'.1.map (g.hom.trans.app m) ◁ θ'.hom.1.as.app (b.1.obj m))
      simp [LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.whiskerLeft_smul,
        Linear.comp_smul]
  map₂_add_smul_left {a b a' b' f g f' g'} η η' θ c := InducedBicategory.hom₂_ext <|
    modification_ext fun m => by
      have := a'.2.additive (a.1.obj m) (b.1.obj m)
      have := a'.2.linear (a.1.obj m) (b.1.obj m)
      let G := a'.1.toPseudofunctor.mapFunctor (a.1.obj m) (b.1.obj m)
      change G.map (η.hom.1.as.app m + c • η'.hom.1.as.app m) ▷ f'.hom.trans.app (b.1.obj m) ≫
          a'.1.map (g.hom.trans.app m) ◁ θ.hom.1.as.app (b.1.obj m) =
        G.map (η.hom.1.as.app m) ▷ f'.hom.trans.app (b.1.obj m) ≫
            a'.1.map (g.hom.trans.app m) ◁ θ.hom.1.as.app (b.1.obj m) +
          c • (G.map (η'.hom.1.as.app m) ▷ f'.hom.trans.app (b.1.obj m) ≫
            a'.1.map (g.hom.trans.app m) ◁ θ.hom.1.as.app (b.1.obj m))
      rw [G.map_add, G.map_smul, LocallyLinear.add_whiskerRight (k := k),
        LocallyLinear.smul_whiskerRight]
      exact (Preadditive.add_comp _ _ _ _ _ _).trans (congrArg _ (Linear.smul_comp _ _ _ _ _ _))

end HigherFusion.Reduction.FreeRetraction
