import Canon.Other.Proofs.Category.RightModule
import Canon.TensorCat.RightModule

/-!
# Right modules over an algebra object

Let `A` be an algebra object of a monoidal category `C`. A right `A`-module is an object `X` with a
unital and associative action `X ⊗ A ⟶ X`, and a morphism of right modules is a morphism of `C`
that commutes with the actions. The library has this notion as `Canon.RightModule` and as
`TensorCat.RightMod`. The two categories are isomorphic over `C`.

## Main results

* `Published.Links.RightModule.homEquiv`: `Canon.RightModule.Hom` agrees with the morphisms of
  `TensorCat.RightMod`.
* `Published.Links.RightModule.equivalence`: the two categories of right modules are isomorphic.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace Published.Links.RightModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A]

/-- A right module of `Canon.RightModule` is one of `TensorCat.RightMod`, with the same object and
the same action. -/
@[simps]
def objEquiv : Canon.RightModule A ≃ TensorCat.RightMod A where
  toFun M := ⟨M.X, M.act, M.act_one, by rw [← M.act_mul, Iso.inv_hom_id_assoc]⟩
  invFun M := ⟨M.X, M.act, M.act_one, by rw [M.act_mul, Iso.hom_inv_id_assoc]⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {A}

/-- **Morphisms of right modules agree**: `Canon.RightModule.Hom` is the type of morphisms of
`TensorCat.RightMod`, with the same underlying morphisms. -/
@[simps]
def homEquiv (M N : Canon.RightModule A) :
    Canon.RightModule.Hom M N ≃ (objEquiv A M ⟶ objEquiv A N) where
  toFun f := ⟨f.hom, f.act_hom⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (A)

/-- The functor from `Canon.RightModule` to `TensorCat.RightMod` that keeps objects, actions and
morphisms. -/
@[simps]
def functor : Canon.RightModule A ⥤ TensorCat.RightMod A where
  obj := objEquiv A
  map {M N} := homEquiv M N

/-- The functor from `TensorCat.RightMod` to `Canon.RightModule` that keeps objects, actions and
morphisms. -/
@[simps]
def inverse : TensorCat.RightMod A ⥤ Canon.RightModule A where
  obj := (objEquiv A).symm
  map f := ⟨f.1, f.2⟩

/-- **Right modules agree**: `Canon.RightModule` and `TensorCat.RightMod` are isomorphic
categories, by `objEquiv` on objects and `homEquiv` on morphisms. -/
def equivalence : Canon.RightModule A ≌ TensorCat.RightMod A where
  functor := functor A
  inverse := inverse A
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp M := Category.id_comp ((functor A).map (𝟙 M))

end Published.Links.RightModule
