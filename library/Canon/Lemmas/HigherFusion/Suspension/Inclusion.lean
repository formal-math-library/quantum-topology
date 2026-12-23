/-
The inclusion of a delooping into the module categories is fully faithful.
-/
import Canon.HigherFusion.DeloopingInclusion
import Canon.Lemmas.TensorCat.Suspension.RegularHom
import Canon.Lemmas.TensorCat.Suspension.UnitSimple
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# The inclusion of a delooping is an equivalence on 1-morphism categories

Module transformations between the functors `a ↦ x ⊗ a` are the morphisms of `A`, and a module
endofunctor of the regular module category is such a functor.

## Main results

* `HigherFusion.Suspension.inclusion_mapFunctor_isEquivalence`.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory

open scoped MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherFusion.Suspension

open TensorCat CategoryTheory.SemisimpleModuleCat

variable (k : Type w) [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [IsFiniteAbelian k A]
  [IsSemisimple A]

@[simp]
theorem mulLeftMap_app {x y : A} (f : x ⟶ y) (a : A) : (mulLeftMap k f).1.app a = f ▷ a := rfl

@[simp]
theorem mulLeftOne_hom_app (a : A) : (mulLeftOne (A := A) k).hom.1.app a = (λ_ a).hom := rfl

@[simp]
theorem mulLeftComp_hom_app (x y a : A) :
    (mulLeftComp k x y).hom.1.app a = (α_ y x a).hom := rfl

/-- Module transformations between the functors `a ↦ x ⊗ a` are the morphisms of `A`. -/
theorem bijective_mulLeftMap (x y : A) :
    Function.Bijective (mulLeftMap k (x := x) (y := y)) := by
  refine ⟨fun f g h => ?_, fun η => ?_⟩
  · have h' : f ▷ 𝟙_ A = g ▷ 𝟙_ A :=
      congrArg (fun η : mulLeftHom k x ⟶ mulLeftHom k y => η.1.app (𝟙_ A)) h
    simpa using h'
  · refine ⟨(ρ_ x).inv ≫ η.1.app (𝟙_ A) ≫ (ρ_ y).hom,
      TensorCat.Suspension.regularHom_ext ?_⟩
    change ((ρ_ x).inv ≫ η.1.app (𝟙_ A) ≫ (ρ_ y).hom) ▷ 𝟙_ A = η.1.app (𝟙_ A)
    simp

/-- A module endofunctor of the regular module category is `a ↦ x ⊗ a` for its value `x` at the
unit. -/
def mulLeftValueIso (F : TensorCat.Suspension.regular k A ⟶ TensorCat.Suspension.regular k A) :
    mulLeftHom k (F.functor.obj (𝟙_ A)) ≅ F :=
  TensorCat.Suspension.regularHomIso _ F (ρ_ (F.functor.obj (𝟙_ A)))

section Inclusion

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive Cᴹᵒᵖ] [Linear k Cᴹᵒᵖ]
  [MonoidalPreadditive Cᴹᵒᵖ] [MonoidalLinear k Cᴹᵒᵖ] [IsMultifusion k Cᴹᵒᵖ]

omit [IsFiniteAbelian k A] [IsSemisimple A] in
/-- The inclusion is an equivalence on the categories of 1-morphisms. -/
theorem inclusion_mapFunctor_isEquivalence (a b : MonoidalSingleObj C) :
    ((inclusion k C).mapFunctor a b).IsEquivalence where
  faithful := ⟨fun h => congrArg Quiver.Hom.unmop ((bijective_mulLeftMap k _ _).1 h)⟩
  full := ⟨fun η =>
    ⟨((bijective_mulLeftMap k _ _).2 η).choose.unmop, ((bijective_mulLeftMap k _ _).2
        η).choose_spec⟩⟩
  essSurj := ⟨fun F => ⟨unmop (F.functor.obj (𝟙_ Cᴹᵒᵖ)), ⟨mulLeftValueIso k F⟩⟩⟩

end Inclusion

end HigherFusion.Suspension

end
