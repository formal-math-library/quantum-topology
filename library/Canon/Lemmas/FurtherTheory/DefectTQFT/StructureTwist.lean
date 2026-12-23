/-
Twisting the structure morphisms of module functors by a monoidal automorphism of the identity.
-/
import Canon.CategoryTheory.Monoidal.Module.Transformation

/-!
# Twisted structure morphisms

A monoidal automorphism `χ` of the identity of `C` turns the structure morphisms of a module
functor into new ones, and module transformations stay module transformations.

* `FurtherTheory.StructureTwist.Twist.apply`: the twisted structure.
* `FurtherTheory.StructureTwist.Twist.transform`: transformations for it.
-/

universe v' u'

namespace FurtherTheory.StructureTwist

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.OplaxLeftLinear
  Functor.LaxLeftLinear

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] {M N : Type*} [Category M]
  [Category N] [MonoidalLeftAction C M] [MonoidalLeftAction C N]

/-- A monoidal automorphism of the identity of `C`. -/
structure Twist (C : Type u') [Category.{v'} C] [MonoidalCategory C] where
  app : ∀ c : C, c ≅ c
  natural {c d : C} (f : c ⟶ d) : f ≫ (app d).hom = (app c).hom ≫ f
  tensor (c d : C) : (app (c ⊗ d)).hom = (app c).hom ⊗ₘ (app d).hom
  unit : (app (𝟙_ C)).hom = 𝟙 _

/-- A twist that is not the identity, if there is one. -/
noncomputable def twist (C : Type u') [Category.{v'} C] [MonoidalCategory C] : Twist C :=
  open Classical in
  if h : ∃ χ : Twist C, ∃ c, (χ.app c).hom ≠ 𝟙 c then h.choose
  else ⟨fun c => Iso.refl c, by simp, by simp, rfl⟩

/-- The inverse twist is natural. -/
theorem Twist.natural_inv (χ : Twist C) {c d : C} (f : c ⟶ d) :
    f ≫ (χ.app d).inv = (χ.app c).inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, χ.natural, Iso.inv_hom_id_assoc]

/-- The inverse twist is monoidal. -/
theorem Twist.tensor_inv (χ : Twist C) (c d : C) :
    (χ.app (c ⊗ d)).inv = (χ.app c).inv ⊗ₘ (χ.app d).inv := by
  rw [← cancel_epi (χ.app (c ⊗ d)).hom, Iso.hom_inv_id, χ.tensor, tensorHom_comp_tensorHom]
  simp

/-- The inverse of a twist. -/
def Twist.symm (χ : Twist C) : Twist C where
  app c := (χ.app c).symm
  natural f := χ.natural_inv f
  tensor := χ.tensor_inv
  unit := by
    have h := (χ.app (𝟙_ C)).hom_inv_id
    rw [χ.unit, Category.id_comp] at h
    exact h

/-- Structure isomorphisms followed by a twist. -/
@[instance_reducible]
def Twist.apply (χ : Twist C) (F : M ⥤ N) (a : F.LeftLinear C) :
    F.LeftLinear C :=
  letI := a
  { μₗ := fun c m => (χ.app c).inv ⊵ₗ F.obj m ≫ μₗ F c m
    δₗ := fun c m => δₗ F c m ≫ (χ.app c).hom ⊵ₗ F.obj m
    μₗ_naturality_left := fun {c c'} f m => by
      rw [← comp_actionHomLeft_assoc, χ.natural_inv, comp_actionHomLeft_assoc, Category.assoc,
        μₗ_naturality_left]
    μₗ_naturality_right := fun c {m m'} f => by
      rw [← Category.assoc, action_exchange, Category.assoc, μₗ_naturality_right, Category.assoc]
    μₗ_associativity := fun c c' m => by
      rw [Category.assoc, μₗ_associativity]
      have : (χ.app (c ⊗ c')).inv ⊵ₗ F.obj m ≫ (αₗ c c' (F.obj m)).hom =
          (αₗ c c' (F.obj m)).hom ≫ c ⊴ₗ (χ.app c').inv ⊵ₗ F.obj m ≫
            (χ.app c).inv ⊵ₗ (c' ⊙ₗ F.obj m) := by
        rw [χ.tensor_inv, tensorHom_def']
        simp
      rw [reassoc_of% this, actionHomRight_comp_assoc, ← action_exchange_assoc]
    μₗ_unitality := fun m => by
      have : (χ.app (𝟙_ C)).inv = 𝟙 _ := χ.symm.unit
      simp [this]
    δₗ_naturality_left := fun {c c'} f m => by
      rw [δₗ_naturality_left_assoc, ← comp_actionHomLeft, χ.natural, comp_actionHomLeft,
        Category.assoc]
    δₗ_naturality_right := fun c {m m'} f => by
      rw [δₗ_naturality_right_assoc, Category.assoc, action_exchange]
    δₗ_associativity := fun c c' m => by
      have : (χ.app (c ⊗ c')).hom ⊵ₗ F.obj m ≫ (αₗ c c' (F.obj m)).hom =
          (αₗ c c' (F.obj m)).hom ≫ c ⊴ₗ (χ.app c').hom ⊵ₗ F.obj m ≫
            (χ.app c).hom ⊵ₗ (c' ⊙ₗ F.obj m) := by
        rw [χ.tensor, tensorHom_def']
        simp
      simp only [Category.assoc, this, actionHomRight_comp]
      rw [δₗ_associativity_assoc, ← action_exchange_assoc, action_exchange]
    δₗ_unitality_inv := fun m => by
      simp [χ.unit]
    μₗ_comp_δₗ := fun c m => by simp [← comp_actionHomLeft]
    δₗ_comp_μₗ := fun c m => by
      rw [Category.assoc, ← comp_actionHomLeft_assoc, Iso.hom_inv_id, id_actionHomLeft,
        Category.id_comp, Functor.LeftLinear.δₗ_comp_μₗ] }

/-- A module transformation stays one when both structures are twisted. -/
theorem Twist.transform (χ : Twist C) {F G : M ⥤ N} {a : F.LeftLinear C} {b : G.LeftLinear C}
    {τ : F ⟶ G} (h : τ.IsLeftModuleTransformation C) :
    letI := χ.apply F a
    letI := χ.apply G b
    τ.IsLeftModuleTransformation C := fun c m => by
  change ((letI := a; δₗ F c m) ≫ (χ.app c).hom ⊵ₗ F.obj m) ≫ c ⊴ₗ τ.app m =
    τ.app (c ⊙ₗ m) ≫ (letI := b; δₗ G c m) ≫ (χ.app c).hom ⊵ₗ G.obj m
  rw [Category.assoc, ← action_exchange, reassoc_of% (h c m)]

end FurtherTheory.StructureTwist
