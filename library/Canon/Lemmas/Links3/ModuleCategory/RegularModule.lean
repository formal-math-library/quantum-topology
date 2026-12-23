/-
Morphisms of module functors out of a monoidal category.
-/
import Canon.CategoryTheory.Monoidal.Module.Category

/-!
# Morphisms of module functors out of a monoidal category

A monoidal category `C` acts on itself. A morphism between two module functors from `C` to a module
category is determined by its component at the unit object.
-/

namespace Published3

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe v u

variable {C L : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} L]
  [MonoidalLeftAction C L]

/-- Two morphisms of module functors out of `C` are equal if their components at the unit object
are. -/
theorem moduleNatTrans_ext_unit {F G : ModuleFunctor C C L} {η θ : F ⟶ G}
    (h : η.natTrans.app (𝟙_ C) = θ.natTrans.app (𝟙_ C)) : η = θ := by
  have key (ζ : F ⟶ G) (c : C) : δₗ F.toFunctor c (𝟙_ C) ≫ c ⊴ₗ ζ.natTrans.app (𝟙_ C) =
      F.toFunctor.map (ρ_ c).hom ≫ ζ.natTrans.app c ≫ G.toFunctor.map (ρ_ c).inv ≫
        δₗ G.toFunctor c (𝟙_ C) := by
    have h₁ : ζ.natTrans.app (c ⊗ 𝟙_ C) ≫ δₗ G.toFunctor c (𝟙_ C) =
        δₗ F.toFunctor c (𝟙_ C) ≫ c ⊴ₗ ζ.natTrans.app (𝟙_ C) := ζ.comm c (𝟙_ C)
    rw [← h₁, ← NatTrans.naturality_assoc, ← Functor.map_comp_assoc]
    simp
  ext c
  have hc := (key η c).symm.trans ((congrArg (δₗ F.toFunctor c (𝟙_ C) ≫ c ⊴ₗ ·) h).trans (key θ c))
  rwa [cancel_epi, cancel_mono] at hc

end Published3
