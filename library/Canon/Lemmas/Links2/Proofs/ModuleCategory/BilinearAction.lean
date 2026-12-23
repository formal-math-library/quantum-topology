/-
Bilinear actions of linear monoidal categories: the class of the proofs and the official one.
-/
import Canon.Other.Proofs.Category.Fusion.ModuleCategory
import Canon.TensorCat.ModuleCategory

/-!
# Bilinear actions

An action of a linear monoidal category on a linear category is bilinear, in the sense of
`Canon.IsBilinearAction`, exactly when it is a linear module category, in the sense of the official
`TensorCat.ActionLinear`.
-/

open CategoryTheory MonoidalCategory

namespace Published2.Links.ModuleCategory

universe w v₁ u₁ v₂ u₂

/-- For every semiring `R` and every action of an `R`-linear monoidal category `C` on an `R`-linear
category `M`, the action is bilinear in the sense of the proofs exactly when it is linear in the
official sense. -/
theorem isBilinearAction_iff_actionLinear (R : Type w) [Semiring R] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear R C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M]
    [Preadditive M] [Linear R M] [MonoidalLeftAction C M] :
    Canon.IsBilinearAction R C M ↔ TensorCat.ActionLinear R C M :=
  ⟨fun h => ⟨h.add_actionHomLeft, h.actionHomRight_add, h.smul_actionHomLeft,
    h.actionHomRight_smul⟩,
  fun h => ⟨h.add_actionHomLeft, h.smul_actionHomLeft, h.actionHomRight_add,
    h.actionHomRight_smul⟩⟩

end Published2.Links.ModuleCategory
