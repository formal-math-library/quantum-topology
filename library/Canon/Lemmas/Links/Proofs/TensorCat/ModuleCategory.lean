import Canon.Lemmas.Links.Proofs.TensorCat.TensorCategories
import Canon.Other.Proofs.Category.Fusion.ModuleCategory
import Canon.TensorCat.ModuleCategory

/-!
# Module categories: two sets of definitions

An action of a linear monoidal category `C` on a linear category `M` is a module category when `M`
is locally finite abelian and the action is bilinear on morphisms and exact in the object of `C`.
The classes `Canon.IsModuleCategory` and `Canon.IsExactModuleCategory` are stated for abelian
categories `C` and `M`, and `TensorCat.IsModuleCategory` and `TensorCat.IsExactModuleCategory` for
preadditive ones, where being abelian is a condition on `M` and nothing is asked of `C`.

## Main results

* `Published.Links.ModuleCategory.isModuleCategory`: for abelian categories the two notions of a
  module category agree.
* `Published.Links.ModuleCategory.isExactModuleCategory`: so do the two notions of an exact module
  category.
* `Published.Links.ModuleCategory.isModuleCategory_iff_exists_abelian`,
  `Published.Links.ModuleCategory.isExactModuleCategory_iff_exists_abelian`: the comparison for a
  linear category `M` that is not known to be abelian.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace Published.Links.ModuleCategory

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C]

section Abelian

variable [Abelian C] [Linear k C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Abelian M]
  [Linear k M] [MonoidalLeftAction C M]

/-- The conditions `Canon.IsBilinearAction` and `TensorCat.ActionLinear` on an action are the
same: acting on morphisms is additive and linear in each of the two morphisms. -/
theorem isBilinearAction : Canon.IsBilinearAction k C M ↔ TensorCat.ActionLinear k C M :=
  ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₃, h₂, h₄⟩, fun ⟨h₁, h₃, h₂, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩⟩

/-- **The two notions of a module category agree**: for abelian categories `C` and `M`, the action
of `C` on `M` satisfies `Canon.IsModuleCategory` exactly when it satisfies
`TensorCat.IsModuleCategory`. -/
theorem isModuleCategory : Canon.IsModuleCategory k C M ↔ TensorCat.IsModuleCategory k C M where
  mp h :=
    { TensorCategories.isLocallyFinite.1 h.toIsLocallyFinite,
      isBilinearAction.1 h.toIsBilinearAction with
      preservesFiniteLimits_actionRight := h.preservesFiniteLimits
      preservesFiniteColimits_actionRight := h.preservesFiniteColimits }
  mpr h :=
    { TensorCategories.isLocallyFinite.2 h.toIsLocallyFinite,
      isBilinearAction.2 h.toActionLinear with
      preservesFiniteLimits := h.preservesFiniteLimits_actionRight
      preservesFiniteColimits := h.preservesFiniteColimits_actionRight }

/-- **The two notions of an exact module category agree**: for abelian categories `C` and `M`, the
action of `C` on `M` satisfies `Canon.IsExactModuleCategory` exactly when it satisfies
`TensorCat.IsExactModuleCategory`. -/
theorem isExactModuleCategory :
    Canon.IsExactModuleCategory k C M ↔ TensorCat.IsExactModuleCategory k C M where
  mp h :=
    { isModuleCategory.1 h.toIsModuleCategory with
      projective_actionObj := fun P m _ => h.projective_actionObj P m }
  mpr h :=
    { isModuleCategory.2 h.toIsModuleCategory with
      projective_actionObj := fun P hP m => h.projective_actionObj P m hP }

end Abelian

section Preadditive

variable [Abelian C] [Linear k C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [P : Preadditive M] [L : Linear k M] [MonoidalLeftAction C M]

/-- `TensorCat.IsModuleCategory` is defined for every linear category `M`. Over an abelian category
`C` it holds exactly when `M` is abelian, with the given addition of morphisms, and
`Canon.IsModuleCategory` holds. -/
theorem isModuleCategory_iff_exists_abelian :
    TensorCat.IsModuleCategory k C M ↔ ∃ (A : Abelian M) (h : P = A.toPreadditive),
      letI : @Linear k _ M _ A.toPreadditive := h ▸ L
      Canon.IsModuleCategory k C M := by
  constructor
  · intro h
    obtain ⟨A, rfl⟩ := h.abelian
    exact ⟨A, rfl, isModuleCategory.2 h⟩
  · rintro ⟨A, rfl, h⟩
    exact isModuleCategory.1 h

/-- `TensorCat.IsExactModuleCategory` is defined for every linear category `M`. Over an abelian
category `C` it holds exactly when `M` is abelian, with the given addition of morphisms, and
`Canon.IsExactModuleCategory` holds. -/
theorem isExactModuleCategory_iff_exists_abelian :
    TensorCat.IsExactModuleCategory k C M ↔ ∃ (A : Abelian M) (h : P = A.toPreadditive),
      letI : @Linear k _ M _ A.toPreadditive := h ▸ L
      Canon.IsExactModuleCategory k C M := by
  constructor
  · intro h
    obtain ⟨A, rfl⟩ := h.abelian
    exact ⟨A, rfl, isExactModuleCategory.2 h⟩
  · rintro ⟨A, rfl, h⟩
    exact isExactModuleCategory.1 h

end Preadditive

end Published.Links.ModuleCategory
