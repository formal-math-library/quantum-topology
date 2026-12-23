import Canon.Lemmas.TensorCat.SelfConjugate
import Canon.Published2.ModuleCategory.Regular
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Generators of regular module categories

A module category is regular exactly when it has a generator: an object `m` such that the functor
`c ↦ c ⊙ₗ m` is an equivalence of categories.
-/

namespace Published2.ModuleCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ u₁ v₂ u₂

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M]

/-- A module category `M` over `C` is regular exactly when `c ↦ c ⊙ₗ m` is an equivalence for some
object `m`. -/
theorem isRegular_iff [MonoidalLeftAction C M] :
    IsRegular C M ↔ ∃ m : M, (actionRight C m).IsEquivalence := by
  constructor
  · rintro ⟨e, ⟨h⟩⟩
    let α (c : C) : e.functor.obj c ≅ c ⊙ₗ e.functor.obj (𝟙_ C) :=
      e.functor.mapIso (ρ_ c).symm ≪≫ (Functor.LeftLinear.μₗIso e.functor c (𝟙_ C)).symm
    have hα {c c' : C} (f : c ⟶ c') :
        e.functor.map f ≫ (α c').hom = (α c).hom ≫ f ⊵ₗ e.functor.obj (𝟙_ C) := by
      have h := Functor.OplaxLeftLinear.δₗ_naturality_left e.functor f (𝟙_ C)
      have h' := congrArg e.functor.map (rightUnitor_inv_naturality f)
      rw [Functor.map_comp, Functor.map_comp] at h'
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h').trans
        ((Category.assoc _ _ _).trans ((congrArg (e.functor.map (ρ_ c).inv ≫ ·) h).trans
          (Category.assoc _ _ _).symm)))
    exact ⟨e.functor.obj (𝟙_ C),
      Functor.isEquivalence_of_iso (F := e.functor) (NatIso.ofComponents α hα)⟩
  · rintro ⟨m, h⟩
    exact ⟨(actionRight C m).asEquivalence, ⟨TensorCat.actionRightLinear C m⟩⟩

attribute [local instance] monoidalOppositeLeftAction in
/-- A right module category `M` over `C`, as a module category over `C` with the reversed tensor
product, is regular exactly when `c ↦ m ⊙ᵣ c` is an equivalence for some object `m`. -/
theorem isRegular_mop_iff [MonoidalRightAction C M] :
    IsRegular Cᴹᵒᵖ M ↔ ∃ m : M, (MonoidalRightAction.actionLeft C m).IsEquivalence :=
  (isRegular_iff _ _).trans (exists_congr fun m ↦
    ⟨fun _ ↦ Functor.isEquivalence_trans (MonoidalOpposite.mopEquiv C).functor
      (actionRight Cᴹᵒᵖ m), fun _ ↦ Functor.isEquivalence_trans
      (MonoidalOpposite.mopEquiv C).inverse (MonoidalRightAction.actionLeft C m)⟩)

end Published2.ModuleCategory
