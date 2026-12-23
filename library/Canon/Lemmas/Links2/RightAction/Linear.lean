/-
Functors with invertible lineators between categories with a right action.
-/
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Right-linear functors from invertible lineators

A functor with an oplax right-linear structure whose lineators are invertible is right-linear.
-/

namespace CategoryTheory.Functor.RightLinear

open MonoidalCategory OplaxRightLinear

universe v₁ u₁ v₂ u₂ v₃ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalRightAction C D] {D' : Type u₃} [Category.{v₃} D'] [MonoidalRightAction C D']

/-- An oplax right-linear functor whose lineators `F (d ⊙ᵣ c) ⟶ F d ⊙ᵣ c` are invertible is
right-linear, with the inverse morphisms as lax lineators. -/
@[instance_reducible]
noncomputable def ofIsIso (F : D ⥤ D') [F.OplaxRightLinear C] [∀ d (c : C), IsIso (δᵣ F d c)] :
    F.RightLinear C where
  μᵣ d c := CategoryTheory.inv (δᵣ F d c)
  μᵣ_naturality_right d c c' f := by simp [← δᵣ_naturality_right_assoc]
  μᵣ_naturality_left f c := by simp [← δᵣ_naturality_left_assoc]
  μᵣ_associativity d c c' := by simp [← cancel_epi (δᵣ F d (c ⊗ c'))]
  μᵣ_unitality d := by simp
  μᵣ_comp_δᵣ _ _ := IsIso.inv_hom_id _
  δᵣ_comp_μᵣ _ _ := IsIso.hom_inv_id _

end CategoryTheory.Functor.RightLinear
