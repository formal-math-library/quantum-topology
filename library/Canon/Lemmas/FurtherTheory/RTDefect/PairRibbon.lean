/-
The ribbon structure on the pairs of objects of two ribbon categories.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.PairProduct

/-!
# The pairs of two ribbon categories form a ribbon category

For ribbon categories `(C, θ)` and `(D, θ')` the pairs of an object of `C` and one of `D`, with the
reversed braiding on the second factor, have the ribbon structure `θ ⊗ θ'⁻¹`.
-/

open CategoryTheory MonoidalCategory
open TensorCat (LinearProduct RevBraided IsRibbon)
open DefectTQFT.RTDefect

noncomputable section

universe v u

namespace FurtherTheory.RTDefect

/-- A ribbon structure slides over the evaluation of a dual. -/
theorem whiskerRight_evaluation_of_isRibbon {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (X : C) :
    θ.hom.app (Xᘁ : C) ▷ X ≫ ε_ X (Xᘁ : C) = (Xᘁ : C) ◁ θ.hom.app X ≫ ε_ X (Xᘁ : C) := by
  have h₁ := rightAdjointMate_comp_evaluation (θ.hom.app X)
  have h₂ := h.2 X
  simp only at h₂
  rw [h₂] at h₁
  exact h₁

variable {k : Type v} [Field k]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C]
  {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D] [RightRigidCategory D]

attribute [local instance] pairRightRigid

/-- On the pairs `θ ⊗ θ'⁻¹` is a ribbon structure when `θ` and `θ'` are. -/
theorem isRibbon_pairTwist {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} (h : IsRibbon θ)
    (h' : IsRibbon θ') : IsRibbon (pairTwist (k := k) θ θ') := by
  refine ⟨fun p q => congrArg₂ (LinearProduct.homMk (p := p ⊗ q) (q := p ⊗ q)) (h.1 p.1 q.1)
      (h'.1.symm_reverseBraiding (C := D) p.2 q.2), fun p => ?_⟩
  refine (eq_rightAdjointMate_of_whiskerRight_comp_evaluation _ _ ?_).symm
  have e₁ := whiskerRight_evaluation_of_isRibbon h p.1
  have e₂ := whiskerRight_evaluation_of_isRibbon (RevBraided.isRibbon_twist_iff.2 h')
    (p.2 : RevBraided D)
  rw [← tensorHom_id, ← id_tensorHom] at e₁ e₂
  exact congrArg₂ (LinearProduct.homMk
    (p := ((p.1ᘁ, p.2ᘁ) : LinearProduct k C (RevBraided D)) ⊗ p)
    (q := 𝟙_ (LinearProduct k C (RevBraided D)))) e₁ e₂

end FurtherTheory.RTDefect

end
