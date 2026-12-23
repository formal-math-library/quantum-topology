/-
Exact pairings of isomorphic objects.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Exact pairings of isomorphic objects

Exact pairings of isomorphic objects differ by one isomorphism of their duals.

## Main results

* `FusionFieldTheory.Boundary.exists_iso_of_exactPairing`
-/

namespace FusionFieldTheory.Boundary

open CategoryTheory MonoidalCategory

variable {W : Type*} [Category W] [MonoidalCategory W] {X X' Y Y' : W}

/-- Exact pairings of isomorphic objects differ by one isomorphism of their duals. -/
theorem exists_iso_of_exactPairing (p : ExactPairing X Y) (p' : ExactPairing X' Y')
    (e : X ≅ X') :
    ∃ f : Y' ≅ Y, p'.coevaluation' ≫ (e.inv ⊗ₘ f.hom) = p.coevaluation' ∧
      (f.hom ⊗ₘ e.inv) ≫ p.evaluation' = p'.evaluation' := by
  let _ : HasRightDual X := @HasRightDual.mk _ _ _ X Y p
  let _ : HasRightDual X' := @HasRightDual.mk _ _ _ X' Y' p'
  refine ⟨⟨e.homᘁ, e.invᘁ, by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]; rfl,
    by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]; rfl⟩, ?_, ?_⟩
  · change η_ X' X'ᘁ ≫ (e.inv ⊗ₘ e.homᘁ) = η_ X Xᘁ
    rw [tensorHom_def', ← Category.assoc, coevaluation_comp_rightAdjointMate]
    simp
  · change (e.homᘁ ⊗ₘ e.inv) ≫ ε_ X Xᘁ = ε_ X' X'ᘁ
    rw [tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation]
    simp

end FusionFieldTheory.Boundary
