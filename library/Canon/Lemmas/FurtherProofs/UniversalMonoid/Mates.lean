import Canon.Lemmas.FurtherProofs.UniversalMonoid.Cells
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Mates in the universal monoid of a strict bicategory

The mates of squares between adjunctions of a strict bicategory, as products of whiskered
2-morphisms in its universal monoid.

* `Cells.cell_mateEquiv`, `Cells.cell_mateEquiv_symm`: the mates.
* `Cells.right_unit_mul_left_mateEquiv`, `Cells.right_mateEquiv_mul_left_counit`: mates are
  compatible with units and counits.
* `Cells.left_mul_mateEquiv`, `Cells.right_mul_mateEquiv_symm`: squares compose if and only if their
  mates do.
-/

universe w v u

open CategoryTheory Bicategory

namespace FurtherProofs.Cells

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {a b c d : B} {l₁ : a ⟶ b}
  {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) {s : a ⟶ c} {t : b ⟶ d}

/-- The mate of a square, in cells. -/
theorem cell_mateEquiv (σ : s ≫ l₂ ⟶ l₁ ≫ t) : cell (mateEquiv adj₁ adj₂ σ) =
    left r₁ (left s (cell adj₂.unit) * right r₂ (cell σ)) *
      right r₂ (right t (cell adj₁.counit)) := by
  simp [mateEquiv_apply, Adjunction.homEquiv₁_apply, Adjunction.homEquiv₂_apply, cell_comp,
    ← left_cell, ← right_cell, cell_associator_inv, cell_associator_hom, cell_leftUnitor_hom,
    cell_rightUnitor_inv, -comp_whiskerLeft, -whiskerRight_comp, right_comp_apply, mul_assoc]

/-- The square with a given mate, in cells. -/
theorem cell_mateEquiv_symm (β : r₁ ≫ s ⟶ t ≫ r₂) : cell ((mateEquiv adj₁ adj₂).symm β) =
    right l₂ (right s (cell adj₁.unit) * left l₁ (cell β)) *
      left l₁ (left t (cell adj₂.counit)) := by
  simp [mateEquiv_symm_apply, Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₂_symm_apply,
    cell_comp, ← left_cell, ← right_cell, cell_associator_inv, cell_associator_hom,
    cell_leftUnitor_inv, cell_rightUnitor_hom, -comp_whiskerLeft, -whiskerRight_comp,
    left_comp_apply, left_right_apply, mul_assoc]

/-- The triangle identity of a left adjoint, in cells. -/
theorem cell_left_triangle : right l₁ (cell adj₁.unit) * left l₁ (cell adj₁.counit) = 1 := by
  simpa [leftZigzag, bicategoricalComp, cell_comp, ← left_cell, ← right_cell,
    cell_associator_hom, cell_leftUnitor_hom, cell_rightUnitor_inv] using
      congrArg cell adj₁.left_triangle

/-- The mate of a square is compatible with the units. -/
theorem right_unit_mul_left_mateEquiv (σ : s ≫ l₂ ⟶ l₁ ≫ t) :
    right s (cell adj₁.unit) * left l₁ (cell (mateEquiv adj₁ adj₂ σ)) =
      left s (cell adj₂.unit) * right r₂ (cell σ) := by
  have h := congrArg cell ((mateEquiv_eq_iff adj₁ adj₂ σ _).1 rfl)
  simpa [Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₂_apply, cell_comp, ← left_cell,
    ← right_cell, cell_associator_inv, cell_associator_hom, cell_leftUnitor_inv,
    cell_rightUnitor_inv, -comp_whiskerLeft, -whiskerRight_comp, left_comp_apply] using h

/-- The mate of a square is compatible with the counits. -/
theorem right_mateEquiv_mul_left_counit (σ : s ≫ l₂ ⟶ l₁ ≫ t) :
    right l₂ (cell (mateEquiv adj₁ adj₂ σ)) * left t (cell adj₂.counit) =
      left r₁ (cell σ) * right t (cell adj₁.counit) := by
  have h₁ := exchange (adj₁.counit ▷ t) adj₂.counit
  have h₂ := exchange σ adj₂.counit
  have h₃ := congrArg (left s) (cell_left_triangle adj₂)
  simp only [right_id_cell, Strict.id_comp, left_comp_apply, right_comp_apply, map_mul,
    map_one] at h₁ h₂ h₃
  simp only [← right_cell] at h₁
  simp only [cell_mateEquiv, map_mul, mul_assoc, ← left_right_apply] at h₁ h₂ h₃ ⊢
  rw [← h₁, ← mul_assoc (left r₁ (right l₂ (right r₂ _))), ← map_mul, ← h₂, ← mul_assoc,
    ← map_mul, ← mul_assoc, h₃, one_mul]

variable {e f : B} {l₃ : e ⟶ f} {r₃ : f ⟶ e} (adj₃ : l₃ ⊣ r₃) {s' : c ⟶ e} {t' : d ⟶ f}

/-- The mate of a composite of squares, in cells. -/
theorem cell_mateEquiv_vcomp (σ : s ≫ l₂ ⟶ l₁ ≫ t) (τ : s' ≫ l₃ ⟶ l₂ ≫ t') :
    right s' (cell (mateEquiv adj₁ adj₂ σ)) * left t (cell (mateEquiv adj₂ adj₃ τ)) =
      left r₁ (left s (left s' (cell adj₃.unit)) *
        right r₃ (left s (cell τ) * right t' (cell σ))) *
          right r₃ (right t' (right t (cell adj₁.counit))) := by
  have h := congrArg cell (mateEquiv_vcomp adj₁ adj₂ adj₃ σ τ)
  rw [cell_mateEquiv] at h
  simpa only [rightAdjointSquare.vcomp, leftAdjointSquare.vcomp, cell_comp, cell_associator_hom,
    cell_associator_inv, one_mul, mul_one, ← left_cell, ← right_cell, left_comp_apply,
    right_comp_apply] using h.symm

/-- The composite of squares with given mates, in cells. -/
theorem cell_mateEquiv_symm_vcomp (σ : r₁ ≫ s ⟶ t ≫ r₂) (τ : r₂ ≫ s' ⟶ t' ≫ r₃) :
    left s (cell ((mateEquiv adj₂ adj₃).symm τ)) * right t' (cell ((mateEquiv adj₁ adj₂).symm σ)) =
      right l₃ (right s' (right s (cell adj₁.unit)) *
        left l₁ (right s' (cell σ) * left t (cell τ))) *
          left l₁ (left t (left t' (cell adj₃.counit))) := by
  have h := mateEquiv_vcomp adj₁ adj₂ adj₃ ((mateEquiv adj₁ adj₂).symm σ)
    ((mateEquiv adj₂ adj₃).symm τ)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Equiv.eq_symm_apply] at h
  replace h := congrArg cell h
  rw [cell_mateEquiv_symm] at h
  simpa only [rightAdjointSquare.vcomp, leftAdjointSquare.vcomp, cell_comp, cell_associator_hom,
    cell_associator_inv, one_mul, mul_one, ← left_cell, ← right_cell, left_comp_apply,
    right_comp_apply] using h

variable {s'' : a ⟶ e} {t'' : b ⟶ f} {X : s ≫ s' ⟶ s''} {Y : t ≫ t' ⟶ t''} {S : Cells B}

/-- Squares that compose have mates that compose. -/
theorem left_mul_mateEquiv {σ : s ≫ l₂ ⟶ l₁ ≫ t} {τ : s' ≫ l₃ ⟶ l₂ ≫ t'}
    (h : right l₃ (cell X) * S = left s (cell τ) * right t' (cell σ) * left l₁ (cell Y)) :
    left r₁ (cell X) * (left r₁ (left s'' (cell adj₃.unit) * right r₃ S) *
        right r₃ (right t'' (cell adj₁.counit))) =
      right s' (cell (mateEquiv adj₁ adj₂ σ)) * left t (cell (mateEquiv adj₂ adj₃ τ)) *
        right r₃ (cell Y) := by
  have h₁ := exchange X adj₃.unit
  have h₂ := exchange adj₁.counit Y
  simp only [right_id_cell, left_id_cell, left_comp_apply, right_comp_apply] at h₁ h₂
  rw [cell_mateEquiv_vcomp, ← mul_assoc, ← map_mul, ← mul_assoc, ← h₁, mul_assoc,
    ← map_mul, h, mul_assoc (left r₁ _), ← map_mul (right r₃), ← h₂]
  simp only [map_mul, mul_assoc, left_right_apply]

/-- Squares whose mates compose are composable. -/
theorem right_mul_mateEquiv_symm {σ : r₁ ≫ s ⟶ t ≫ r₂} {τ : r₂ ≫ s' ⟶ t' ≫ r₃}
    (h : left r₁ (cell X) * S = right s' (cell σ) * left t (cell τ) * right r₃ (cell Y)) :
    right l₃ (cell X) * (right l₃ (right s'' (cell adj₁.unit) * left l₁ S) *
        left l₁ (left t'' (cell adj₃.counit))) =
      left s (cell ((mateEquiv adj₂ adj₃).symm τ)) *
        right t' (cell ((mateEquiv adj₁ adj₂).symm σ)) * left l₁ (cell Y) := by
  have h₁ := exchange adj₁.unit X
  have h₂ := exchange Y adj₃.counit
  simp only [right_id_cell, left_id_cell, left_comp_apply, right_comp_apply] at h₁ h₂
  rw [cell_mateEquiv_symm_vcomp, ← mul_assoc, ← map_mul, ← mul_assoc, h₁, mul_assoc,
    ← map_mul, h, mul_assoc (right l₃ _), ← map_mul (left l₁), h₂]
  simp only [map_mul, mul_assoc, left_right_apply]

end FurtherProofs.Cells
