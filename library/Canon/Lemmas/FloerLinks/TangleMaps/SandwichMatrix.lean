/-
The colour matrix of a realisation between two product foams.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Sandwich
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackMatrix

/-!
# The colour matrix of a sandwich

The colour matrix of a product foam is the identity on fillable colourings.  So between two product
foams a foam keeps its colour matrix.

* `FloerLinks.TangleMaps.colourMatrix_productFoam`: the matrix of a product foam.
* `FloerLinks.TangleMaps.colourMatrix_sandwich`: the matrix is kept.
-/

open GlFoam GlFoam.FoamBetween

noncomputable section

namespace FloerLinks.TangleMaps

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' : PlaneWeb}

open Classical in
/-- The colour matrix of a product foam. -/
theorem colourMatrix_productFoam (Γ : PlaneWeb) :
    colourMatrix N (productFoam Γ) = Matrix.diagonal fun γ => if IsFillable γ then 1 else 0 := by
  have hW : CarriesColourings (N := N) (IsSubdivision.refl Γ).downFoam fun γ => γ :=
    (IsSubdivision.refl Γ).carriesColourings_down
  ext γ γ'
  rw [productFoam, colourMatrix_stack, Matrix.mul_apply, Finset.sum_eq_single γ
    (fun m _ hm => by rw [hW.colourMatrix_eq_zero hm, zero_mul]) (by simp)]
  by_cases he : γ = γ'
  · subst he
    rw [Matrix.diagonal_apply_eq]
    split_ifs with hγ
    · obtain ⟨c, rfl⟩ := hW.exists_bottom γ hγ.isColouring
      have h := transferWeight_sq _ c hγ
      rw [hW.squareWeight_eq_one, one_mul, hW.top_eq] at h
      rw [hW.colourMatrix_bottom c, ← sq]
      exact mul_right_cancel₀ ((webSquare_ne_zero_iff _).2 hγ) (h.trans (one_mul _).symm)
    · rw [colourMatrix_eq_zero _ fun h => hγ h.1, zero_mul]
  · rw [hW.colourMatrix_eq_zero (Ne.symm he), mul_zero, Matrix.diagonal_apply_ne _ he]

/-- **Between two product foams a foam keeps its colour matrix.** -/
theorem colourMatrix_sandwich (W : FoamBetween Γ Γ') :
    colourMatrix N (sandwichFoam W) = colourMatrix N W := by
  rw [sandwichFoam, colourMatrix_stack, colourMatrix_stack, colourMatrix_productFoam,
    colourMatrix_productFoam]
  ext γ γ'
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : IsFillable γ ∧ IsFillable γ'
  · rw [if_pos h.1, if_pos h.2, one_mul, mul_one]
  · rw [colourMatrix_eq_zero W h, zero_mul, mul_zero]

end FloerLinks.TangleMaps
