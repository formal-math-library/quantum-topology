/-
Coordinates with respect to the periods of a Riemann matrix.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Coordinates with respect to the periods

If the imaginary part of `τ` is invertible, every complex vector is `r - τ s` for unique real
vectors `r` and `s`.

## Main results

* `FurtherNotions.ThetaCell.exists_eq_cell`, `FurtherNotions.ThetaCell.cell_injective`: these coordinates.
-/

noncomputable section

namespace FurtherNotions.ThetaCell

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

variable (τ) in
/-- The vector with the coordinates `r` and `s`. -/
def cell (r s : Fin g → ℝ) : Fin g → ℂ :=
  (fun i => (r i : ℂ)) - τ.mulVec fun i => (s i : ℂ)

/-- The coordinates of a sum. -/
theorem cell_add (r r' s s' : Fin g → ℝ) :
    cell τ r s + cell τ r' s' = cell τ (r + r') (s + s') := by
  have h : (fun i => ((s + s') i : ℂ)) = (fun i => (s i : ℂ)) + fun i => (s' i : ℂ) := by
    funext i
    simp
  rw [cell, cell, cell, h, Matrix.mulVec_add]
  funext i
  simp
  ring

/-- The imaginary part of the image of a real vector. -/
theorem im_mulVec (s : Fin g → ℝ) :
    (fun i => (τ.mulVec (fun j => (s j : ℂ)) i).im) = (τ.map Complex.im).mulVec s := by
  funext i
  simp [Matrix.mulVec, dotProduct]

/-- The coordinates of a vector of the form `r - τ s`. -/
theorem coordinates_cell (hτ : IsUnit (τ.map Complex.im).det) (r s : Fin g → ℝ) :
    -(τ.map Complex.im)⁻¹.mulVec (fun i => (cell τ r s i).im) = s ∧
      (fun i => (cell τ r s i + τ.mulVec (fun j => (s j : ℂ)) i).re) = r := by
  refine ⟨?_, ?_⟩
  · have e : (fun i => (cell τ r s i).im) = -(τ.map Complex.im).mulVec s := by
      rw [← im_mulVec]
      funext i
      simp [cell]
    rw [e, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hτ,
      Matrix.one_mulVec]
  · funext i
    simp [cell]

/-- The coordinates are unique. -/
theorem cell_injective (hτ : IsUnit (τ.map Complex.im).det) {r r' s s' : Fin g → ℝ}
    (h : cell τ r s = cell τ r' s') : r = r' ∧ s = s' := by
  obtain ⟨h1, h2⟩ := coordinates_cell hτ r s
  obtain ⟨h3, h4⟩ := coordinates_cell hτ r' s'
  rw [h, h3] at h1
  subst h1
  exact ⟨by rw [← h2, h, h4], rfl⟩

/-- Every vector has coordinates. -/
theorem exists_eq_cell (hτ : IsUnit (τ.map Complex.im).det) (w : Fin g → ℂ) :
    ∃ r s, w = cell τ r s := by
  set s : Fin g → ℝ := -(τ.map Complex.im)⁻¹.mulVec fun i => (w i).im with hs
  refine ⟨fun i => (w i + τ.mulVec (fun j => (s j : ℂ)) i).re, s, ?_⟩
  have h : (fun i => (w i).im) + (τ.map Complex.im).mulVec s = 0 := by
    rw [hs, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hτ, Matrix.one_mulVec,
      add_neg_cancel]
  rw [← im_mulVec] at h
  funext i
  have h1 : (w i + τ.mulVec (fun j => (s j : ℂ)) i).im = 0 := congrFun h i
  rw [cell, Pi.sub_apply, eq_sub_iff_add_eq]
  exact Complex.ext rfl h1

end FurtherNotions.ThetaCell

end
