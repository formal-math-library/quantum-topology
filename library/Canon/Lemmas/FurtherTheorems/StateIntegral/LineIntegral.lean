/-
The state integral of the figure-eight knot with integer parameters as an integral over a line.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.ContourValue
import Canon.Lemmas.FurtherTheorems.StateIntegral.PlaneContours

/-!
# The state integral of the figure-eight knot over a line

## Main results

* `FurtherTheorems.StateIntegral.FigureEight.hasStateIntegral_iff`: the state integral as an integral
  over lines, with the heights at which it converges absolutely.
* `FurtherTheorems.StateIntegral.FigureEight.exists_eq_integral_lineIntegrand`: the state integral as
  an integral over a line, whose height is bounded by the parameters.
-/

noncomputable section

open Complex MeasureTheory AndersenKashaev
open Supplements.StateIntegral

open scoped Matrix Real

namespace FurtherTheorems.StateIntegral.FigureEight

variable {b : ℂ} {D : NeumannZagierDatum Bool} {l m : Bool → ℤ}

/-- The state integral of the figure-eight knot with the integer parameters `l`, `m`. -/
theorem hasStateIntegral_datum_iff (hD : HasMatrices D) {s : ℂ} :
    let w : Bool → ℂ := (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun i => D.ν i - ∑ j, D.A i j
    HasStateIntegral D.quadraticMatrix 1 (fun j => l j + w j / 2) (fun j => m j - w j / 2) b s ↔
      HasStateIntegral (Matrix.of fun _ _ => 1) 1 (fun j => l j - 1 / 2) (fun j => m j + 1 / 2) b
        s := by
  rw [inv_B_mulVec_sub hD, quadraticMatrix_eq hD]
  simp only [neg_div, sub_neg_eq_add, ← sub_eq_add_neg]

/-- **The state integral of the figure-eight knot** with the parameters `l`, `m` as an integral over
lines.  It converges absolutely only over planes that are not turned up. -/
theorem hasStateIntegral_iff {s : ℂ} :
    HasStateIntegral (Matrix.of fun _ _ => 1) 1 (fun j => l j - 1 / 2) (fun j => m j + 1 / 2) b s ↔
      0 < b.re ∧ (planeHeights b l m).Nonempty ∧ ∀ ε ∈ planeHeights b l m,
        exp (-(π * I * (((b + b⁻¹) / 2 - frequency b (l true) (m true)) ^ 2 + 1 / 4))) *
          ∫ t : ℝ, lineIntegrand b l m (t + ε false * I) = s := by
  refine hasStateIntegral_iff_contours.trans (and_congr_right fun hb => ?_)
  rw [contours_square_eq hb, Set.image_nonempty, Set.forall_mem_image]
  refine and_congr_right fun _ => forall₂_congr fun ε hε => ?_
  rw [integral_contourIntegrand_square hb hε]

/-- **The state integral of the figure-eight knot** with the parameters `l`, `m` is a constant times
the integral of the one-dimensional integrand over a line. -/
theorem exists_eq_integral_lineIntegrand {s : ℂ}
    (h : HasStateIntegral (Matrix.of fun _ _ => 1) 1 (fun j => l j - 1 / 2)
      (fun j => m j + 1 / 2) b s) :
    let ω : Bool → ℂ := fun j => frequency b (l j) (m j)
    ∃ y : ℝ, (ω false - ω true).re < y ∧ -(ω false).re < y ∧ y < ((b + b⁻¹) / 2).re ∧
      y < ((b + b⁻¹) / 2 - ω true).re ∧
      s = exp (-(π * I * (((b + b⁻¹) / 2 - ω true) ^ 2 + 1 / 4))) *
        ∫ t : ℝ, lineIntegrand b l m (t + y * I) := by
  intro ω
  obtain ⟨hb, ⟨ε, hε⟩, hs⟩ := hasStateIntegral_iff.1 h
  refine ⟨ε false, ?_, ?_, ?_, ?_, (hs ε hε).symm⟩ <;>
    obtain ⟨h0, h1⟩ := hε <;>
    obtain ⟨⟨h2, h3⟩, h4, h5⟩ := Bool.forall_bool.1 h0 <;>
    obtain ⟨⟨h6, h7⟩, h8, h9⟩ := Bool.forall_bool.1 h1 <;>
    simp only [sub_re, re_half, ω] <;> linarith

end FurtherTheorems.StateIntegral.FigureEight

end
