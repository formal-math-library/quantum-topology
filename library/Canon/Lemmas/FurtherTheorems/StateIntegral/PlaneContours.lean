/-
The contours of the state integral of the figure-eight knot.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.ContourIntegrand
import Canon.Lemmas.FurtherTheorems.StateIntegral.PlaneIntegral

/-!
# The contours of the state integral of the figure-eight knot

The state integral of the figure-eight knot converges absolutely only over products of horizontal
lines.

## Main results

* `Supplements.StateIntegral.contours_square_eq`: the contours.
* `Supplements.StateIntegral.integral_contourIntegrand_square`: the integral over one of them.
-/

noncomputable section

open Complex MeasureTheory
open FurtherTheorems.StateIntegral.FigureEight

open scoped Matrix Real

namespace Supplements.StateIntegral

variable {b : ℂ} {l m : Bool → ℤ} {ε : Bool → ℝ}

/-- The integrand over a product of horizontal lines. -/
theorem contourIntegrand_square (hb : 0 < b.re) (l m : Bool → ℤ) (ε : Bool → ℝ) :
    contourIntegrand (Matrix.of fun _ _ => 1) 1 (fun j => l j - 1 / 2) (fun j => m j + 1 / 2) b ε
      0 = fun t => planeKernel b (frequency b (l false) (m false)) (frequency b (l true) (m true))
        (t false + ε false * I) (t true + ε true * I) := by
  funext t
  rw [← integrand_eq_planeKernel (ne_zero_of_re_pos hb) (x := fun j => t j + ε j * I)]
  simp [contourIntegrand]

/-- **The state integral of the figure-eight knot converges absolutely** only over products of
horizontal lines. -/
theorem contours_square_eq (hb : 0 < b.re) (l m : Bool → ℤ) :
    contours (Matrix.of fun _ _ => 1) 1 (fun j => l j - 1 / 2) (fun j => m j + 1 / 2) b =
      (fun ε => (ε, 0)) '' planeHeights b l m := by
  have h0 (ε : Bool → ℝ) : (ε, 0) ∈ contours (Matrix.of fun _ _ => 1) 1 (fun j => l j - 1 / 2)
      (fun j => m j + 1 / 2) b ↔ ε ∈ planeHeights b l m := by
    rw [mem_contours_iff, ← (integral_plane_parameters hb ε).1, ← contourIntegrand_square hb]
    simp [hb]
  have hA : (Matrix.of fun _ _ => (1 : ℝ)).map ofReal = (Matrix.of fun _ _ => 1 :
      Matrix Bool Bool ℂ) := by
    ext
    simp
  refine Set.ext fun ⟨ε, δ⟩ => ⟨fun h => ?_, ?_⟩
  · rw [← hA] at h
    have hδ : δ = 0 := eq_zero_of_integrable_square hb (mem_contours_iff.1 h).1
      (integrable_of_mem_contours hb h)
    rw [hA, hδ] at h
    rw [hδ]
    exact Set.mem_image_of_mem _ ((h0 ε).1 h)
  · rintro ⟨ε, h, e⟩
    exact e ▸ (h0 ε).2 h

/-- The integral over a product of horizontal lines is one over a line. -/
theorem integral_contourIntegrand_square (hb : 0 < b.re) (hε : ε ∈ planeHeights b l m) :
    ∫ t, contourIntegrand (Matrix.of fun _ _ => 1) 1 (fun j => l j - 1 / 2) (fun j => m j + 1 / 2) b
      ε 0 t = exp (-(π * I * (((b + b⁻¹) / 2 - frequency b (l true) (m true)) ^ 2 + 1 / 4))) *
        ∫ t : ℝ, lineIntegrand b l m (t + ε false * I) := by
  rw [contourIntegrand_square hb]
  exact (integral_plane_parameters hb ε).2 hε

end Supplements.StateIntegral

end
