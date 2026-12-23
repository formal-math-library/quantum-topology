/-
State integrals from one contour.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.ContourIntegrand
import Canon.FurtherTheorems.StateIntegral

/-!
# State integrals from one contour

If the quadratic form of a state integral is real, then its value is the integral over any one
contour over which it converges absolutely.

## Main results

* `Supplements.StateIntegral.hasStateIntegral_of_integrable`
-/

noncomputable section

open Complex MeasureTheory

open scoped Matrix

namespace Supplements.StateIntegral

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {B : ι → ℕ} {l m : ι → ℂ} {b : ℂ} {ε δ : ι → ℝ}

/-- The state integral in terms of its contours. -/
theorem hasStateIntegral_iff_contours {A : Matrix ι ι ℂ} {s : ℂ} :
    FurtherTheorems.StateIntegral.HasStateIntegral A B l m b s ↔
      0 < b.re ∧ (contours A B l m b).Nonempty ∧ ∀ p ∈ contours A B l m b,
        ∫ t, contourIntegrand A B l m b p.1 p.2 t = s :=
  Iff.rfl

/-- The integral over a contour over which it converges absolutely is the value. -/
theorem hasStateIntegral_of_mem_contours (hb : 0 < b.re) {p : (ι → ℝ) × (ι → ℝ)}
    (hp : p ∈ contours (A.map ofReal) B l m b) :
    FurtherTheorems.StateIntegral.HasStateIntegral (A.map ofReal) B l m b
      (∫ t, contourIntegrand (A.map ofReal) B l m b p.1 p.2 t) :=
  ⟨hb, ⟨p, hp⟩, fun _ hq => integral_contourIntegrand_eq hb hq hp⟩

/-- **One contour suffices**: if the quadratic form is real and the integral over a contour
converges absolutely, then it is the value of the state integral. -/
theorem hasStateIntegral_of_integrable (hb : 0 < b.re) (h : ∀ j, 0 < ε j ∧ 0 ≤ δ j ∧
    δ j * |b.im| < b.re ∧ ε j + δ j * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2)
    (hi : Integrable (contourIntegrand (A.map ofReal) B l m b ε δ)) :
    FurtherTheorems.StateIntegral.HasStateIntegral (A.map ofReal) B l m b
      (∫ t, contourIntegrand (A.map ofReal) B l m b ε δ t) :=
  hasStateIntegral_of_mem_contours hb (p := (ε, δ)) ⟨h, hi⟩

end Supplements.StateIntegral

end
