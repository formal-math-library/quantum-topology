/-
The contours over which a state integral converges absolutely.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FlatContour
import Canon.Lemmas.FurtherTheorems.StateIntegral.LineConvergence
import Canon.Lemmas.FurtherTheorems.StateIntegral.TurnedConvergence

/-!
# The contours of a state integral

## Main definitions

* `Supplements.StateIntegral.contourIntegrand`: the integrand along a product of lines with turned
  up ends.
* `Supplements.StateIntegral.contours`: the products of lines over which the state integral
  converges absolutely.

## Main results

* `Supplements.StateIntegral.integral_contourIntegrand_eq`: for a real quadratic form the
  integrals over all of them agree.
* `Supplements.StateIntegral.mem_contours_unit_iff`: the contours in one variable.
-/

noncomputable section

open Complex Finset MeasureTheory

open scoped Matrix Real

namespace Supplements.StateIntegral

variable {ι : Type*} [Fintype ι]

/-- The integrand over the contour given by `ε` and `δ`. -/
def contourIntegrand (A : Matrix ι ι ℂ) (B : ι → ℕ) (l m : ι → ℂ) (b : ℂ) (ε δ t : ι → ℝ) : ℂ :=
  let x : ι → ℂ := fun j => t j + (ε j + δ j * |t j|) * I
  (∏ j, faddeevPhiC b (x j) ^ B j * (1 + δ j * (t j).sign * I)) *
    exp (-(π * I * (x ⬝ᵥ A *ᵥ x)) + 2 * π * ∑ j, (l j * b - m j / b) * x j)

/-- The contours below the poles over which the state integral converges absolutely. -/
def contours (A : Matrix ι ι ℂ) (B : ι → ℕ) (l m : ι → ℂ) (b : ℂ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {(ε, δ) | (∀ j, 0 < ε j ∧ 0 ≤ δ j ∧ δ j * |b.im| < b.re ∧
    ε j + δ j * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) ∧
      Integrable (contourIntegrand A B l m b ε δ)}

theorem mem_contours_iff {A : Matrix ι ι ℂ} {B : ι → ℕ} {l m : ι → ℂ} {b : ℂ} {ε δ : ι → ℝ} :
    (ε, δ) ∈ contours A B l m b ↔ (∀ j, 0 < ε j ∧ 0 ≤ δ j ∧ δ j * |b.im| < b.re ∧
      ε j + δ j * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) ∧
        Integrable (contourIntegrand A B l m b ε δ) :=
  Iff.rfl

variable {A : Matrix ι ι ℝ} {B : ι → ℕ} {l m : ι → ℂ} {b : ℂ}

theorem contourIntegrand_eq (ε δ t : ι → ℝ) : contourIntegrand (A.map ofReal) B l m b ε δ t =
    dilogIntegrand (faddeevPhiC b) A B (fun j => l j * b - m j / b) (contourPoint ε δ t) *
      ∏ j, (1 + δ j * ((t j).sign : ℝ) * I) := by
  rw [contourIntegrand, prod_mul_distrib, dilogIntegrand, mul_right_comm]
  rfl

/-- The factors of the measure do not matter for the absolute convergence. -/
theorem integrable_of_mem_contours (hb : 0 < b.re) {ε δ : ι → ℝ}
    (h : (ε, δ) ∈ contours (A.map ofReal) B l m b) : Integrable fun t =>
      dilogIntegrand (faddeevPhiC b) A B (fun j => l j * b - m j / b) (contourPoint ε δ t) :=
  (integrable_dilogIntegrand_mul_iff hb fun j => (h.1 j).2).1
    (h.2.congr (.of_forall (contourIntegrand_eq _ _)))

/-- **The integrals over two contours agree**, if the quadratic form is real. -/
theorem integral_contourIntegrand_eq (hb : 0 < b.re) {p q : (ι → ℝ) × (ι → ℝ)}
    (hp : p ∈ contours (A.map ofReal) B l m b) (hq : q ∈ contours (A.map ofReal) B l m b) :
    ∫ t, contourIntegrand (A.map ofReal) B l m b p.1 p.2 t =
      ∫ t, contourIntegrand (A.map ofReal) B l m b q.1 q.2 t := by
  simp only [contourIntegrand_eq]
  exact integral_stateIntegral_eq hb hp.1 hq.1 (integrable_of_mem_contours hb hp)
    (integrable_of_mem_contours hb hq)

/-- The integrand in one variable. -/
theorem contourIntegrand_unit {A : ℝ} {B : ℕ} {l m ω : ℂ} (hω : l * b - m / b = ω)
    (ε δ : Unit → ℝ) :
    contourIntegrand (fun _ _ : Unit => (A : ℂ)) (fun _ => B) (fun _ => l) (fun _ => m) b ε δ =
      fun t => turnedIntegrand A B b ω (ε ()) (δ ()) (t ()) := by
  funext t
  simp only [contourIntegrand, turnedIntegrand, hω, Finset.univ_unique, Finset.prod_singleton,
    Finset.sum_singleton, PUnit.default_eq_unit, Matrix.mulVec, dotProduct]
  congr 2
  ring

/-- **The contours in one variable** over which the state integral converges absolutely. -/
theorem mem_contours_unit_iff (hb : 0 < b.re) {A : ℝ} {B : ℕ} {l m ω : ℂ}
    (hω : l * b - m / b = ω) {ε δ : Unit → ℝ} :
    (ε, δ) ∈ contours (fun _ _ : Unit => (A : ℂ)) (fun _ => B) (fun _ => l) (fun _ => m) b ↔
      (0 < ε () ∧ 0 ≤ δ () ∧ δ () * |b.im| < b.re ∧
        ε () + δ () * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) ∧
      ((A - B) * δ () < 0 ∨ (A - B) * δ () = 0 ∧ (A - B) * ε () + ω.re - δ () * ω.im < 0) ∧
      (0 < A * δ () ∨ A * δ () = 0 ∧ 0 < A * ε () + ω.re + δ () * ω.im) := by
  refine (and_congr (Unique.forall_iff (α := Unit)) Iff.rfl).trans (and_congr_right fun h => ?_)
  rw [contourIntegrand_unit hω, FurtherTheorems.StateIntegral.integrable_unit_iff]
  exact integrable_turnedIntegrand_iff hb h.1.le h.2.1 h.2.2.1 h.2.2.2

end Supplements.StateIntegral

end
