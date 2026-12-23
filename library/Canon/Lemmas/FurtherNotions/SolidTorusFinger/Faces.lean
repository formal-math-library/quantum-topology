/-
The regions of the torus with a finger as discs.
-/
import Canon.Lemmas.FurtherNotions.SolidTorusFinger.Charts

/-!
# The regions as discs

Each of the two triangles and the lens is the image of a map of the closed disc that is holomorphic
inside and runs from one crossing along the coordinate circles to another and back along the graph.

## Main definitions

* `BorderedFloer.FingerTorus.bottom`, `BorderedFloer.FingerTorus.top`: the two crossings.

## Main results

* `BorderedFloer.FingerTorus.exists_face`: the maps in the plane.
-/

noncomputable section

open Set Metric Complex HeegaardFloer HeegaardFloer.AngleTorus BorderedFloer.AnalyticDiagramTest
open scoped Real

namespace BorderedFloer.FingerTorus

/-- The crossing from which the boundary of a region leaves on the coordinate circles. -/
def bottom : Fin 3 → Fin 3 := ![0, 1, 0]

/-- The crossing at which it arrives there. -/
def top : Fin 3 → Fin 3 := ![1, 2, 2]

/-- The regions are discs. -/
theorem exists_face (n : Fin 3) : ∃ Φ : ℂ → ℂ, ContinuousOn Φ (closedBall 0 1) ∧
    InjOn (proj ∘ Φ) (closedBall 0 1) ∧ DifferentiableOn ℂ Φ (ball 0 1) ∧
    Φ '' ball 0 1 = piece (some n) ∧
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im → proj (Φ z) ∈ fingerTorus.alphaSet) ∧
    (∀ z : ℂ, ‖z‖ = 1 → z.im ≤ 0 → proj (Φ z) ∈ fingerTorus.betaSet) ∧
    proj (Φ 1) = crossingPoint (bottom n) ∧ proj (Φ (-1)) = crossingPoint (top n) ∧
    (n ≠ 2 → proj (Φ I) = fingerTorus.puncture) ∧
    (n = 2 → ∀ z ∈ closedBall (0 : ℂ) 1, (Φ z).re ∈ Icc (π / 2) (3 * π / 2)) := by
  have hπ := Real.pi_gt_three
  have inj : ∀ {Φ : ℂ → ℂ} {l r b t : ℝ}, InjOn Φ (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, (Φ z).re ∈ Icc l r ∧ (Φ z).im ∈ Icc b t) → r - l < 2 * π →
      t - b < 2 * π → InjOn (proj ∘ Φ) (closedBall 0 1) := fun hi hb h h' z hz w hw e => by
    obtain ⟨⟨z1, z2⟩, z3, z4⟩ := hb z hz
    obtain ⟨⟨w1, w2⟩, w3, w4⟩ := hb w hw
    exact hi hz hw (Complex.ext
      (eq_of_exp_eq (congrArg Prod.fst e) (abs_lt.2 ⟨by linarith, by linarith⟩))
      (eq_of_exp_eq (congrArg Prod.snd e) (abs_lt.2 ⟨by linarith, by linarith⟩)))
  have hα : ∀ {z : ℂ}, Circle.exp z.re = 1 ∨ z.im = 0 → proj z ∈ fingerTorus.alphaSet :=
    fun h => (mem_curves _).1.2 (h.imp_right fun h => by
      show Circle.exp _ = 1
      rw [h, Circle.exp_zero])
  have hβ : ∀ {z : ℂ}, z.im = -Real.cos z.re → proj z ∈ fingerTorus.betaSet := fun {z} h =>
    (mem_curves _).2.2 (by
      show Circle.exp _ = Circle.exp (-((Circle.exp z.re : Circle) : ℂ).re)
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, h])
  have hreal : ∀ x : ℝ, proj (x : ℂ) = AngleTorus.mk (Circle.exp x) 1 := fun x =>
    Prod.ext (by simp [proj]) (by simp [proj])
  fin_cases n
  · obtain ⟨Φ, hc, hi, hd, hb, hcl, hup, hlow, e1, e2, e3⟩ := exists_conformal_quarter
    refine ⟨Φ, hc, inj hi hcl (by linarith) (by linarith), hd, hb,
      fun z hz hy => hα ((hup z hz hy).imp_left fun h => by rw [h, Circle.exp_zero]),
      fun z hz hy => hβ (hlow z hz hy), ?_, ?_, fun _ => ?_, fun h => absurd h (by decide)⟩
    · rw [e1]; exact hreal _
    · rw [e3]
      exact Prod.ext (by simp [proj, crossingPoint, top]) (by simp [proj, crossingPoint, top])
    · rw [e2]
      exact Prod.ext Circle.exp_zero Circle.exp_zero
  · obtain ⟨Φ, hc, hi, hd, hb, hcl, hup, hlow, e1, e2, e3⟩ := exists_conformal_last_quarter
    refine ⟨Φ, hc, inj hi hcl (by linarith) (by linarith), hd, hb,
      fun z hz hy => hα ((hup z hz hy).imp_left fun h => by rw [h, Circle.exp_two_pi]),
      fun z hz hy => hβ (hlow z hz hy), ?_, ?_, fun _ => ?_, fun h => absurd h (by decide)⟩
    · rw [e1]
      exact Prod.ext (by simp [proj, crossingPoint, bottom]) (by simp [proj, crossingPoint, bottom])
    · rw [e3]; exact hreal _
    · rw [e2]
      exact Prod.ext Circle.exp_two_pi Circle.exp_zero
  · obtain ⟨Φ, hc, hi, hd, hb, hcl, hup, hlow, e1, e3⟩ := exists_conformal_half
    refine ⟨Φ, hc, inj hi hcl (by linarith) (by linarith), hd, hb,
      fun z hz hy => hα (Or.inr (hup z hz hy)),
      fun z hz hy => hβ (hlow z hz hy), ?_, ?_, fun h => absurd rfl h, fun _ z hz => (hcl z hz).1⟩
    · rw [e1]; exact hreal _
    · rw [e3]; exact hreal _

end BorderedFloer.FingerTorus
