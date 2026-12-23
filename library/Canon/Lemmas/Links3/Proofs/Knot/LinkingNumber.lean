import Canon.Bridge.Proofs.Knot.Link
import Canon.Knot.PairLinkingNumber
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber

/-!
# The linking number of curves of period one and of period `2π`

Both definitions of the linking number of two disjoint closed curves round the integral of Gauss
to the nearest integer. They run the curves with period one and with period `2π`, and they
integrate in the two orders. So the numbers are the same once the parameters are rescaled.

## Main results

* `Published3.Links.linkingNumber_eq_lk`
* `Published3.Links.lk_eq_linkingNumber`
* `Published3.Links.linkingNumber_toPeriodOne`
-/

noncomputable section

open scoped Manifold
open Real

namespace Published3.Links

/-- The Gauss integrand of two curves run `c` times as fast, in the order of the official
definition, is `c ^ 2` times the integrand of the curves themselves with the roles exchanged. -/
theorem gaussIntegrand_comp_mul_left (γ δ : ℝ → EuclideanSpace ℝ (Fin 3)) (c s t : ℝ) :
    Matrix.det (Matrix.of ![⇑(γ (c * s) - δ (c * t)), ⇑(deriv (fun u => γ (c * u)) s),
        ⇑(deriv (fun u => δ (c * u)) t)]) / ‖γ (c * s) - δ (c * t)‖ ^ 3 =
      c ^ 2 * ((Matrix.of ![(deriv δ (c * t)).ofLp, (deriv γ (c * s)).ofLp,
        (δ (c * t) - γ (c * s)).ofLp]).det / ‖δ (c * t) - γ (c * s)‖ ^ 3) := by
  rw [deriv_comp_mul_left, deriv_comp_mul_left, norm_sub_rev, ← mul_div_assoc]
  congr 1
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The linking number of two disjoint closed curves of period one is the linking number `Knot.lk`
of the same curves run with period `2π`. -/
theorem linkingNumber_eq_lk {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : Canon.AreDisjointLoops γ δ) :
    Canon.linkingNumber h =
      Knot.lk (fun s => γ ((2 * π)⁻¹ * s)) (fun t => δ ((2 * π)⁻¹ * t)) := by
  have hp : (2 * π) ≠ 0 := by positivity
  have hc : (2 * π)⁻¹ ≠ 0 := inv_ne_zero hp
  rw [Canon.linkingNumber, ← Canon.gaussLinkingIntegral_comm h, Knot.lk]
  congr 1
  simp only [gaussIntegrand_comp_mul_left]
  rw [Canon.gaussLinkingIntegral, div_eq_inv_mul]
  congr 1
  simp only [intervalIntegral.integral_const_mul]
  have h₁ : ∀ f : ℝ → ℝ, ∫ t in (0 : ℝ)..2 * π, f ((2 * π)⁻¹ * t) =
      (2 * π) * ∫ t in (0 : ℝ)..1, f t := fun f => by
    rw [intervalIntegral.integral_comp_mul_left f hc, mul_zero, inv_mul_cancel₀ hp, inv_inv,
      smul_eq_mul]
  simp only [fun s : ℝ => h₁ fun t => (Matrix.of ![(deriv δ t).ofLp,
    (deriv γ ((2 * π)⁻¹ * s)).ofLp, (δ t - γ ((2 * π)⁻¹ * s)).ofLp]).det /
      ‖δ t - γ ((2 * π)⁻¹ * s)‖ ^ 3]
  rw [intervalIntegral.integral_const_mul, h₁ fun s => ∫ t in (0 : ℝ)..1,
    (Matrix.of ![(deriv δ t).ofLp, (deriv γ s).ofLp, (δ t - γ s).ofLp]).det / ‖δ t - γ s‖ ^ 3]
  field_simp

/-- The linking number `Knot.lk` of two closed curves of period `2π` that do not meet is the
linking number of the same curves run with period one. -/
theorem lk_eq_linkingNumber {A B : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : Canon.AreDisjointLoops (fun s => A (2 * π * s)) (fun t => B (2 * π * t))) :
    Knot.lk A B = Canon.linkingNumber h := by
  have hp : (2 * π) ≠ 0 := by positivity
  simp only [linkingNumber_eq_lk, mul_inv_cancel_left₀ hp]

/-- The linking number of two different components of a link of period `2π`, taken after passing
to period one, is their linking number `Knot.lk`. -/
theorem linkingNumber_toPeriodOne {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n}
    (h : i ≠ j) : L.toPeriodOne.linkingNumber (i := i) (j := j) h = Knot.lk (L i) (L j) :=
  (lk_eq_linkingNumber (L.toPeriodOne.areDisjointLoops (i := i) (j := j) h)).symm

end Published3.Links
