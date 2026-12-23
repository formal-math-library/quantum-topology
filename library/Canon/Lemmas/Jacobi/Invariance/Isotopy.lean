/-
The series of configuration space integrals on isotopic knots.
-/
import Canon.Lemmas.Jacobi.Invariance.Derivative
import Canon.Lemmas.Jacobi.Invariance.IsotopyFamily

/-!
# The series of configuration space integrals on isotopic knots

Along an isotopy the series flows along half the Bott–Taubes anomaly at the rate of the Gauss
integral, so on isotopic knots it differs by the exponential of half the anomaly times the
difference of the Gauss integrals.

## Main results

* `Jacobi.Invariance.knotConfigurationSeries_eq_exp_mul`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Manifold

noncomputable section

namespace Jacobi.Invariance

open GradedCompletion
open Convergence renaming Space → Vec

/-- The rate of change of the series along a family of curves: its terms, read by linear forms. -/
theorem hasDerivAt_component_series {Γ : CurveFamily} {K : ℝ → Knot.Link 𝓘(ℝ, Vec) Vec 1}
    (hK : ∀ u, Γ.curve u = K u 0) (u : ℝ) (φ : ClosedSpace ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    HasDerivAt
      (fun u => φ (component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) n
        (knotConfigurationSeries ℝ (K u))))
      (-2 * (∫ θ in Ico 0 (2 * Real.pi), tangentForm Γ u θ) *
        φ (component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) n
          (((1 / 2 : ℝ) • bottTaubesAnomaly ℝ) * knotConfigurationSeries ℝ (K u)))) u := by
  have hterm : ∀ w m, component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) m
      (knotConfigurationSeries ℝ (K w)) = knotConfigurationTerm ℝ (Γ.curve w) m := fun w m => by
    rw [hK, component_apply]
    exact PowerSeries.coeff_mk m (knotConfigurationTerm ℝ (K w 0))
  have hα : ∀ m, component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) m
      ((1 / 2 : ℝ) • bottTaubesAnomaly ℝ) = (1 / 2 : ℝ) • bottTaubesAnomalyTerm ℝ m := fun m => by
    rw [map_smul, component_apply]
    exact congrArg ((1 / 2 : ℝ) • ·) (PowerSeries.coeff_mk m (bottTaubesAnomalyTerm ℝ))
  simp only [GradedCompletion.component_mul n, hterm, hα, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact hasDerivAt_knotConfigurationTerm φ n

/-- **On isotopic knots the series differs by the exponential of half the anomaly times the
difference of the Gauss integrals.** -/
theorem knotConfigurationSeries_eq_exp_mul {K₀ K₁ : Knot.Link 𝓘(ℝ, Vec) Vec 1}
    (h : K₀.IsotopicB K₁) :
    knotConfigurationSeries ℝ K₁ =
      exp ((gaussSelfLinking K₁ - gaussSelfLinking K₀) • (1 / 2 : ℝ) • bottTaubesAnomaly ℝ) *
        knotConfigurationSeries ℝ K₀ := by
  obtain ⟨Γ, K, hK, h₀, h₁⟩ := exists_curveFamily_of_isotopicB h
  rw [← h₀, ← h₁]
  refine eq_exp_smul_mul_of_flow (Z := fun u => knotConfigurationSeries ℝ (K u))
    (W := fun u => gaussSelfLinking (K u))
    (W' := fun u => -2 * ∫ θ in Ico 0 (2 * Real.pi), tangentForm Γ u θ) ?_ (fun u => ?_)
    (fun u φ n => hasDerivAt_component_series hK u φ n) 0 1
  · rw [map_smul, component_zero_bottTaubesAnomaly, smul_zero]
  · simp only [gaussSelfLinking, ← hK]
    exact hasDerivAt_singleChord

end Jacobi.Invariance
