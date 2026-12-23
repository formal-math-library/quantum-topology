/-
A density on the plane with bounded derivatives.
-/
import Canon.Lemmas.InstantonFloer.PerturbationSpace

/-!
# A density on the disc with bounded derivatives

## Main results

* `SingularInstanton.exists_discDensity_le`: a smooth density on the plane which vanishes near the
  unit circle, with a bound of its derivatives up to each order.
-/

open scoped ContDiff
open Metric

namespace SingularInstanton

/-- A smooth density on the plane such that, for each order, large numbers bound the derivatives up
to this order and the inverse of the distance of its support from the unit circle. -/
theorem exists_discDensity_le : ∃ μ : EuclideanSpace ℝ (Fin 2) → ℝ, (ContDiff ℝ ∞ μ ∧
    (∀ y, 0 ≤ μ y) ∧ (∃ r < 1, ∀ y, r ≤ ‖y‖ → μ y = 0) ∧ ∫ y, μ y = 1) ∧
      ∀ m : ℕ, ∃ S, ∀ s ≥ S, 0 ≤ s ∧ (∀ k ≤ m, ∀ y, ‖iteratedFDeriv ℝ k μ y‖ ≤ s) ∧
        ∀ y, 1 - s⁻¹ ≤ ‖y‖ → μ y = 0 := by
  obtain ⟨μ, hμ, h0, ⟨r, hr, hμr⟩, h1⟩ := exists_discDensity
  refine ⟨μ, ⟨hμ, h0, ⟨r, hr, hμr⟩, h1⟩, fun m => ?_⟩
  have hc : HasCompactSupport μ := .intro (isCompact_closedBall 0 r) fun y hy =>
    hμr y (not_le.1 (mt mem_closedBall_zero_iff.2 hy)).le
  have hk (k : ℕ) : ∃ D, ∀ y, ‖iteratedFDeriv ℝ k μ y‖ ≤ D :=
    (hc.iteratedFDeriv k).exists_bound_of_continuous
      (hμ.continuous_iteratedFDeriv (mod_cast le_top))
  choose D hD using hk
  obtain ⟨S, hS⟩ := ((Finset.range (m + 1)).image D).bddAbove
  refine ⟨max S (1 - r)⁻¹, fun s hs => ⟨?_, fun k hkm y => ?_, fun y hy => hμr y ?_⟩⟩
  · exact (inv_nonneg.2 (sub_nonneg.2 hr.le)).trans ((le_max_right _ _).trans hs)
  · exact (hD k y).trans ((hS (Finset.mem_coe.2 (Finset.mem_image_of_mem D
      (Finset.mem_range_succ_iff.2 hkm)))).trans ((le_max_left _ _).trans hs))
  · have h2 := inv_le_of_inv_le₀ (sub_pos.2 hr) ((le_max_right _ _).trans hs)
    linarith

end SingularInstanton
