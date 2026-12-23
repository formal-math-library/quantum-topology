/-
Near covectors have near directions.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Target
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Ends

/-!
# Directions of near covectors

## Main results

* `KnotContact.dist_unitCovector_le`, `KnotContact.dist_unitCovector_le_relDist`: covectors that are
  near in the cylindrical metric have near directions.
-/

noncomputable section

namespace KnotContact

open Compactness (relDist)

/-- Vectors near a positive multiple of a unit vector have nearly its direction. -/
theorem norm_inv_norm_smul_sub_le {y d : Space} (hd : ‖d‖ = 1) {a : ℝ} (ha : 0 < a) :
    ‖‖y‖⁻¹ • y - d‖ ≤ 2 / a * ‖y - a • d‖ := by
  obtain rfl | hy := eq_or_ne y 0
  · simp [norm_smul, hd, abs_of_pos ha, ha.ne']
  have h₁ : ‖y‖⁻¹ • y - d = (‖y‖⁻¹ - a⁻¹) • y + a⁻¹ • (y - a • d) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul, sub_smul]
    abel
  have h₂ : ‖(‖y‖⁻¹ - a⁻¹) • y‖ ≤ a⁻¹ * ‖y - a • d‖ := by
    have h₃ := abs_norm_sub_norm_le (a • d) y
    rw [norm_smul, hd, mul_one, Real.norm_of_nonneg ha.le, norm_sub_rev] at h₃
    calc ‖(‖y‖⁻¹ - a⁻¹) • y‖ = |(‖y‖⁻¹ - a⁻¹) * ‖y‖| := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_norm]
      _ = |a⁻¹ * (a - ‖y‖)| := by
        congr 1
        field_simp
      _ ≤ _ := by
        rw [abs_mul, abs_of_pos (inv_pos.2 ha)]
        exact mul_le_mul_of_nonneg_left h₃ (inv_pos.2 ha).le
  rw [h₁]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul a⁻¹, Real.norm_of_nonneg (inv_pos.2 ha).le, div_eq_mul_inv]
  linarith

/-- The unit covectors of a covector near a multiple of another one and of this one are near. -/
theorem dist_unitCovector_le {x y : Phase} (hy : y.2 ≠ 0) {a : ℝ} (ha : 0 < a) :
    dist (unitCovector x) (unitCovector y) ≤
      max 1 (2 / a) * ‖(x.1 - y.1, ‖y.2‖⁻¹ • (x.2 - a • y.2))‖ := by
  have hy' := norm_pos_iff.2 hy
  refine max_le ?_ ?_
  · rw [dist_eq_norm]
    exact (norm_fst_le (x.1 - y.1, ‖y.2‖⁻¹ • (x.2 - a • y.2))).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  · rw [dist_eq_norm]
    refine (norm_inv_norm_smul_sub_le (by simp [unitCovector, norm_smul, hy])
      (mul_pos ha hy')).trans ?_
    have h := norm_snd_le (x.1 - y.1, ‖y.2‖⁻¹ • (x.2 - a • y.2))
    refine le_trans (le_of_eq ?_) (mul_le_mul (le_max_right 1 (2 / a)) h (norm_nonneg _)
      (by positivity))
    dsimp only [unitCovector]
    rw [norm_smul, norm_inv, norm_norm, smul_smul, mul_assoc, mul_inv_cancel₀ hy'.ne', mul_one]
    field_simp

/-- The unit covectors of near covectors are near. -/
theorem dist_unitCovector_le_relDist {x y : Phase} (hy : y.2 ≠ 0) :
    dist (unitCovector x) (unitCovector y) ≤ 2 * relDist x y := by
  refine (dist_unitCovector_le hy one_pos).trans ?_
  rw [div_one, max_eq_right one_le_two, one_smul]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) zero_le_two
  · exact le_add_of_nonneg_right (by positivity)
  · rw [norm_smul, norm_inv, norm_norm]
    exact le_add_of_nonneg_left (norm_nonneg _)

end KnotContact
