/-
The kernel of a path and its image on a spectral curve on the sphere.
-/
import Canon.Lemmas.FurtherTheory.PrimeForm
import Canon.Lemmas.FurtherNotions.ArctanSegment.Image
import Canon.Lemmas.FurtherNotions.ArctanSegment.Kernel

/-!
# The kernel of the curve `u = i arctan s²`, `v = -2i arctan s` for a path and its image

## Main results

* `FurtherNotions.ArctanSegment.coeff_one_chainSeries_pair`: the first coefficient of the series.
* `FurtherNotions.ArctanSegment.primeFactor_pair_ne_zero`: the factor made of prime forms is not zero.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold ContDiff OnePoint

namespace FurtherNotions.ArctanSegment

open Canon.Models.RiemannSphereOnePoint FurtherTheory

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
include ha hb

/-- The factor made of prime forms is not zero. -/
theorem primeFactor_pair_ne_zero (hab : a ≠ b) : primeFactor ArctanCurve.curve (pair a b) ≠ 0 := by
  obtain ⟨k, hk, hpos⟩ : ∃ k : ℝ, k ^ 2 = 1 ∧ 0 < k * (b - a) := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  have hd : ∀ t, HasDerivAt (fun t : ℝ => k * Real.arctan ((a + t * (b - a)) ^ 2))
      (k * (2 * (a + t * (b - a)) * (b - a) / (1 + (a + t * (b - a)) ^ 4))) t := fun t =>
    (hasDerivAt_arctan_sq t).const_mul k
  have hk0 : (k : ℂ) ≠ 0 := by
    intro h
    rw [Complex.ofReal_eq_zero.1 h] at hk
    norm_num at hk
  refine primeFactor_ne_zero fun j => ⟨_, div_ne_zero (Complex.exp_ne_zero _) ?_,
    tendsto_inversePrimeForm_of_pos (k := ![Complex.I, -Complex.I] j * k) (M := fun _ _ => 0)
      (φ := fun t => k * Real.arctan ((a + t * (b - a)) ^ 2)) one_pos
      (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_one_sub
      (eventually_Icc_subset.mono fun ε h => ⟨h.1, h.2.trans Ioo_subset_Icc_self⟩)
      ((contDiff_omega_iff_analyticOnNhd.1 (contDiff_const.mul (Real.contDiff_arctan.comp
        ((contDiff_const.add (contDiff_id.mul contDiff_const)).pow 2)))).mono (subset_univ _))
      (fun t ht => ?_) ?_ continuous_const (fun t ht => ?_) fun s hs t ht _ => ?_⟩
  · fin_cases j <;> simp [hk0]
  · have h := segment_pos ha hb ht
    rw [(hd t).deriv, show k * (2 * (a + t * (b - a)) * (b - a) / (1 + (a + t * (b - a)) ^ 4)) =
      2 * (a + t * (b - a)) * (k * (b - a)) / (1 + (a + t * (b - a)) ^ 4) by ring]
    positivity
  · fin_cases j <;> simp [hk0]
  · rw [(hd t).deriv, mul_assoc, ← Complex.ofReal_mul, ← mul_assoc k, ← sq, hk, one_mul]
    exact du_pair ha hb j ht
  · rw [add_zero]
    exact bergman_pair ha hb hab j hs ht

/-- The first coefficient of the series of a path and its image. -/
theorem coeff_one_chainSeries_pair :
    PowerSeries.coeff 1 (chainSeries ArctanCurve.curve (fun _ : Fin 2 => 1) (pair a b)) =
      ((a⁻¹ - b⁻¹ - (b - a)) ^ 3 / 12 +
        (a⁻¹ ^ 3 - b⁻¹ ^ 3 + (a⁻¹ - b⁻¹) - (b ^ 3 - a ^ 3) - (b - a)) / 48 : ℝ) := by
  have hI : IsIterated (iteratedIntegral (X := OnePoint ℂ)) := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  rw [coeff_one_chainSeries, ← comp_cons_elim0]
  simp only [integral_form_zero_three_pair ha hb hI, Finset.prod_const_one, one_mul]
  rw [← Complex.ofReal_sum, ← Finset.sum_div, Finset.sum_sub_distrib, ← Fintype.sum_pow,
    ← Fintype.sum_pow, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  refine (congrArg₂ (fun x y => _ + (x + y)) (integral_form_one_one_pair ha hb hI 0)
    (integral_form_one_one_pair ha hb hI 1)).trans ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

end FurtherNotions.ArctanSegment

end
