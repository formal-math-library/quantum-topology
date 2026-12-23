/-
Series of smooth functions with bounds near a point.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Series of smooth functions near a point

A series of smooth functions is smooth near a point if the derivatives of each order have summable
bounds there.

## Main results

* `FurtherProofs.exists_contDiff_mem_ball`: a smooth map of the space to a ball, which fixes the
  points near the centre.
* `FurtherProofs.contDiffAt_tsum`: series.
* `FurtherProofs.hasSum_iteratedDeriv`: derivatives term by term.
-/

open Finset Filter Metric
open scoped ContDiff Nat Topology

namespace FurtherProofs

variable {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A smooth map to a ball with bounded derivatives which fixes the points near the centre. -/
theorem exists_contDiff_mem_ball (z₀ : Z) {r : ℝ} (hr : 0 < r) : ∃ κ : Z → Z, ContDiff ℝ ∞ κ ∧
    (∀ z, κ z ∈ ball z₀ r) ∧ κ =ᶠ[𝓝 z₀] id ∧
      ∀ m, ∃ D : ℝ, ∀ z, ‖iteratedFDeriv ℝ (m + 1) κ z‖ ≤ D := by
  let χ : ContDiffBump z₀ := ⟨r / 3, r / 2, by positivity, by linarith⟩
  set g : Z → Z := fun z => χ z • (z - z₀)
  have hg : ContDiff ℝ ∞ g := χ.contDiff.smul (contDiff_id.sub contDiff_const)
  refine ⟨fun z => z₀ + g z, contDiff_const.add hg, fun z => ?_, ?_, fun m => ?_⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg χ.nonneg]
    by_cases hz : z ∈ ball z₀ (r / 2)
    · exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt
        ((mem_ball_iff_norm.1 hz).trans (by linarith))
    · rw [χ.zero_of_le_dist (not_lt.1 hz), zero_mul]
      exact hr
  · filter_upwards [χ.eventuallyEq_one] with z hz
    simp [g, hz]
  · obtain ⟨D, hD⟩ := (hg.continuous_iteratedFDeriv (m := m + 1)
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
        ((χ.hasCompactSupport.smul_right (f' := fun z => z - z₀)).iteratedFDeriv (m + 1))
    refine ⟨D, fun z => le_trans (le_of_eq ?_) (hD z)⟩
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ (fun z => z₀ + g z) = fderiv ℝ g from funext fun y => fderiv_const_add z₀]

/-- **Series of smooth functions** whose derivatives have summable bounds near a point. -/
theorem contDiffAt_tsum {f : ℕ → Z → V} (hf : ∀ i, ContDiff ℝ ∞ (f i)) {z₀ : Z} {r : ℝ}
    (hr : 0 < r) (h : ∀ m : ℕ, ∃ c : ℕ → ℝ, Summable c ∧
      ∀ i, ∀ z ∈ ball z₀ r, ‖iteratedFDeriv ℝ m (f i) z‖ ≤ c i) :
    ContDiffAt ℝ ∞ (fun z => ∑' i, f i z) z₀ := by
  obtain ⟨κ, hκ, hκr, hκ0, hD⟩ := exists_contDiff_mem_ball z₀ hr
  choose D hD using hD
  choose c hc hcf using h
  have hc0 (m i : ℕ) : 0 ≤ c m i := (norm_nonneg _).trans (hcf m i z₀ (mem_ball_self hr))
  have h1 : ContDiff ℝ ∞ fun z => ∑' i, f i (κ z) := by
    refine contDiff_tsum (N := ⊤) (v := fun m i => m ! * (∑ j ∈ range (m + 1), c j i) *
      (1 + ∑ j ∈ range m, |D j|) ^ m) (fun i => (hf i).comp hκ)
      (fun m _ => ((summable_sum fun j _ => hc j).mul_left _).mul_right _) fun m i z _ =>
        norm_iteratedFDeriv_comp_le (N := ∞) (hf i) hκ (by exact_mod_cast le_top) z
          (fun j hj => ?_) fun j h1 hj => ?_
    · exact (hcf j i _ (hκr z)).trans (single_le_sum (f := fun j => c j i) (fun j _ => hc0 j i)
        (mem_range.2 (Nat.lt_succ_of_le hj)))
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
      refine (hD j z).trans (le_trans ?_ (le_self_pow₀ (le_add_of_nonneg_right
        (sum_nonneg fun j _ => abs_nonneg _)) (by omega)))
      exact (le_abs_self _).trans ((single_le_sum (f := fun j => |D j|)
        (fun j _ => abs_nonneg _) (mem_range.2 hj)).trans (by simp))
  refine h1.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hκ0] with z hz
  rw [hz, id]

/-- **Derivatives term by term** in one variable. -/
theorem hasSum_iteratedDeriv {f : ℕ → ℝ → V} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (h : ∀ m, ∃ c : ℕ → ℝ, Summable c ∧ ∀ i s, ‖iteratedDeriv m (f i) s‖ ≤ c i) (m : ℕ) (s : ℝ) :
    HasSum (fun i => iteratedDeriv m (f i) s) (iteratedDeriv m (fun s => ∑' i, f i s) s) := by
  choose c hc hcf using h
  have h1 (m i : ℕ) (s : ℝ) : ‖iteratedFDeriv ℝ m (f i) s‖ ≤ c m i :=
    norm_iteratedFDeriv_eq_norm_iteratedDeriv.trans_le (hcf m i s)
  have h2 : Summable fun i => iteratedFDeriv ℝ m (f i) s := .of_norm_bounded (hc m) (h1 m · s)
  have h3 := h2.hasSum.mapL (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => ℝ) V fun _ => 1)
  rwa [← iteratedFDeriv_tsum_apply (N := ⊤) hf (fun k _ => hc k) (fun k i s _ => h1 k i s)
    le_top] at h3

end FurtherProofs
