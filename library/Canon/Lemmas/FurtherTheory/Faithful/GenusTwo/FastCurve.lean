/-
Smooth curves made of infinitely many small loops.
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Smooth curves made of infinitely many small loops

Loops that become small fast enough, run one after the other in times that add up to a finite
time, form one smooth curve.

## Main definitions

* `FurtherTheory.Faithful.Tip.bump`: a smooth function that is positive exactly between `0` and `1`.
* `FurtherTheory.Faithful.Tip.chain`: the curve that runs the `j`-th loop between the times
  `2⁻ʲ⁻¹` and `2⁻ʲ`.

## Main results

* `FurtherTheory.Faithful.Tip.contDiff_chain`: this curve is smooth.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful.Tip

/-- A smooth function that is positive exactly between `0` and `1` and is `1` in the middle. -/
def bump (t : ℝ) : ℝ := Real.smoothTransition (3 * t) * Real.smoothTransition (3 * (1 - t))

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem bump_pos {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : 0 < bump t :=
  mul_pos (Real.smoothTransition.pos_of_pos (by linarith [h.1]))
    (Real.smoothTransition.pos_of_pos (by linarith [h.2]))

theorem bump_le_one (t : ℝ) : bump t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem bump_eq_zero {t : ℝ} (h : t ∉ Ioo (0 : ℝ) 1) : bump t = 0 := by
  rcases le_or_gt t 0 with h0 | h0
  · rw [bump, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have h1 : 1 ≤ t := not_lt.1 fun h1 => h ⟨h0, h1⟩
    rw [bump, Real.smoothTransition.zero_of_nonpos (x := 3 * (1 - t)) (by linarith), mul_zero]

theorem bump_eq_one {t : ℝ} (h : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) : bump t = 1 := by
  rw [bump, Real.smoothTransition.one_of_one_le (by linarith [h.1]),
    Real.smoothTransition.one_of_one_le (by linarith [h.2]), one_mul]

theorem tendsto_bump_zero : Tendsto bump (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨((contDiff_bump.continuous.tendsto 0).mono_left
    nhdsWithin_le_nhds).trans_eq (by rw [bump_eq_zero (by simp)]), by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using bump_pos ht⟩

theorem tendsto_bump_one : Tendsto bump (𝓝[<] 1) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨((contDiff_bump.continuous.tendsto 1).mono_left
    nhdsWithin_le_nhds).trans_eq (by rw [bump_eq_zero (by simp)]), by
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using bump_pos ht⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A smooth function that vanishes outside of the unit interval has bounded derivatives. -/
theorem exists_norm_iteratedFDeriv_le {F : ℝ → W} (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ t ∉ Ioo (0 : ℝ) 1, F t = 0) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, ‖iteratedFDeriv ℝ m F t‖ ≤ K := by
  have hs : HasCompactSupport F := HasCompactSupport.intro isCompact_Icc fun t ht =>
    h0 t fun h => ht (Ioo_subset_Icc_self h)
  have hc : Continuous fun t => iteratedFDeriv ℝ m F t :=
    hF.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨K, hK⟩ := hc.norm.bounded_above_of_compact_support (hs.iteratedFDeriv m).norm
  exact ⟨K, (norm_nonneg _).trans ((hK 0).trans' (le_abs_self _)), fun t =>
    (le_abs_self _).trans (hK t)⟩

/-- The curve that runs the loop `F j` between the times `2⁻ʲ⁻¹` and `2⁻ʲ`. -/
def chain (F : ℕ → ℝ → W) (t : ℝ) : W := ∑' j, F j (2 ^ (j + 1) * t - 1)

/-- The size that the `j`-th loop may have. -/
def loopSize (j : ℕ) : ℝ := (1 / 2) ^ (j * (j + 1))

theorem loopSize_pos (j : ℕ) : 0 < loopSize j := by unfold loopSize; positivity

/-- Loops that become small fast enough form a smooth curve. -/
theorem contDiff_chain [CompleteSpace W] {F : ℕ → ℝ → W} (hF : ∀ j, ContDiff ℝ ∞ (F j))
    (hb : ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ j t, ‖iteratedFDeriv ℝ m (F j) t‖ ≤ K * loopSize j) :
    ContDiff ℝ ∞ (chain F) := by
  choose K hK0 hK using hb
  have hG : ∀ j, ContDiff ℝ ∞ fun t : ℝ => F j (2 ^ (j + 1) * t - 1) := fun j =>
    (hF j).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine contDiff_tsum_of_eventually (v := fun m j => K m * (1 / 2) ^ j) hG
    (fun m _ => (summable_geometric_two).mul_left _) fun m _ => ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (m + 1)] with j hj t
  have h1 : iteratedDeriv m (fun t : ℝ => F j (2 ^ (j + 1) * t - 1)) t =
      ((2 : ℝ) ^ (j + 1)) ^ m • iteratedDeriv m (F j) (2 ^ (j + 1) * t - 1) := by
    have h2 := congrFun (iteratedDeriv_comp_const_smul (n := m)
      (f := fun u : ℝ => F j (u - 1))
      (((hF j).comp (contDiff_id.sub contDiff_const)).of_le (by exact_mod_cast le_top))
      ((2 : ℝ) ^ (j + 1))) t
    rw [h2]
    simp only [iteratedDeriv_comp_sub_const]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, h1, norm_smul,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hK m j _) (by positivity)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hK0 m)
  rw [loopSize, ← pow_mul, one_div, inv_pow, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
  refine pow_le_pow_right₀ one_le_two ?_
  nlinarith

omit [NormedSpace ℝ W] in
/-- Between the times `2⁻ʲ⁻¹` and `2⁻ʲ` the curve runs the `j`-th loop. -/
theorem chain_eq {F : ℕ → ℝ → W} (h0 : ∀ j, ∀ t ∉ Ioo (0 : ℝ) 1, F j t = 0) {j : ℕ} {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : chain F ((u + 1) / 2 ^ (j + 1)) = F j u := by
  have hj : (2 : ℝ) ^ (j + 1) * ((u + 1) / 2 ^ (j + 1)) - 1 = u := by field_simp; ring
  refine (tsum_eq_single j fun i hi => h0 i _ fun h => ?_).trans (by rw [hj])
  have h1 : (2 : ℝ) ^ (i + 1) * ((u + 1) / 2 ^ (j + 1)) =
      (u + 1) * (2 ^ (i + 1) / 2 ^ (j + 1)) := by ring
  rw [h1] at h
  rcases lt_or_gt_of_ne hi with hij | hij
  · have h2 : (2 : ℝ) ^ (i + 1) / 2 ^ (j + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos, one_mul, ← pow_succ]
      exact pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt (Nat.succ_lt_succ hij))
    nlinarith [h.1, hu.1, hu.2]
  · have h2 : 2 ≤ (2 : ℝ) ^ (i + 1) / 2 ^ (j + 1) := by
      rw [le_div_iff₀ (by positivity), ← pow_succ']
      exact pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt (Nat.succ_lt_succ hij))
    nlinarith [h.2, hu.1, hu.2]

omit [NormedSpace ℝ W] in
/-- The values of the curve are values of the loops. -/
theorem chain_mem {F : ℕ → ℝ → W} (h0 : ∀ j, ∀ t ∉ Ioo (0 : ℝ) 1, F j t = 0) (t : ℝ) :
    chain F t = 0 ∨ ∃ j, ∃ u ∈ Ioo (0 : ℝ) 1, chain F t = F j u := by
  by_cases h : ∃ j, (2 : ℝ) ^ (j + 1) * t - 1 ∈ Ioo (0 : ℝ) 1
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, _, hj, ?_⟩
    have h1 := chain_eq h0 (j := j) (Ioo_subset_Icc_self hj)
    rwa [sub_add_cancel, mul_div_cancel_left₀ _ (by positivity)] at h1
  · exact Or.inl ((tsum_congr fun j => h0 j _ fun hj => h ⟨j, hj⟩).trans tsum_zero)

end FurtherTheory.Faithful.Tip

end
