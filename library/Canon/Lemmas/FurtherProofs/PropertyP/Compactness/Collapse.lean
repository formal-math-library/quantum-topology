/-
A map of a tube that is the identity near a point and constant away from a ray.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Collapsing the complement of a ray

The complement of the origin in `ℝ × F` has a smooth map to itself which is the identity near the
origin and constant away from the ray `{(t, 0) | 0 ≤ t}`.  So a function that is defined near a
puncture extends to everything outside it, if the puncture can be joined to infinity by a tube.

## Main results

* `FurtherProofs.PropertyP.exists_collapse`: the map.
-/

open scoped ContDiff Topology
open Set Metric

noncomputable section

namespace FurtherProofs.PropertyP

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Collapsing the complement of a ray.**  There is a smooth map which is the identity on a small
ball and preserves its complement, has small values, and is constant away from the ray. -/
theorem exists_collapse {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (C : ℝ × F → ℝ × F) (r : ℝ), 0 < r ∧ r < ρ ∧ ContDiff ℝ ∞ C ∧ (∀ z, ‖z‖ < r → C z = z) ∧
      (∀ z, r ≤ ‖z‖ → r ≤ ‖C z‖) ∧ (∀ z, ‖C z‖ ≤ ρ) ∧
      ∀ z : ℝ × F, z.1 ≤ -ρ / 2 ∨ ρ / 2 ≤ ‖z.2‖ → C z = (-ρ, 0) := by
  -- the cut-off functions of the two coordinates, and the bounded time
  obtain ⟨α, hα⟩ : ∃ α : F → ℝ, ContDiff ℝ ∞ α ∧ (∀ y, 0 ≤ α y ∧ α y ≤ 1) ∧
      (∀ y, ‖y‖ ≤ ρ / 4 → α y = 1) ∧ ∀ y, ρ / 2 ≤ ‖y‖ → α y = 0 := by
    let b : ContDiffBump (0 : F) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
    refine ⟨b, b.contDiff, fun y => ⟨b.nonneg, b.le_one⟩, fun y hy => ?_, fun y hy => ?_⟩
    · exact b.one_of_mem_closedBall (by simpa using hy)
    · exact b.zero_of_le_dist (by simpa using hy)
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t, 0 ≤ β t ∧ β t ≤ 1) ∧
      (∀ t, t ≤ -ρ / 2 → β t = 0) ∧ ∀ t, -ρ / 4 ≤ t → β t = 1 := by
    refine ⟨fun t => Real.smoothTransition ((t + ρ / 2) * (4 / ρ)),
      Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).mul contDiff_const),
      fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun t ht => ?_,
      fun t ht => ?_⟩
    · exact Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    · refine Real.smoothTransition.one_of_one_le ?_
      rw [mul_div_assoc', le_div_iff₀ hρ]
      linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t, t ≤ ρ / 4 → σ t = t) ∧
      (∀ t, 0 < t → 0 < σ t) ∧ (∀ t, -ρ / 2 ≤ t → |σ t| ≤ ρ / 2) ∧
      ∀ t, ρ / 2 ≤ t → σ t = ρ / 2 := by
    set S : ℝ → ℝ := fun t => Real.smoothTransition ((t - ρ / 4) * (4 / ρ)) with hS
    have hS0 : ∀ t, 0 ≤ S t ∧ S t ≤ 1 := fun t =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hS1 : ∀ t, t ≤ ρ / 4 → S t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    have hS2 : ∀ t, ρ / 2 ≤ t → S t = 1 := fun t ht => by
      refine Real.smoothTransition.one_of_one_le ?_
      rw [mul_div_assoc', le_div_iff₀ hρ]
      linarith
    have hSc : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).mul contDiff_const)
    refine ⟨fun t => (1 - S t) * t + S t * (ρ / 2), ((contDiff_const.sub hSc).mul contDiff_id).add
      (hSc.mul contDiff_const), fun t ht => by simp [hS1 t ht], fun t ht => ?_, fun t ht => ?_,
      fun t ht => by simp [hS2 t ht]⟩
    · rcases le_total (S t) (1 / 2) with h | h
      · nlinarith [(hS0 t).1]
      · nlinarith [(hS0 t).2, mul_nonneg (sub_nonneg.2 (hS0 t).2) ht.le]
    · show |(1 - S t) * t + S t * (ρ / 2)| ≤ ρ / 2
      rw [abs_le]
      rcases le_total (ρ / 2) t with h | h
      · rw [hS2 t h]
        constructor <;> linarith
      · obtain ⟨h1, h2⟩ := hS0 t
        constructor <;> nlinarith
  set χ : ℝ × F → ℝ := fun z => β z.1 * α z.2 with hχ
  have hχ0 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := fun z =>
    ⟨mul_nonneg (hβ.2.1 _).1 (hα.2.1 _).1, mul_le_one₀ (hβ.2.1 _).2 (hα.2.1 _).1 (hα.2.1 _).2⟩
  set C : ℝ × F → ℝ × F := fun z => χ z • (σ z.1, z.2) + (1 - χ z) • (-ρ, 0) with hC
  have hCs : ContDiff ℝ ∞ C := by
    have h1 : ContDiff ℝ ∞ χ := (hβ.1.comp contDiff_fst).mul (hα.1.comp contDiff_snd)
    exact (h1.smul ((hσ.1.comp contDiff_fst).prodMk contDiff_snd)).add
      ((contDiff_const.sub h1).smul contDiff_const)
  have hCid : ∀ z : ℝ × F, ‖z‖ ≤ ρ / 4 → C z = z := fun z hz => by
    have h1 := (abs_le.1 ((norm_fst_le z).trans hz))
    have h2 : χ z = 1 := by
      simp only [hχ, hβ.2.2.2 z.1 (by linarith [h1.1]), hα.2.2.1 z.2 ((norm_snd_le z).trans hz),
        mul_one]
    simp [hC, h2, hσ.2.1 z.1 h1.2]
  have hCconst : ∀ z : ℝ × F, z.1 ≤ -ρ / 2 ∨ ρ / 2 ≤ ‖z.2‖ → C z = (-ρ, 0) := by
    rintro z (hz | hz)
    · simp [hC, hχ, hβ.2.2.1 z.1 hz]
    · simp [hC, hχ, hα.2.2.2 z.2 hz]
  have hCle : ∀ z, ‖C z‖ ≤ ρ := fun z => by
    by_cases hz : z.1 ≤ -ρ / 2 ∨ ρ / 2 ≤ ‖z.2‖
    · rw [hCconst z hz, Prod.norm_mk, norm_zero, norm_neg, Real.norm_of_nonneg hρ.le,
        max_eq_left hρ.le]
    · push Not at hz
      have h1 : ‖(σ z.1, z.2)‖ ≤ ρ := by
        refine (norm_prod_le_iff (x := (σ z.1, z.2))).2 ⟨?_, by simpa using by linarith⟩
        exact (hσ.2.2.2.1 z.1 hz.1.le).trans (by linarith)
      have h2 : ‖((-ρ, 0) : ℝ × F)‖ = ρ := by
        rw [Prod.norm_mk, norm_zero, norm_neg, Real.norm_of_nonneg hρ.le, max_eq_left hρ.le]
      obtain ⟨h3, h4⟩ := hχ0 z
      calc ‖C z‖ ≤ χ z * ρ + (1 - χ z) * ρ := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul, Real.norm_of_nonneg h3]
              exact mul_le_mul_of_nonneg_left h1 h3
            · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h4), h2]
        _ = ρ := by ring
  have hC0 : ∀ z, C z = 0 → z = 0 := fun z hz => by
    have h1 : χ z * σ z.1 + (1 - χ z) * (-ρ) = 0 := by simpa [hC] using congrArg Prod.fst hz
    have h2 : χ z • z.2 = 0 := by simpa [hC] using congrArg Prod.snd hz
    rcases smul_eq_zero.1 h2 with h3 | h3
    · rw [h3] at h1
      linarith
    · have h4 : χ z = β z.1 := by simp only [hχ, hα.2.2.1 z.2 (by simp [h3]; positivity), mul_one]
      rw [h4] at h1
      obtain ⟨h5, h6⟩ := hβ.2.1 z.1
      rcases le_or_gt z.1 0 with h7 | h7
      · rw [hσ.2.1 z.1 (by linarith)] at h1
        have h8 : β z.1 = 1 := by
          by_contra h9
          nlinarith [mul_nonpos_of_nonneg_of_nonpos h5 h7,
            mul_pos (sub_pos.2 (lt_of_le_of_ne h6 h9)) hρ]
        rw [h8] at h1
        exact Prod.ext (by simpa using h1) h3
      · rw [hβ.2.2.2 z.1 (by linarith)] at h1
        linarith [hσ.2.2.1 z.1 h7]
  -- away from the origin the values are bounded below
  obtain ⟨m, hm, hmC⟩ : ∃ m, 0 < m ∧ ∀ z, ρ / 4 ≤ ‖z‖ → m ≤ ‖C z‖ := by
    set K : Set (ℝ × F) := (Icc (-ρ) ρ ×ˢ closedBall 0 ρ) ∩ {z | ρ / 4 ≤ ‖z‖}
    have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall 0 ρ)).inter_right
      (isClosed_le continuous_const continuous_norm)
    obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' (f := fun z => ‖C z‖) (a := 0)
      hCs.continuous.norm.continuousOn fun z hz => norm_pos_iff.2 fun h1 => by
        have h2 : ρ / 4 ≤ ‖z‖ := hz.2
        rw [hC0 z h1, norm_zero] at h2
        linarith
    refine ⟨min m ρ, lt_min hm hρ, fun z hz => ?_⟩
    by_cases h1 : z.1 ≤ -ρ / 2 ∨ ρ / 2 ≤ ‖z.2‖
    · rw [hCconst z h1, Prod.norm_mk, norm_zero, norm_neg, Real.norm_of_nonneg hρ.le,
        max_eq_left hρ.le]
      exact min_le_right _ _
    · push Not at h1
      refine (min_le_left _ _).trans ?_
      rcases le_total z.1 ρ with h2 | h2
      · exact hmK z ⟨⟨⟨by linarith, h2⟩, by simpa using by linarith⟩, hz⟩
      · have h3 : C z = C (ρ, z.2) := by
          simp only [hC, hχ, hβ.2.2.2 z.1 (by linarith), hβ.2.2.2 ρ (by linarith),
            hσ.2.2.2.2 z.1 (by linarith), hσ.2.2.2.2 ρ (by linarith)]
        rw [h3]
        refine hmK _ ⟨⟨⟨by linarith, le_rfl⟩, by simpa using by linarith⟩, ?_⟩
        show ρ / 4 ≤ ‖(ρ, z.2)‖
        refine le_trans ?_ (norm_fst_le (ρ, z.2))
        rw [Real.norm_of_nonneg hρ.le]
        linarith
  refine ⟨C, min m (ρ / 4), lt_min hm (by positivity), (min_le_right _ _).trans_lt (by linarith),
    hCs, fun z hz => hCid z (hz.le.trans (min_le_right _ _)), fun z hz => ?_, hCle, hCconst⟩
  rcases le_total ‖z‖ (ρ / 4) with h1 | h1
  · rwa [hCid z h1]
  · exact (min_le_left _ _).trans (hmC z h1)

end FurtherProofs.PropertyP
