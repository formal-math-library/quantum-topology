/-
A chart about a closed ball, stretched radially to a chart onto three-space.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Stretching a chart

A smooth chart with the closed unit ball in its target is, on a smaller open set which contains the
preimage of the ball, a positive multiple of a smooth chart onto three-space with the same unit ball.

## Main results

* `FurtherProofs.StabilisationBall.exists_chart_univ`.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace FurtherProofs.StabilisationBall

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The radial stretch of a ball of radius larger than one to the space, the unit ball kept. -/
theorem exists_stretch {r : ℝ} (hr : 1 < r) :
    ∃ S : OpenPartialHomeomorph Space Space, S.source = univ ∧ S.target = ball 0 r ∧
      ContDiff ℝ ∞ S ∧ ContDiffOn ℝ ∞ S.symm (ball 0 r) ∧
      ∀ y, (∃ t : ℝ, 0 < t ∧ S y = t • y) ∧ (‖S y‖ ≤ 1 ↔ ‖y‖ ≤ 1) ∧ (‖S y‖ = 1 ↔ ‖y‖ = 1) := by
  have hr0 : 0 < r := one_pos.trans hr
  have hr1 : 0 < r ^ 2 - 1 := by nlinarith
  set a := (√(r ^ 2 - 1))⁻¹ with ha
  have ha0 : 0 < a := inv_pos.2 (Real.sqrt_pos.2 hr1)
  have ha2 : a ^ 2 * (r ^ 2 - 1) = 1 := by
    rw [ha, inv_pow, Real.sq_sqrt hr1.le, inv_mul_cancel₀ hr1.ne']
  let A : Space ≃ₜ Space := Homeomorph.smulOfNeZero a ha0.ne'
  let B : Space ≃ₜ Space := Homeomorph.smulOfNeZero r hr0.ne'
  obtain ⟨U, hUs, hUt, hU, hUc, hUc'⟩ : ∃ U : OpenPartialHomeomorph Space Space, U.source = univ ∧
      U.target = ball 0 1 ∧ (∀ y, U y = (√(1 + ‖y‖ ^ 2))⁻¹ • y) ∧ ContDiff ℝ ∞ U ∧
      ContDiffOn ℝ ∞ U.symm (ball 0 1) := ⟨OpenPartialHomeomorph.univUnitBall, rfl, rfl, fun _ => rfl,
    OpenPartialHomeomorph.contDiff_univUnitBall, OpenPartialHomeomorph.contDiffOn_univUnitBall_symm⟩
  let S := (A.toOpenPartialHomeomorph.trans U).transHomeomorph B
  have hS : ∀ y, S y = r • (√(1 + ‖a • y‖ ^ 2))⁻¹ • a • y := fun y => congrArg (r • ·) (hU _)
  have hpos : ∀ y : Space, 0 < 1 + ‖a • y‖ ^ 2 := fun y => by positivity
  have hn : ∀ y, ‖S y‖ ^ 2 * (1 + a ^ 2 * ‖y‖ ^ 2) = r ^ 2 * a ^ 2 * ‖y‖ ^ 2 := fun y => by
    have h1 : ‖a • y‖ = a * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg ha0.le]
    have h2 : 0 < 1 + (a * ‖y‖) ^ 2 := by positivity
    rw [hS, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), h1, mul_pow, mul_pow, inv_pow, Real.sq_sqrt h2.le]
    field_simp
  -- the difference of the squared norms from one
  have hdiff : ∀ y, (‖S y‖ ^ 2 - 1) * (1 + a ^ 2 * ‖y‖ ^ 2) = ‖y‖ ^ 2 - 1 := fun y => by
    have h1 := hn y
    linear_combination h1 + ‖y‖ ^ 2 * ha2
  refine ⟨S, ?_, ?_, ?_, ?_, fun y => ⟨⟨r * ((√(1 + ‖a • y‖ ^ 2))⁻¹ * a), ?_, ?_⟩, ?_, ?_⟩⟩
  · simp [S, hUs]
  · ext y
    have h1 : y ∈ S.target ↔ r⁻¹ • y ∈ ball (0 : Space) 1 := by
      rw [← hUt]
      simp [S, B]
    rw [h1, mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
      inv_mul_lt_iff₀ hr0, mul_one]
  · exact (hUc.comp (contDiff_const_smul a)).const_smul r
  · refine (hUc'.comp (contDiff_const_smul r⁻¹).contDiffOn fun y hy => ?_).const_smul a⁻¹
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_lt_iff₀ hr0, mul_one]
    exact hy
  · have := hpos y
    positivity
  · rw [hS, smul_smul, smul_smul, mul_assoc]
  · have h1 := hdiff y
    have h2 : 0 < 1 + a ^ 2 * ‖y‖ ^ 2 := by positivity
    rw [← abs_norm (S y), ← abs_norm y, ← sq_le_one_iff_abs_le_one, ← sq_le_one_iff_abs_le_one,
      ← sub_nonpos, ← sub_nonpos (a := ‖y‖ ^ 2), ← h1]
    exact ⟨fun h => mul_nonpos_of_nonpos_of_nonneg h h2.le, fun h => nonpos_of_mul_nonpos_left h h2⟩
  · have h1 := hdiff y
    have h2 : 1 + a ^ 2 * ‖y‖ ^ 2 ≠ 0 := by positivity
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg (S y)) two_ne_zero,
      ← pow_eq_one_iff_of_nonneg (norm_nonneg y) two_ne_zero, ← sub_eq_zero,
      ← sub_eq_zero (a := ‖y‖ ^ 2), ← h1, mul_eq_zero, or_iff_left h2]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]

/-- A chart about the closed unit ball is stretched to a chart onto space. -/
theorem exists_chart_univ {c : OpenPartialHomeomorph M Space}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hb : closedBall 0 1 ⊆ c.target) :
    ∃ ψ : OpenPartialHomeomorph M Space, ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧ ψ.target = univ ∧
      ψ.source ⊆ c.source ∧ (∀ x ∈ c.source, ‖c x‖ ≤ 1 → x ∈ ψ.source) ∧
      ∀ x ∈ ψ.source, (∃ t : ℝ, 0 < t ∧ c x = t • ψ x) ∧ (‖c x‖ ≤ 1 ↔ ‖ψ x‖ ≤ 1) ∧
        (‖c x‖ = 1 ↔ ‖ψ x‖ = 1) := by
  obtain ⟨δ, hδ, hδt⟩ := (isCompact_closedBall (0 : Space) 1).exists_thickening_subset_open
    c.open_target hb
  rw [thickening_closedBall hδ zero_le_one] at hδt
  obtain ⟨S, hs, ht, hSc, hSs, hS⟩ := exists_stretch (r := δ + 1) (by linarith)
  have hst : ∀ y, S y ∈ c.target := fun y => hδt (ht ▸ S.map_source (hs ▸ mem_univ y))
  let ψ := c.trans S.symm
  have hsrc : ∀ x, x ∈ ψ.source ↔ x ∈ c.source ∧ c x ∈ ball (0 : Space) (δ + 1) := fun x => by
    simp [ψ, ht]
  have hcS : ∀ x ∈ ψ.source, c x = S (ψ x) := fun x hx =>
    (S.right_inv (ht ▸ ((hsrc x).1 hx).2)).symm
  refine ⟨ψ, ?_, ?_, fun x hx => ((hsrc x).1 hx).1, fun x hx hn => (hsrc x).2 ⟨hx, ?_⟩, fun x hx => ?_⟩
  · refine ψ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact hSs.contMDiffOn.comp ((contMDiffOn_of_mem_maximalAtlas hc).mono fun x hx =>
        ((hsrc x).1 hx).1) fun x hx => ((hsrc x).1 hx).2
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hc).comp hSc.contMDiff.contMDiffOn fun y _ => hst y
  · refine eq_univ_of_forall fun y => ?_
    simp only [ψ, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target, hs, univ_inter]
    exact hst y
  · rw [mem_ball_zero_iff]
    linarith
  · rw [hcS x hx]
    exact hS _

end FurtherProofs.StabilisationBall

end
