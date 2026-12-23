/-
The splitting given by the limits of the singular vectors is contracted along the flow.
-/
import Canon.Lemmas.FurtherNotions.Anosov.Splitting

/-!
# Contraction of the splitting

Along the flow the vectors of the first summand of the splitting shrink exponentially against those
of the second, measured in the frames of the translates of the core.

## Main results

* `FurtherNotions.Anosov.GappedFlow.exists_norm_mul_norm_le`
-/

open Matrix Module FockGoncharov Filter Topology
open scoped Matrix.Norms.L2Operator MatrixGroups

namespace FurtherNotions.Anosov.GappedFlow

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] {m : ℕ} (D : GappedFlow Γ X m)

/-- The vectors of the second summand are stretched by the inverse matrices at least as much as the
singular values allow. -/
theorem exists_norm_le_of_split_eq_zero {p : ℕ} (hp : p < m) : ∃ C, 0 ≤ C ∧ ∀ x ∈ D.core,
    ∀ t, 0 ≤ t → ∀ γ, D.flow t x ∈ D.tile γ → ∀ y : EuclideanSpace ℝ (Fin m),
      toEuclideanLin (D.split p x) y = 0 →
        ‖y‖ ≤ C * singularValue (D.mat γ).val p * ‖toEuclideanLin (D.mat γ)⁻¹.val y‖ := by
  obtain ⟨M, hM⟩ := (D.isCompact_core.image ((continuous_const.sub
    (D.continuous_split hp.le)).norm : Continuous fun x => ‖1 - D.split p x‖)).bddAbove
  have hM' : ∀ x ∈ D.core, ‖1 - D.split p x‖ ≤ max M 1 := fun x hx =>
    (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  obtain ⟨C₁, hC₁, H1⟩ := D.exists_norm_limProj_sub_le 1
  obtain ⟨n₀, hn₀⟩ := ((D.tendsto_exp_mul (max M 1 * C₁)).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  obtain ⟨B, hB⟩ := ((D.finite_setOf_flow_mem n₀).image fun γ =>
    ‖(D.mat γ).val‖ / singularValue (D.mat γ).val p).bddAbove
  refine ⟨max (2 * max M 1) B, by positivity, fun x hx t ht γ hγ y hy => ?_⟩
  set A := D.mat γ
  have hσ : 0 < singularValue A.val p := singularValue_pos A hp
  have hy1 : toEuclideanLin A.val (toEuclideanLin A⁻¹.val y) = y := by
    rw [← toEuclideanLin_mul_apply, Units.mul_inv, toEuclideanLin_one_apply]
  have hn : 0 ≤ singularValue A.val p * ‖toEuclideanLin A⁻¹.val y‖ := by positivity
  rw [mul_assoc]
  by_cases htn : t ≤ n₀
  · have h1 : ‖A.val‖ ≤ B * singularValue A.val p :=
      (div_le_iff₀ hσ).1 (hB ⟨γ, ⟨x, hx, t, ⟨ht, htn⟩, hγ⟩, rfl⟩)
    have h2 := norm_toEuclideanLin_le A.val (toEuclideanLin A⁻¹.val y)
    rw [hy1] at h2
    refine (h2.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hn
  · -- the part of `y` off the limit is almost that off the first singular vectors
    have h1 : toEuclideanLin (1 - D.split p x) (toEuclideanLin (1 - D.limProj p x) y) = y := by
      have : (1 - D.split p x) * (1 - D.limProj p x) = 1 - D.split p x := by
        rw [mul_sub, mul_one, sub_mul, one_mul, D.split_mul_limProj hp.le, sub_self, sub_zero]
      rw [← toEuclideanLin_mul_apply, this, map_sub, LinearMap.sub_apply, hy, sub_zero,
        toEuclideanLin_one_apply]
    have h2 : toEuclideanLin (1 - D.limProj p x) y =
        toEuclideanLin ((1 - topProj A p) * A.val) (toEuclideanLin A⁻¹.val y) -
          toEuclideanLin (D.limProj p x - topProj A p) y := by
      rw [toEuclideanLin_mul_apply, hy1, ← LinearMap.sub_apply, ← map_sub]
      congr 2
      abel
    have h3 : ‖toEuclideanLin (1 - D.limProj p x) y‖ ≤
        singularValue A.val p * ‖toEuclideanLin A⁻¹.val y‖ + C₁ * Real.exp (-D.rate * t) * ‖y‖ := by
      rw [h2]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_toEuclideanLin_le _ _).trans ?_)
        ((norm_toEuclideanLin_le _ _).trans ?_))
      · exact mul_le_mul_of_nonneg_right (norm_one_sub_topProj_mul_le A p) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right (H1 p x (D.mem_tile_one.2 hx) t ht γ hγ) (norm_nonneg _)
    have h4 : ‖y‖ ≤ max M 1 * ‖toEuclideanLin (1 - D.limProj p x) y‖ := by
      conv_lhs => rw [← h1]
      exact (norm_toEuclideanLin_le _ _).trans
        (mul_le_mul_of_nonneg_right (hM' x hx) (norm_nonneg _))
    have h5 : Real.exp (-D.rate * t) ≤ Real.exp (-D.rate * n₀) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (not_le.1 htn).le (neg_nonpos.2 D.rate_pos.le))
    have h6 : max M 1 * (C₁ * Real.exp (-D.rate * t) * ‖y‖) ≤ 1 / 2 * ‖y‖ := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hn₀) (norm_nonneg _)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
    have h7 := h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    rw [mul_add] at h7
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left (2 * max M 1) B) hn)
    linarith

/-- **Contraction.**  Along the flow the vectors of the first summand shrink exponentially against
those of the second. -/
theorem exists_norm_mul_norm_le {p : ℕ} (hp : p + 1 < m) : ∃ C, 0 ≤ C ∧ ∀ x ∈ D.core,
    ∀ t, 0 ≤ t → ∀ γ, D.flow t x ∈ D.tile γ → ∀ v w : EuclideanSpace ℝ (Fin m),
      toEuclideanLin (D.split (p + 1) x) v = v → toEuclideanLin (D.split (p + 1) x) w = 0 →
        ‖toEuclideanLin (D.mat γ)⁻¹.val v‖ * ‖w‖ ≤
          C * Real.exp (-D.rate * t) * (‖v‖ * ‖toEuclideanLin (D.mat γ)⁻¹.val w‖) := by
  obtain ⟨C, hC, H⟩ := D.exists_norm_le_of_split_eq_zero hp
  obtain ⟨C', hC', H'⟩ := D.rev.exists_norm_le_of_split_eq_zero (p := m - (p + 1)) (by omega)
  obtain ⟨C₂, hC₂, H2⟩ := D.exists_ratio_le 1
  refine ⟨C' * C * C₂, by positivity, fun x hx t ht γ hγ v w hv hw => ?_⟩
  set A := D.mat γ
  set x' := (D.hol γ).symm (D.flow t x) with hx'
  have h1 := H x hx t ht γ hγ w hw
  have h2 : ‖toEuclideanLin A⁻¹.val v‖ ≤ C' * (singularValue A.val p)⁻¹ * ‖v‖ := by
    have e1 : D.rev.flow t x' ∈ D.rev.tile γ⁻¹ := by
      show D.flow (-t) x' ∈ D.tile γ⁻¹
      rw [hx', ← D.symm_flow, ← D.flow.map_add, neg_add_cancel, D.flow.map_zero_apply,
        ← mul_one γ⁻¹, D.symm_mem_tile, D.mem_tile_one]
      exact hx
    have e2 : toEuclideanLin (D.rev.split (m - (p + 1)) x') (toEuclideanLin A⁻¹.val v) = 0 := by
      have e3 : D.split (p + 1) x' = A⁻¹.val * D.split (p + 1) x * A.val := by
        have := D.split_hol hp.le γ⁻¹ (D.flow t x)
        rwa [D.split_flow, map_inv, map_inv, _root_.inv_inv] at this
      rw [D.split_rev hp.le, map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, e3,
        ← toEuclideanLin_mul_apply, mul_assoc, Units.mul_inv, mul_one, toEuclideanLin_mul_apply, hv,
        sub_self]
    have h3 : ‖toEuclideanLin A⁻¹.val v‖ ≤ C' * singularValue (D.mat γ⁻¹).val (m - (p + 1)) *
        ‖toEuclideanLin (D.mat γ⁻¹)⁻¹.val (toEuclideanLin A⁻¹.val v)‖ := H' x' hγ t ht γ⁻¹ e1 _ e2
    rw [map_inv, _root_.inv_inv, ← toEuclideanLin_mul_apply, Units.mul_inv,
      toEuclideanLin_one_apply] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC') (norm_nonneg _))
    exact singularValue_inv_le A (by omega)
  have h3 : ratio A p ≤ C₂ * Real.exp (-D.rate * t) := H2 x (D.mem_tile_one.2 hx) t ht γ hγ p hp
  calc _ ≤ C' * (singularValue A.val p)⁻¹ * ‖v‖ *
        (C * singularValue A.val (p + 1) * ‖toEuclideanLin A⁻¹.val w‖) :=
        mul_le_mul h2 h1 (norm_nonneg _) ((norm_nonneg _).trans h2)
    _ = C' * C * ratio A p * (‖v‖ * ‖toEuclideanLin A⁻¹.val w‖) := by rw [ratio]; ring
    _ ≤ C' * C * (C₂ * Real.exp (-D.rate * t)) * (‖v‖ * ‖toEuclideanLin A⁻¹.val w‖) := by
        gcongr
    _ = _ := by ring

end FurtherNotions.Anosov.GappedFlow
