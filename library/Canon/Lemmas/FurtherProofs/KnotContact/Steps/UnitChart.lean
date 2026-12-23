/-
The chart of the unit vectors near a unit vector.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldFamily
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The unit vectors near a unit vector

## Main results

* `KnotContact.norm_unitChart`, `KnotContact.contDiff_unitChart`,
  `KnotContact.hasFDerivAt_unitChart`, `KnotContact.inner_fderiv_unitChart`: the values are unit
  vectors, and the chart is smooth.
* `KnotContact.unitChart_eq`: the coordinates of the direction of a vector.
-/

open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

variable {e : Fin 3 → Space}

private theorem inner_chart (he : Orthonormal ℝ e) (u : ℝ × ℝ) :
    ⟪e 0, e 0 + u.1 • e 1 + u.2 • e 2⟫ = 1 := by
  simp [inner_add_right, inner_smul_right, he.inner_eq_zero, he.1]

private theorem chart_ne_zero (he : Orthonormal ℝ e) (u : ℝ × ℝ) :
    e 0 + u.1 • e 1 + u.2 • e 2 ≠ 0 := fun h => by
  have h1 := inner_chart he u
  rw [h, inner_zero_right] at h1
  exact zero_ne_one h1

theorem norm_unitChart (he : Orthonormal ℝ e) (u : ℝ × ℝ) : ‖unitChart e u‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℝ) (chart_ne_zero he u)

theorem unitChart_zero (he : Orthonormal ℝ e) : unitChart e 0 = e 0 := by
  simp [unitChart, he.1]

theorem contDiff_unitChart (he : Orthonormal ℝ e) : ContDiff ℝ ∞ (unitChart e) := by
  have h : ContDiff ℝ ∞ fun u : ℝ × ℝ => e 0 + u.1 • e 1 + u.2 • e 2 := by fun_prop
  exact ((h.norm ℝ (chart_ne_zero he)).inv fun u => norm_ne_zero_iff.2 (chart_ne_zero he u)).smul h

theorem hasFDerivAt_unitChart (he : Orthonormal ℝ e) :
    HasFDerivAt (unitChart e) ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e 2)) 0 := by
  have h : HasFDerivAt (fun u : ℝ × ℝ => e 0 + u.1 • e 1 + u.2 • e 2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e 1) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e 2)) 0 :=
    ((hasFDerivAt_fst.smul_const (e 1)).const_add (e 0)).add (hasFDerivAt_snd.smul_const (e 2))
  have h1 : HasFDerivAt (fun u : ℝ × ℝ => ‖e 0 + u.1 • e 1 + u.2 • e 2‖⁻¹)
      (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
    have h2 : IsLocalMax (fun u : ℝ × ℝ => ‖e 0 + u.1 • e 1 + u.2 • e 2‖⁻¹) 0 := by
      refine Filter.Eventually.of_forall fun u => ?_
      have h3 := real_inner_le_norm (e 0) (e 0 + u.1 • e 1 + u.2 • e 2)
      rw [inner_chart he, he.1, one_mul] at h3
      simpa [he.1] using inv_le_one_of_one_le₀ h3
    rw [← IsLocalMax.fderiv_eq_zero h2]
    exact ((h.differentiableAt.norm ℝ (chart_ne_zero he 0)).inv
      (norm_ne_zero_iff.2 (chart_ne_zero he 0))).hasFDerivAt
  refine (h1.smul h).congr_fderiv ?_
  simp [he.1]

theorem inner_fderiv_unitChart (he : Orthonormal ℝ e) (u w : ℝ × ℝ) :
    ⟪unitChart e u, fderiv ℝ (unitChart e) u w⟫ = 0 := by
  have h1 : HasFDerivAt (unitChart e) (fderiv ℝ (unitChart e) u) u :=
    ((contDiff_unitChart he).differentiable (by simp) u).hasFDerivAt
  have h2 : (fun u => ⟪unitChart e u, unitChart e u⟫) = fun _ => 1 := funext fun u => by
    rw [real_inner_self_eq_norm_sq, norm_unitChart he, one_pow]
  have h3 := DFunLike.congr_fun ((h1.inner ℝ h1).unique (h2 ▸ hasFDerivAt_const (1 : ℝ) u)) w
  simp at h3
  rw [real_inner_comm (unitChart e u)] at h3
  linarith

/-- The coordinates of the direction of a vector. -/
theorem unitChart_eq (he : Orthonormal ℝ e) {v : Space} (hv : 0 < ⟪e 0, v⟫) :
    unitChart e (⟪e 1, v⟫ / ⟪e 0, v⟫, ⟪e 2, v⟫ / ⟪e 0, v⟫) = ‖v‖⁻¹ • v := by
  let b := OrthonormalBasis.mk he
    (he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have h1 : v = ⟪e 0, v⟫ • (e 0 + (⟪e 1, v⟫ / ⟪e 0, v⟫) • e 1 + (⟪e 2, v⟫ / ⟪e 0, v⟫) • e 2) := by
    have h2 := b.sum_repr' v
    simp only [b, OrthonormalBasis.coe_mk, Fin.sum_univ_three] at h2
    rw [smul_add, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hv.ne',
      mul_div_cancel₀ _ hv.ne', h2]
  refine Eq.trans ?_ (congrArg (fun v => ‖v‖⁻¹ • v) h1.symm)
  rw [norm_smul, Real.norm_of_nonneg hv.le, mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ hv.ne', mul_one]
  rfl

theorem inner_unitChart_pos (he : Orthonormal ℝ e) (u : ℝ × ℝ) : 0 < ⟪e 0, unitChart e u⟫ := by
  rw [unitChart, real_inner_smul_right, inner_chart he, mul_one]
  exact inv_pos.2 (norm_pos_iff.2 (chart_ne_zero he u))

/-- The coordinates of a unit vector in the chart. -/
theorem div_inner_unitChart (he : Orthonormal ℝ e) (u : ℝ × ℝ) :
    (⟪e 1, unitChart e u⟫ / ⟪e 0, unitChart e u⟫, ⟪e 2, unitChart e u⟫ / ⟪e 0, unitChart e u⟫) =
      u := by
  have h1 := norm_ne_zero_iff.2 (chart_ne_zero he u)
  simp only [unitChart, real_inner_smul_right, mul_div_mul_left _ _ (inv_ne_zero h1),
    inner_chart he]
  simp [inner_add_right, inner_smul_right, he.inner_eq_zero, he.1]

theorem injective_unitChart (he : Orthonormal ℝ e) : Function.Injective (unitChart e) := by
  intro u v h
  rw [← div_inner_unitChart he u, h, div_inner_unitChart he]

theorem eq_zero_of_fderiv_unitChart (he : Orthonormal ℝ e) {u w : ℝ × ℝ}
    (h : fderiv ℝ (unitChart e) u w = 0) : w = 0 := by
  have h1 := ((contDiff_unitChart he).differentiable (by simp) u).hasFDerivAt
  have h2 := (inner_unitChart_pos he u).ne'
  have h3 (i : Fin 3) : DifferentiableAt ℝ (fun v => ⟪e i, v⟫ / ⟪e 0, v⟫) (unitChart e u) :=
    ((innerSL ℝ (e i)).contDiff.contDiffAt.div (innerSL ℝ (e 0)).contDiff.contDiffAt
      h2).differentiableAt one_ne_zero
  have h4 := DFunLike.congr_fun ((((h3 1).prodMk (h3 2)).hasFDerivAt.comp u h1).unique
    ((funext (div_inner_unitChart he) : _ = id) ▸ hasFDerivAt_id u)) w
  simpa [h] using h4.symm

end KnotContact

end
