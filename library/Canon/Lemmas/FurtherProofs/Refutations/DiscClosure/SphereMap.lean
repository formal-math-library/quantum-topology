/-
Maps of the sphere from an annulus with one boundary curve.
-/
import Canon.Lemmas.CassonGordon.Filling.Direction
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Spheres from annuli

If both ends of an annulus are the same closed curve and this curve extends to the plane, then the
annulus, with a disc at each end, is a map of the sphere.

## Main results

* `FurtherProofs.DiscClosure.exists_sphereMap`
-/

open Set Filter Topology Complex

noncomputable section

namespace FurtherProofs.DiscClosure

/-- **An annulus whose ends are one closed curve** that extends to the plane is part of a map of the
sphere. -/
theorem exists_sphereMap {Y : Type*} [TopologicalSpace Y] (D : C(ℂ, Y)) (H : C(ℝ × Circle, Y))
    (h0 : ∀ z : Circle, H (0, z) = D z) (h1 : ∀ z : Circle, H (1, z) = D z) :
    ∃ f : C(OnePoint ℂ, Y), (∀ v : ℂ, ‖v‖ ∈ Ioo (1 : ℝ) 2 → f v = H (‖v‖ - 1, circleArg v)) ∧
      ∀ q, f q ∈ range D ∨ ∃ v : ℂ, q = v ∧ ‖v‖ ∈ Ioo (1 : ℝ) 2 := by
  have hz {v : ℂ} {r : ℝ} (hr : 0 < r) (hv : ‖v‖ = r) : (circleArg v : ℂ) = (r : ℂ)⁻¹ * v := by
    rw [coe_circleArg (norm_pos_iff.1 (hv ▸ hr)), hv, div_eq_inv_mul]
  have hc : ContinuousOn (fun v : ℂ => H (‖v‖ - 1, circleArg v)) {v | 1 ≤ ‖v‖} := fun v hv =>
    (H.continuous.continuousAt.comp ((continuous_norm.continuousAt.sub continuousAt_const).prodMk
      (continuousAt_circleArg (norm_pos_iff.1 (one_pos.trans_le hv))))).continuousWithinAt
  have hi : ContinuousOn (fun v : ℂ => D (2 * (starRingEnd ℂ v)⁻¹)) {v | 1 ≤ ‖v‖} := fun v hv =>
    (D.continuous.continuousAt.comp (continuousAt_const.mul (continuous_conj.continuousAt.inv₀
      ((map_ne_zero _).2 (norm_pos_iff.1 (one_pos.trans_le hv)))))).continuousWithinAt
  let g (v : ℂ) : Y := if ‖v‖ ≤ 2 then H (‖v‖ - 1, circleArg v) else D (2 * (starRingEnd ℂ v)⁻¹)
  have hg : ContinuousOn g {v | 1 ≤ ‖v‖} := by
    rw [continuousOn_iff_continuous_domRestrict] at hc hi ⊢
    refine continuous_if_le continuous_subtype_val.norm continuous_const hc.continuousOn
      hi.continuousOn fun v hv => ?_
    have h2 : ‖(v : ℂ)‖ = 2 := hv
    rw [h2, show (2 : ℝ) - 1 = 1 by norm_num, h1,
      hz two_pos h2, inv_def (starRingEnd ℂ v), conj_conj, normSq_conj, normSq_eq_norm_sq, h2]
    congr 1
    push_cast
    ring
  let f (v : ℂ) : Y := if ‖v‖ ≤ 1 then D v else g v
  have hf : Continuous f := continuous_if_le continuous_norm continuous_const
    D.continuous.continuousOn hg fun v hv => by
      have h2 : g v = H (‖v‖ - 1, circleArg v) := if_pos (hv.trans_le one_le_two)
      rw [h2, hv, sub_self, h0, hz one_pos hv, ofReal_one, inv_one, one_mul]
  have hlim : Tendsto f (coclosedCompact ℂ) (𝓝 (D 0)) := by
    rw [coclosedCompact_eq_cocompact]
    have h2 : Tendsto (fun v : ℂ => D (2 * (starRingEnd ℂ v)⁻¹)) (cocompact ℂ) (𝓝 (D 0)) := by
      refine D.continuous.continuousAt.tendsto.comp (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
      simpa using (tendsto_norm_cocompact_atTop (E := ℂ)).inv_tendsto_atTop.const_mul 2
    refine h2.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 2] with v hv
    simp only [f, g, if_neg hv.not_ge, if_neg (one_lt_two.trans hv).not_ge]
  refine ⟨OnePoint.continuousMapMk ⟨f, hf⟩ (D 0) hlim, fun v hv => ?_, fun q => ?_⟩
  · change f v = _
    simp only [f, g, if_neg hv.1.not_ge, if_pos hv.2.le]
  · induction q using OnePoint.rec with
    | infty => exact .inl ⟨0, rfl⟩
    | coe v =>
      by_cases h2 : ‖v‖ ∈ Ioo (1 : ℝ) 2
      · exact .inr ⟨v, rfl, h2⟩
      refine .inl ?_
      change f v ∈ _
      simp only [f, g]
      split_ifs with h3 h4
      · exact mem_range_self _
      · rw [show ‖v‖ - 1 = 1 by linarith [h4.eq_of_not_lt fun h5 => h2 ⟨not_le.1 h3, h5⟩], h1]
        exact mem_range_self _
      · exact mem_range_self _

end FurtherProofs.DiscClosure

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
