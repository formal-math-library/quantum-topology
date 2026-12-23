/-
Extending functions without zeros outside a ball of the quaternions to the whole space.
-/
import Canon.Lemmas.HomotopyGroup.SphereGroup
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Functions with a single zero

By Hopf's theorem every map of the group of unit quaternions to itself is homotopic to a power of
the identity.  So a function which is defined outside a ball of the quaternions and has values of
norm one extends smoothly to the whole space with at most one zero, and there it is a power of a
linear coordinate.

## Main results

* `FurtherProofs.PropertyP.exists_homotopic_zpow`: maps of the unit quaternions.
* `FurtherProofs.PropertyP.exists_contDiff_eq_pow`: extension with at most one zero.
-/

open scoped Quaternion Topology unitInterval ContDiff
open Set Filter Metric

noncomputable section

namespace FurtherProofs.PropertyP

/-- The group of unit quaternions. -/
private abbrev X := sphere (0 : ℍ[ℝ]) 1

/-- **Maps from the unit quaternions to themselves are homotopic to powers.** -/
theorem exists_homotopic_zpow (φ : C(X, X)) : ∃ n : ℤ, φ.Homotopic (ContinuousMap.id X ^ n) := by
  have : PathConnectedSpace X := isPathConnected_iff_pathConnectedSpace.1 <|
    isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, Quaternion.finrank_eq_four]
      norm_num) 0 zero_le_one
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 ≃ₜ X :=
    Quaternion.linearIsometryEquivTuple.symm.toHomeomorph.subtype fun x => by
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
      exact (congrArg (· = 1) (Quaternion.linearIsometryEquivTuple.symm.norm_map x)).to_iff.symm
  exact SphereCollapse.exists_homotopic_zpow (k := 3) (by norm_num) e₀ (Homeomorph.refl X) φ

/-- Integral powers of unit quaternions are natural powers of a linear coordinate. -/
theorem exists_pow_eq_smul_zpow (n : ℤ) {r : ℝ} (hr : r ≠ 0) :
    ∃ κ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ], ∀ (θ : X) (s : ℝ),
      κ (s • (θ : ℍ[ℝ])) ^ n.natAbs = (s * r⁻¹) ^ n.natAbs • ((θ ^ n : X) : ℍ[ℝ]) := by
  let R : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ] := ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr))
  have hR : ∀ y, R y = r⁻¹ • y := fun y => rfl
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · refine ⟨R, fun θ s => ?_⟩
    rw [hR, smul_smul, smul_pow, Int.natAbs_natCast, zpow_natCast, Metric.unitSphere.coe_pow,
      mul_comm r⁻¹]
  · let S : ℍ[ℝ] ≃ₗ[ℝ] ℍ[ℝ] :=
      { toFun := star, invFun := star, left_inv := star_star, right_inv := star_star
        map_add' := star_add, map_smul' := fun s y => Quaternion.star_smul s y }
    refine ⟨S.toContinuousLinearEquiv.trans R, fun θ s => ?_⟩
    have h1 : star (θ : ℍ[ℝ]) = (θ : ℍ[ℝ])⁻¹ := by
      rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere]
      simp
    rw [ContinuousLinearEquiv.trans_apply, hR, zpow_neg, zpow_natCast, Metric.unitSphere.coe_inv,
      Metric.unitSphere.coe_pow, ← inv_pow, ← h1, Int.natAbs_neg, Int.natAbs_natCast,
      show S.toContinuousLinearEquiv (s • (θ : ℍ[ℝ])) = s • star (θ : ℍ[ℝ]) from
        Quaternion.star_smul s (θ : ℍ[ℝ]), smul_smul, smul_pow, mul_comm r⁻¹]

/-- The case of values of norm one. -/
private theorem exists_contDiff_eq_pow_of_norm_eq_one {f : ℍ[ℝ] → ℍ[ℝ]} {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hf : ∀ y, a < ‖y‖ → ContDiffAt ℝ ∞ f y ∧ ‖f y‖ = 1) :
    ∃ (n : ℕ) (κ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]) (g : ℍ[ℝ] → ℍ[ℝ]), ContDiff ℝ ∞ g ∧ (∀ y ≠ 0, g y ≠ 0) ∧
      (∀ y, b ≤ ‖y‖ → g y = f y) ∧ ∀ᶠ y in 𝓝 0, g y = κ y ^ n := by
  classical
  obtain ⟨r, har, hrb⟩ := exists_between hab
  have hr : 0 < r := ha.trans_lt har
  have hfc : ∀ y, a < ‖y‖ → ContinuousAt f y := fun y hy => (hf y hy).1.continuousAt
  have hnorm : ∀ (s : ℝ) (θ : X), 0 ≤ s → ‖s • (θ : ℍ[ℝ])‖ = s := fun s θ hs => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hs]
  have har' : ∀ θ : X, a < ‖r • (θ : ℍ[ℝ])‖ := fun θ => by rwa [hnorm r θ hr.le]
  have hφ : ∀ θ : X, f (r • (θ : ℍ[ℝ])) ∈ X := fun θ =>
    mem_sphere_zero_iff_norm.2 (hf _ (har' θ)).2
  let φ : C(X, X) := ⟨fun θ => ⟨_, hφ θ⟩, Continuous.subtype_mk (continuous_iff_continuousAt.2
    fun θ => (hfc _ (har' θ)).comp (f := fun θ : X => r • (θ : ℍ[ℝ]))
      (continuous_subtype_val.const_smul r).continuousAt) hφ⟩
  obtain ⟨n, ⟨F⟩⟩ := exists_homotopic_zpow φ
  obtain ⟨κ, hκ⟩ := exists_pow_eq_smul_zpow n hr.ne'
  set N := n.natAbs
  -- the direction
  let Θ : ℍ[ℝ] → X := fun y => if hy : y = 0 then 1 else ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]⟩
  have hΘ' : ∀ y ≠ 0, (Θ y : ℍ[ℝ]) = ‖y‖⁻¹ • y := fun y hy => by simp only [Θ, dif_neg hy]
  have hΘ : ∀ y, ‖y‖ • (Θ y : ℍ[ℝ]) = y := fun y => by
    by_cases hy : y = 0
    · rw [hy, norm_zero, zero_smul]
    · rw [hΘ' y hy, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]
  have hΘc : ∀ y ≠ 0, ContinuousAt Θ y := fun y hy => by
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 (ContinuousAt.congr
      ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hy)).smul continuousAt_id) ?_)
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz using (hΘ' z hz).symm
  let t : ℍ[ℝ] → I := fun y => projIcc 0 1 zero_le_one (2 - 2 * (‖y‖ * r⁻¹))
  have htc : Continuous t := continuous_projIcc.comp
    (continuous_const.sub (continuous_const.mul (continuous_norm.mul continuous_const)))
  let h : ℍ[ℝ] → ℍ[ℝ] := fun y => (min ‖y‖ r * r⁻¹) ^ N •
    (f (max ‖y‖ r • (Θ y : ℍ[ℝ])) * (φ (Θ y) : ℍ[ℝ])⁻¹ * (F (t y, Θ y) : ℍ[ℝ]))
  have hφ0 : ∀ θ, (φ θ : ℍ[ℝ]) ≠ 0 := fun θ => norm_ne_zero_iff.1 (by simp)
  have h1 : ∀ y, ‖y‖ ≤ r / 2 → h y = κ y ^ N := fun y hy => by
    have h2 : t y = 1 := projIcc_of_right_le _ (by
      have : ‖y‖ * r⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hr]
        linarith
      linarith)
    have h3 : f (r • (Θ y : ℍ[ℝ])) = φ (Θ y) := rfl
    have h4 : F (1, Θ y) = Θ y ^ n := by
      rw [F.apply_one, ContinuousMap.coe_zpow]
      rfl
    simp only [h]
    rw [h2, max_eq_right (by linarith), h3, mul_inv_cancel₀ (hφ0 _), one_mul, h4,
      min_eq_left (by linarith), ← hκ, hΘ]
  have h2 : ∀ y, r ≤ ‖y‖ → h y = f y := fun y hy => by
    have h2 : t y = 0 := projIcc_of_le_left _ (by
      have : 1 ≤ ‖y‖ * r⁻¹ := by rwa [← div_eq_mul_inv, one_le_div hr]
      linarith)
    simp only [h]
    rw [h2, max_eq_left hy, hΘ, F.apply_zero, mul_assoc, inv_mul_cancel₀ (hφ0 _), mul_one,
      min_eq_right hy, mul_inv_cancel₀ hr.ne', one_pow, one_smul]
  have hmax : ∀ y, a < ‖max ‖y‖ r • (Θ y : ℍ[ℝ])‖ := fun y => by
    rw [hnorm _ _ (hr.le.trans (le_max_right _ _))]
    exact har.trans_le (le_max_right _ _)
  have h3 : ∀ y, ‖h y‖ = (min ‖y‖ r * r⁻¹) ^ N := fun y => by
    simp only [h]
    rw [norm_smul, norm_mul, norm_mul, norm_inv, (hf _ (hmax y)).2, norm_eq_of_mem_sphere,
      norm_eq_of_mem_sphere, inv_one, mul_one, mul_one, mul_one, Real.norm_of_nonneg]
    positivity
  have hc : Continuous h := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y = 0
    · refine ContinuousAt.congr (κ.continuous.pow N).continuousAt ?_
      filter_upwards [closedBall_mem_nhds y (half_pos hr)] with z hz
      exact (h1 z (by simpa [hy] using hz)).symm
    · have h4 : ContinuousAt (fun y => (Θ y : ℍ[ℝ])) y :=
        continuous_subtype_val.continuousAt.comp (hΘc y hy)
      refine ((continuous_norm.min continuous_const).mul continuous_const).continuousAt.pow N
        |>.smul ((ContinuousAt.mul ?_ ?_).mul ?_)
      · exact (hfc _ (hmax y)).comp (f := fun y => max ‖y‖ r • (Θ y : ℍ[ℝ]))
          ((continuous_norm.max continuous_const).continuousAt.smul h4)
      · exact (continuous_subtype_val.continuousAt.comp
          (φ.continuous.continuousAt.comp (hΘc y hy))).inv₀ (hφ0 _)
      · exact continuous_subtype_val.continuousAt.comp
          (F.continuous.continuousAt.comp (htc.continuousAt.prodMk (hΘc y hy)))
  -- smoothing
  obtain ⟨g, hg, hgh, hgS, -⟩ := hc.exists_contDiff_approx_and_eqOn (n := ⊤)
    (ε := fun _ => (1 / 3) ^ N) continuous_const (fun _ => by positivity)
    (S := closedBall 0 (r / 3) ∪ {y | b ≤ ‖y‖}) (U := ball 0 (r / 2) ∪ {y | r < ‖y‖})
    (isClosed_closedBall.union (isClosed_le continuous_const continuous_norm))
    ((isOpen_ball.union (isOpen_lt continuous_const continuous_norm)).mem_nhdsSet.2
      (union_subset_union (closedBall_subset_ball (by linarith)) fun y hy => hrb.trans_le hy))
    (fun y hy => ContDiffAt.contDiffWithinAt <| by
      rcases hy with hy | hy
      · refine (κ.contDiff.pow N).contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        exact h1 z (mem_ball_zero_iff.1 hz).le
      · refine (hf y (har.trans hy)).1.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
        exact h2 z (le_of_lt hz))
  refine ⟨N, κ, g, hg, fun y hy hy0 => ?_, fun y hy => ?_, ?_⟩
  · by_cases hyr : ‖y‖ ≤ r / 3
    · have h4 := hgS (Or.inl (mem_closedBall_zero_iff.2 hyr))
      rw [hy0, h1 y (by linarith)] at h4
      exact pow_ne_zero N ((map_ne_zero_iff κ κ.injective).2 hy) h4.symm
    · have h4 := hgh y
      rw [hy0, dist_zero_left, h3] at h4
      refine absurd h4 (not_lt.2 (pow_le_pow_left₀ (by norm_num) ?_ N))
      rw [← div_eq_mul_inv, le_div_iff₀ hr]
      exact le_min (by linarith) (by linarith)
  · rw [hgS (Or.inr hy), h2 y (hrb.le.trans hy)]
  · filter_upwards [closedBall_mem_nhds (0 : ℍ[ℝ]) (show 0 < r / 3 by positivity)] with y hy
    rw [hgS (Or.inl hy), h1 y ?_]
    have := mem_closedBall_zero_iff.1 hy
    linarith

/-- **Functions without zeros outside a ball extend with at most one zero**, which is that of a
power of a linear coordinate. -/
theorem exists_contDiff_eq_pow {f : ℍ[ℝ] → ℍ[ℝ]} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hf : ∀ y, a < ‖y‖ → ContDiffAt ℝ ∞ f y ∧ f y ≠ 0) :
    ∃ (n : ℕ) (κ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]) (g : ℍ[ℝ] → ℍ[ℝ]), ContDiff ℝ ∞ g ∧ (∀ y ≠ 0, g y ≠ 0) ∧
      (∀ y, b ≤ ‖y‖ → g y = f y) ∧ ∀ᶠ y in 𝓝 0, g y = κ y ^ n := by
  have hfn : ∀ y, a < ‖y‖ → ContDiffAt ℝ ∞ (fun y => ‖f y‖) y := fun y hy =>
    (hf y hy).1.norm ℝ (hf y hy).2
  obtain ⟨n, κ, g, hg, hg0, hgf, hgκ⟩ := exists_contDiff_eq_pow_of_norm_eq_one
    (f := fun y => ‖f y‖⁻¹ • f y) ha hab fun y hy =>
      ⟨((hfn y hy).inv (norm_ne_zero_iff.2 (hf y hy).2)).smul (hf y hy).1, by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hf y hy).2)]⟩
  obtain ⟨r, har, hrb⟩ := exists_between hab
  have hr : 0 < r := ha.trans_lt har
  have hrb' : 0 < b ^ 2 - r ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hrb hr.le two_ne_zero)
  let χ : ℍ[ℝ] → ℝ := fun y => Real.smoothTransition ((‖y‖ ^ 2 - r ^ 2) / (b ^ 2 - r ^ 2))
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  have hχ0 : ∀ y, ‖y‖ ≤ r → χ y = 0 := fun y hy =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg _) hy 2)) hrb'.le)
  have hχ1 : ∀ y, b ≤ ‖y‖ → χ y = 1 := fun y hy =>
    Real.smoothTransition.one_of_one_le ((one_le_div hrb').2 (sub_le_sub_right
      (pow_le_pow_left₀ (hr.le.trans hrb.le) hy 2) _))
  let m : ℍ[ℝ] → ℝ := fun y => 1 - χ y + χ y * ‖f y‖
  have hm0 : ∀ y, ‖y‖ ≤ r → m y = 1 := fun y hy => by
    simp only [m, hχ0 y hy, sub_zero, zero_mul, add_zero]
  have hm : ContDiff ℝ ∞ m := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : a < ‖y‖
    · exact (contDiffAt_const.sub hχ.contDiffAt).add (hχ.contDiffAt.mul (hfn y hy))
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖y‖ < r from (not_lt.1 hy).trans_lt har)] with z hz using hm0 z (le_of_lt hz)
  refine ⟨n, κ, fun y => m y • g y, hm.smul hg, fun y hy => smul_ne_zero ?_ (hg0 y hy),
    fun y hy => ?_, ?_⟩
  · by_cases hy : ‖y‖ ≤ r
    · exact hm0 y hy ▸ one_ne_zero
    · have h1 := norm_pos_iff.2 (hf y (har.trans (not_le.1 hy))).2
      have h3 : 0 ≤ χ y := Real.smoothTransition.nonneg _
      rcases h3.eq_or_lt' with h2 | h2
      · simp only [m]
        rw [h2, sub_zero, zero_mul, add_zero]
        exact one_ne_zero
      · exact (add_pos_of_nonneg_of_pos (sub_nonneg.2 (Real.smoothTransition.le_one _))
          (mul_pos h2 h1)).ne'
  · have h1 := norm_ne_zero_iff.2 (hf y (hab.trans_le hy)).2
    simp only [m]
    rw [hχ1 y hy, hgf y hy, sub_self, zero_add, one_mul, smul_smul, mul_inv_cancel₀ h1, one_smul]
  · filter_upwards [hgκ, closedBall_mem_nhds (0 : ℍ[ℝ]) hr] with y hy hyr
    rw [hm0 y (mem_closedBall_zero_iff.1 hyr), one_smul, hy]

end FurtherProofs.PropertyP
