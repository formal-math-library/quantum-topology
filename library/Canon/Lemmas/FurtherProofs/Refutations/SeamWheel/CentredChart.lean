/-
Coordinates centred at a boundary point, extended to the whole manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.ChartLift
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Coordinates centred at a boundary point

The coordinates of a chart at a boundary point, moved to the origin and stretched, agree near the
point with a smooth map on the whole manifold, which has large values elsewhere.

## Main definitions

* `FurtherProofs.IsCentredChart P x₀ c R a`: the smooth map `a` is the chart at `x₀`, centred and
  stretched by `c`, where its values have norm less than `R`.

## Main results

* `FurtherProofs.exists_isCentredChart`: there are such maps.
-/

open Set Function BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs

variable {n : ℕ}

/-- The smooth map `a` is the chart at `x₀`, centred and stretched by `c`, at all points where its
value has norm less than `R`, and takes all values of the half space of norm less than `R`. -/
structure IsCentredChart (P : PolarisedManifold n) (x₀ : P.M) (c R : ℝ)
    (a : P.M → EuclideanSpace ℝ (Fin (n + 1))) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ a
  /-- It is stretched by a positive factor. -/
  pos : 0 < c
  /-- It is the centred chart where its values are small. -/
  eq_chart : ∀ x, ‖a x‖ < R → x ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ∧
    a x = c • (extChartAt (𝓡∂ (n + 1)) x₀ x - extChartAt (𝓡∂ (n + 1)) x₀ x₀)
  /-- It takes all small values of the half space. -/
  surj : ∀ u : EuclideanSpace ℝ (Fin (n + 1)), 0 ≤ u 0 → ‖u‖ < R → ∃ x, a x = u

/-- The points of the boundary have height zero. -/
theorem IsCentredChart.apply_incl_zero {P : PolarisedManifold n} {s : P.N} {c R : ℝ}
    {a : P.M → EuclideanSpace ℝ (Fin (n + 1))} (ha : IsCentredChart P (P.incl s) c R a) {z : P.N}
    (hz : ‖a (P.incl z)‖ < R) : a (P.incl z) 0 = 0 := by
  obtain ⟨h1, h2⟩ := ha.eq_chart _ hz
  have h3 : ∀ z, P.incl z ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl s)).source →
      extChartAt (𝓡∂ (n + 1)) (P.incl s) (P.incl z) 0 = 0 := fun z h =>
    (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero h).1 (P.isBoundary.2.2.1.le ⟨z, rfl⟩)
  rw [h2, PiLp.smul_apply, PiLp.sub_apply, h3 z h1, h3 s (mem_extChartAt_source _), sub_zero,
    smul_zero]

/-- A vector of the half space of norm at least `b`, moved towards `b e₀`, stays large. -/
theorem sq_le_two_mul_norm_sq {w : EuclideanSpace ℝ (Fin (n + 1))} {b t : ℝ} (hw : 0 ≤ w 0)
    (hb : 0 ≤ b) (hbw : b ≤ ‖w‖) (ht : t ∈ Icc (0 : ℝ) 1) :
    b ^ 2 ≤ 2 * ‖t • w + (1 - t) • b • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)‖ ^ 2 := by
  have h : inner ℝ (t • w) ((1 - t) • b • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) =
      t * (1 - t) * b * w 0 := by
    simp [inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_right]
    ring
  rw [norm_add_sq_real, h, norm_smul, norm_smul, norm_smul, PiLp.norm_single, norm_one,
    mul_one, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
    Real.norm_of_nonneg hb]
  have h1 : 0 ≤ t * (1 - t) * b * w 0 :=
    mul_nonneg (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) hb) hw
  have h2 : b ^ 2 ≤ ‖w‖ ^ 2 := by gcongr
  nlinarith [sq_nonneg (2 * t - 1), mul_nonneg (sq_nonneg t) (sub_nonneg.2 h2), sq_nonneg b,
    mul_nonneg (sq_nonneg (2 * t - 1)) (sq_nonneg b)]

/-- **The chart at a boundary point extends.** -/
theorem exists_isCentredChart (P : PolarisedManifold n) (s : P.N) {U : Set P.M}
    (hU : U ∈ 𝓝 (P.incl s)) (R : ℝ) :
    ∃ c a, IsCentredChart P (P.incl s) c R a ∧ ∀ x, ‖a x‖ < R → x ∈ U := by
  set x₀ := P.incl s
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  obtain ⟨ψ, hψ⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓡∂ (n + 1)) hU).ex_mem
  have h0 : φ x₀ 0 = 0 := (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero
    (mem_extChartAt_source x₀)).1 (P.isBoundary.2.2.1.le ⟨s, rfl⟩)
  have hrIn := ψ.rIn_pos
  set b := 2 * (|R| + 1) with hb
  have hb0 : 0 < b := by positivity
  have hRb : R < b := by linarith [le_abs_self R, abs_nonneg R]
  have hRb2 : R ^ 2 < b ^ 2 / 2 := by nlinarith [sq_abs R, abs_nonneg R]
  set c := b / ψ.rIn with hc
  have hc0 : 0 < c := div_pos hb0 hrIn
  set w : P.M → EuclideanSpace ℝ (Fin (n + 1)) := fun x => c • (φ x - φ x₀) with hw
  set a : P.M → EuclideanSpace ℝ (Fin (n + 1)) := fun x =>
    ψ x • w x + (1 - ψ x) • b • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) with ha
  have hw0 : ∀ x ∈ φ.source, 0 ≤ w x 0 := fun x hx => by
    have := extChartAt_target_subset_range x₀ (φ.map_source hx)
    rw [range_modelWithCornersEuclideanHalfSpace] at this
    simpa [hw, h0] using mul_nonneg hc0.le this
  -- small values are taken near the point
  have hsmall : ∀ x, ‖a x‖ < R → x ∈ support ψ ∧ ψ x = 1 := by
    intro x hx
    have hR : 0 < R := (norm_nonneg _).trans_lt hx
    by_cases hs : x ∈ support ψ
    · refine ⟨hs, by_contra fun h1 => ?_⟩
      have hxs : x ∈ (chartAt (EuclideanHalfSpace (n + 1)) x₀).source := ψ.support_subset_source hs
      have hd : ψ.rIn < ‖φ x - φ x₀‖ := by
        rw [← dist_eq_norm]
        exact not_le.1 fun h => h1 (ψ.one_of_dist_le hxs h)
      have hbw : b ≤ ‖w x‖ := by
        rw [hw, norm_smul, Real.norm_of_nonneg hc0.le, hc, div_mul_eq_mul_div, le_div_iff₀ hrIn]
        gcongr
      have := sq_le_two_mul_norm_sq (hw0 x (by rwa [extChartAt_source])) hb0.le hbw
        (ψ.mem_Icc (x := x))
      nlinarith [norm_nonneg (a x)]
    · exfalso
      simp only [ha, notMem_support.1 hs, zero_smul, zero_add, sub_zero, one_smul, norm_smul,
        PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg hb0.le] at hx
      exact hx.not_gt hRb
  refine ⟨c, a, ⟨?_, hc0, fun x hx => ?_, fun u hu hR => ?_⟩, fun x hx => ?_⟩
  · refine (ψ.contMDiff_smul ?_).add ((contMDiff_const.sub ψ.contMDiff).smul contMDiff_const)
    have h : ContDiff ℝ ∞ fun v => c • (v - φ x₀) := by fun_prop
    exact h.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt
  · obtain ⟨hs, h1⟩ := hsmall x hx
    refine ⟨by rw [extChartAt_source]; exact ψ.support_subset_source hs, ?_⟩
    simp only [ha, hw, h1, one_smul, sub_self, zero_smul, add_zero]
    rfl
  · have hR0 : 0 < R := (norm_nonneg _).trans_lt hR
    have hd : ‖c⁻¹ • u‖ ≤ ψ.rIn := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hc0.le, inv_mul_le_iff₀ hc0, hc,
        div_mul_cancel₀ _ hrIn.ne']
      exact (hR.trans hRb).le
    have ht : φ x₀ + c⁻¹ • u ∈ φ.target := by
      refine ψ.closedBall_subset ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact hd.trans ψ.rIn_lt_rOut.le
      · rw [range_modelWithCornersEuclideanHalfSpace]
        show 0 ≤ φ x₀ 0 + c⁻¹ * u 0
        rw [h0, zero_add]
        exact mul_nonneg (inv_nonneg.2 hc0.le) hu
    have h1 : ψ (φ.symm (φ x₀ + c⁻¹ • u)) = 1 := by
      refine ψ.one_of_dist_le ?_ ?_
      · rw [← extChartAt_source (I := 𝓡∂ (n + 1))]
        exact φ.map_target ht
      · rw [φ.right_inv ht, dist_eq_norm, add_sub_cancel_left]
        exact hd
    refine ⟨φ.symm (φ x₀ + c⁻¹ • u), ?_⟩
    simp only [ha, hw, h1, φ.right_inv ht, add_sub_cancel_left, smul_inv_smul₀ hc0.ne', one_smul,
      sub_self, zero_smul, add_zero]
  · exact hψ (subset_tsupport _ (hsmall x hx).1)

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
