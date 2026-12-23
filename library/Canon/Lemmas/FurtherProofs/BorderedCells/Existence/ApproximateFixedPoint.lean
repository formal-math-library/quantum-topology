/-
Approximate fixed points of operators on functions.
-/
import Canon.Lemmas.Brouwer.FixedPoint
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Approximate fixed points

A continuous self-map of a cube has a fixed point, by Brouwer's theorem on the ball.  Hence an
operator on the smooth functions with values in the unit interval that respects pointwise
convergence has approximate fixed points: smooth functions whose values on a given compact set are
averages of the values of the image nearby.

## Main results

* `FurtherProofs.BorderedCells.exists_fixedPoint_cube`: Brouwer's theorem on a cube.
* `FurtherProofs.BorderedCells.exists_approximate_fixedPoint`: approximate fixed points.
-/

open Set Filter Metric
open scoped Topology ContDiff Manifold

noncomputable section

namespace FurtherProofs.BorderedCells

/-- **Brouwer's theorem on a cube.** -/
theorem exists_fixedPoint_cube {ι : Type*} [Fintype ι] {T : (ι → ℝ) → ι → ℝ}
    (hT : ContinuousOn T (Icc 0 1)) (hmaps : MapsTo T (Icc 0 1) (Icc 0 1)) :
    ∃ t ∈ Icc (0 : ι → ℝ) 1, T t = t := by
  set R : ℝ := Fintype.card ι + 1
  have hR : 1 ≤ R := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hR0 : 0 < R := by linarith
  let c : EuclideanSpace ℝ ι → ι → ℝ := fun x i => max 0 (min 1 (R * x i))
  have hc : Continuous c := by fun_prop
  have hcm : ∀ x, c x ∈ Icc (0 : ι → ℝ) 1 := fun x =>
    ⟨fun i => le_max_left _ _, fun i => max_le zero_le_one (min_le_left _ _)⟩
  let F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x => WithLp.toLp 2 (R⁻¹ • T (c x))
  have hF : Continuous F := (PiLp.continuous_toLp 2 _).comp
    ((hT.comp_continuous hc hcm).const_smul R⁻¹)
  obtain ⟨x, -, hx⟩ := Brouwer.exists_fixedPoint_closedBall hF.continuousOn fun x _ => by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one]
    calc ∑ i, ‖F x i‖ ^ 2 ≤ ∑ _i : ι, R⁻¹ := Finset.sum_le_sum fun i _ => by
          have h0 : 0 ≤ T (c x) i := (hmaps (hcm x)).1 i
          have h1 : T (c x) i ≤ 1 := (hmaps (hcm x)).2 i
          have hR1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
          have hR2 : 0 < R⁻¹ := inv_pos.2 hR0
          have h2 : R⁻¹ * T (c x) i ≤ R⁻¹ := mul_le_of_le_one_right hR2.le h1
          show ‖R⁻¹ * T (c x) i‖ ^ 2 ≤ R⁻¹
          rw [Real.norm_of_nonneg (by positivity)]
          nlinarith [mul_nonneg hR2.le h0]
      _ ≤ 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← div_eq_mul_inv, div_le_one hR0]
          exact le_add_of_nonneg_right zero_le_one
  refine ⟨c x, hcm x, funext fun i => ?_⟩
  have h : R * x i = T (c x) i := by
    conv_lhs => rw [← hx]
    exact mul_inv_cancel_left₀ hR0.ne' _
  have h0 : 0 ≤ T (c x) i := (hmaps (hcm x)).1 i
  have h1 : T (c x) i ≤ 1 := (hmaps (hcm x)).2 i
  show T (c x) i = max 0 (min 1 (R * x i))
  rw [h, min_eq_right h1, max_eq_right h0]

/-- **Approximate fixed points.**  See the description of the file. -/
theorem exists_approximate_fixedPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε)
    {T : (E → ℝ) → E → ℝ}
    (hT : ∀ w : E → ℝ, ContDiff ℝ ∞ w → (∀ x, w x ∈ Icc (0 : ℝ) 1) → ∀ x ∈ U, T w x ∈ Icc (0 : ℝ) 1)
    (hcont : ∀ (w : ℕ → E → ℝ) (w₀ : E → ℝ),
      (∀ n, ContDiff ℝ ∞ (w n) ∧ ∀ x, w n x ∈ Icc (0 : ℝ) 1) →
      (ContDiff ℝ ∞ w₀ ∧ ∀ x, w₀ x ∈ Icc (0 : ℝ) 1) →
      (∀ x, Tendsto (fun n => w n x) atTop (𝓝 (w₀ x))) →
      ∀ x ∈ U, Tendsto (fun n => T (w n) x) atTop (𝓝 (T w₀ x))) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ (∀ x, w x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ K, ∀ δ, (∀ y ∈ U, dist y x < ε → |T w y - T w x| ≤ δ) → |w x - T w x| ≤ δ := by
  obtain ⟨s, hsK, hsf, hcover⟩ := hK.elim_finite_subcover_image (b := K)
    (c := fun x => ball x ε) (fun x _ => isOpen_ball)
    fun x hx => mem_iUnion₂.2 ⟨x, hx, mem_ball_self hε⟩
  have := hsf.fintype
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hK.isClosed
    (fun i : s => ball (i : E) ε) (fun i => isOpen_ball) fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcover hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  have hsum : ∀ x, ∑ i, χ i x ≤ 1 := fun x => by
    simpa [finsum_eq_sum_of_fintype] using χ.sum_le_one x
  have hone : ∀ x ∈ K, ∑ i, χ i x = 1 := fun x hx => by
    simpa [finsum_eq_sum_of_fintype] using χ.sum_eq_one hx
  let W : (s → ℝ) → E → ℝ := fun t x => ∑ i, t i * χ i x
  have hW : ∀ t ∈ Icc (0 : s → ℝ) 1, ContDiff ℝ ∞ (W t) ∧ ∀ x, W t x ∈ Icc (0 : ℝ) 1 :=
    fun t ht => by
      refine ⟨ContDiff.sum fun i _ => contDiff_const.mul (χ i).contMDiff.contDiff,
        fun x => ⟨?_, ?_⟩⟩
      · exact Finset.sum_nonneg fun i _ => mul_nonneg (ht.1 i) (χ.nonneg i x)
      · exact (Finset.sum_le_sum fun i _ =>
          mul_le_of_le_one_left (χ.nonneg i x) (ht.2 i)).trans (hsum x)
  obtain ⟨t, ht, hfix⟩ := exists_fixedPoint_cube (T := fun t i => T (W t) (i : E)) (fun t ht => by
      refine tendsto_pi_nhds.2 fun i => tendsto_of_seq_tendsto fun u hu => ?_
      obtain ⟨hut, hum⟩ := tendsto_nhdsWithin_iff.1 hu
      obtain ⟨N, hN⟩ := eventually_atTop.1 hum
      refine (tendsto_add_atTop_iff_nat N).1 (hcont (fun n => W (u (n + N))) (W t)
        (fun n => hW _ (hN _ (Nat.le_add_left N n))) (hW t ht) (fun x => ?_) i (hKU (hsK i.2)))
      exact tendsto_finsetSum _ fun j _ => ((tendsto_pi_nhds.1
        (hut.comp (tendsto_add_atTop_nat N)) j).mul_const _))
    fun t ht => ⟨fun i => (hT _ (hW t ht).1 (hW t ht).2 i (hKU (hsK i.2))).1,
      fun i => (hT _ (hW t ht).1 (hW t ht).2 i (hKU (hsK i.2))).2⟩
  refine ⟨W t, (hW t ht).1, (hW t ht).2, fun x hx δ hδ => ?_⟩
  have e : W t x - T (W t) x = ∑ i, χ i x * (T (W t) (i : E) - T (W t) x) := by
    have h1 : T (W t) x = ∑ i, χ i x * T (W t) x := by rw [← Finset.sum_mul, hone x hx, one_mul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub, show T (W t) (i : E) = t i from congrFun hfix i, mul_comm]
  rw [e]
  calc |∑ i, χ i x * (T (W t) (i : E) - T (W t) x)|
      ≤ ∑ i, |χ i x * (T (W t) (i : E) - T (W t) x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, χ i x * δ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (χ.nonneg i x)]
        by_cases h0 : χ i x = 0
        · rw [h0, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left (hδ _ (hKU (hsK i.2)) ?_) (χ.nonneg i x)
          rw [dist_comm]
          exact hχ i (subset_tsupport _ h0)
    _ = δ := by rw [← Finset.sum_mul, hone x hx, one_mul]

end FurtherProofs.BorderedCells
