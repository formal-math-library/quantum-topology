/-
The bounds with derivatives and for small perturbations.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Basic

/-!
# Derivatives and perturbations

The Clifford relations bound the derivatives of a field in the weights of its image, and both
bounds absorb a small perturbation of first order.

## Main results

* `KapustinWitten.KnotEstimate.weightMass_eq_ofReal`: the weighted norm as an integral.
* `KapustinWitten.KnotEstimate.System.HasBound.exists_estimate`: the estimate.
-/

open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

/-- The square of the weighted norm of a field that vanishes off a compact subset of the half
space is an integral. -/
theorem weightMass_eq_ofReal {F : Type*} [NormedAddCommGroup F] (μ ν : ℝ) {K : Set Coord}
    (hK : IsCompact K) (hKU : K ⊆ upperFour) {u : Coord → F} (hu : ContinuousOn u upperFour)
    (h0 : ∀ z ∉ K, u z = 0) :
    weightMass μ ν u = ENNReal.ofReal (∫ z, (axisWeight (ν - μ) (-ν) z * ‖u z‖) ^ 2) := by
  obtain ⟨h1, h2⟩ := continuous_of_zero_off
    (f := fun z => (axisWeight (ν - μ) (-ν) z * ‖u z‖) ^ 2) hK hKU
    (((contDiffOn_axisWeight _ _).continuousOn.mul hu.norm).pow 2) fun z hz => by simp [h0 z hz]
  rw [← setIntegral_upperFour fun z hz => by simp [h0 z fun h => hz (hKU h)],
    ofReal_integral_eq_lintegral_ofReal (h1.integrable_of_hasCompactSupport h2).restrict
      (ae_of_all _ fun z => sq_nonneg _), weightMass]

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The estimate with derivatives and perturbations.** -/
theorem HasBound.exists_estimate {S : System F} {μ ν : ℝ} (h : S.HasBound μ ν) :
    ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ u f : Coord → F, ContDiff ℝ ∞ u → HasCompactSupport u →
      tsupport u ⊆ {z | 0 < z 3} → Continuous f →
      (∀ z, ‖f z - S.op u z‖ ≤ η * (‖fderiv ℝ u z‖ + ‖u z‖ / z 3)) →
      (∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (-ν) * ‖u z‖) ^ 2) +
          (∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (1 - ν) * ‖fderiv ℝ u z‖) ^ 2) ≤
        C * ∫ z, (axisDist z ^ (ν - μ) * z 3 ^ (1 - ν) * ‖f z‖) ^ 2 := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨Cb, hCb⟩ := S.adjointSystem.bound
  set m : ℝ := 4 * |ν - μ| + |1 - ν| with hm
  set c : ℝ := 3 * C
  set b : ℝ := 24 * (|Cb| + (4 * m + 1)) ^ 2 + 2 * m ^ 2
  set M : ℝ := (c + 24 + b * c) * (1 + 1)
  have hb : 0 ≤ b := by positivity
  have hM0 : 0 ≤ M := by positivity
  refine ⟨1 / (2 * M + 1), by positivity, 2 * M, fun u f hu hus hut hf hfu => ?_⟩
  set η : ℝ := 1 / (2 * M + 1)
  have hη0 : 0 < η := by positivity
  have hη : η * (2 * M + 1) = 1 := one_div_mul_cancel (by positivity)
  have hη1 : η ≤ 1 := by nlinarith
  have hηM : M * η ^ 2 ≤ 1 / 2 := by nlinarith
  set w := axisWeight (ν - μ) (1 - ν)
  have hg : ∀ z, ‖-f z - S.adjointSystem.opAdj u z‖ ≤ η * (‖fderiv ℝ u z‖ + ‖u z‖ / z 3) :=
    fun z => by
      rw [opAdj_eq_neg, adjointSystem_adjointSystem, ← neg_sub', norm_neg]
      exact hfu z
  obtain ⟨-, -, iA⟩ := S.adjointSystem.integrable_weighted hu hus hut hf.neg hg (ν - μ) (1 - ν)
  have h2 := S.adjointSystem.integral_weight_fderiv_le hCb hη1 hm.ge hu hus hut hf.neg hg
  simp only [Pi.neg_apply, norm_neg] at iA h2
  have e1 : ∀ z, (axisWeight (ν - μ) (-ν) z * ‖u z‖) ^ 2 = (w z * ‖u z‖ / z 3) ^ 2 := fun z => by
    by_cases hz : z ∈ upperFour
    · rw [show -ν = 1 - ν - 1 by ring]
      simp only [w, axisWeight, Real.rpow_sub_one (ne_of_gt hz)]
      ring
    · simp [image_eq_zero_of_notMem_tsupport fun h' => hz (hut h')]
  have h1 := hC u ⟨hu, hus, hut⟩
  rw [weightMass_eq_ofReal μ ν hus hut hu.continuous.continuousOn
      fun z hz => image_eq_zero_of_notMem_tsupport hz,
    weightMass_eq_ofReal (μ - 1) (ν - 1) hus hut (S.continuousOn_op hu.contDiffOn)
      fun z hz => S.op_eq_zero hz, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (integral_nonneg fun z => sq_nonneg _)),
    sub_sub_sub_cancel_right, neg_sub] at h1
  have h3 : ∫ z, (w z * ‖S.op u z‖) ^ 2 ≤ 3 * ((∫ z, (w z * ‖f z‖) ^ 2) +
      η ^ 2 * (∫ z, (w z * ‖fderiv ℝ u z‖) ^ 2) +
        η ^ 2 * ∫ z, (w z * ‖u z‖ / z 3) ^ 2) := by
    rw [← (iA _ _).2]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) (iA _ _).1
      (ae_of_all _ fun z => ?_)
    dsimp only
    by_cases hz : z ∈ upperFour
    · have hw : 0 < w z := axisWeight_pos _ _ hz
      refine (pow_le_pow_left₀ (by positivity) ?_ 2).trans ((sq_add_three_le (w z * ‖f z‖)
        (η * (w z * ‖fderiv ℝ u z‖)) (η * (w z * ‖u z‖ / z 3))).trans_eq (by ring))
      refine (mul_le_mul_of_nonneg_left ((norm_le_norm_add_norm_sub' _ (f z)).trans
        (add_le_add le_rfl ((norm_sub_rev _ _).trans_le (hfu z)))) hw.le).trans_eq (by ring)
    · rw [S.op_eq_zero fun h' => hz (hut h'), norm_zero, mul_zero, zero_pow two_ne_zero]
      positivity
  simp only [e1] at h1
  have h4 := add_le_of_absorb (integral_nonneg fun z => sq_nonneg _)
    (integral_nonneg fun z => sq_nonneg _) (integral_nonneg fun z => sq_nonneg _) (c := c)
    (by positivity) hb zero_le_one hηM (h1.trans ((mul_le_mul_of_nonneg_left h3
      C.coe_nonneg).trans_eq (by ring))) h2
  simp only [← e1] at h4
  exact h4

end KapustinWitten.KnotEstimate.System

end
