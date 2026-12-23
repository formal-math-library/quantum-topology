/-
The values of the functions of the loops at the critical points on the neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.FunctionInvariance
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Function
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Profile
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignCritical

/-!
# The function at the critical points

The function of the perturbation on the neck of genus two is bounded.  At a critical point it is
the sum of the total weights of the families of loops with negative signs, times minus two.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.function_eq`: the values.
* `FurtherProofs.PropertyP.IsFramedNeck.exists_isLoopProfile`: small profiles for which both
  families have the same total weight.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold MeasureTheory FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}
  {q : G → ℍ[ℝ]} {κ : Fin 2 → ℝ → ℝ → ℝ} {s : Fin 3 → ℤˣ} {g g' : ℝ × ℂ → ℍ[ℝ]}
  {e : Fin 3 → (x : N) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {A : Fin 3 → N → ℍ[ℝ]} [BoundarylessManifold I N] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N]

/-- The function of a layer of loops is bounded. -/
theorem LoopLayer.abs_speed_mul_function_le (L : LoopLayer he q) (ht : IsTwist e q)
    (hA : IsConnection I q A) : |L.speed * (L.sliceTerm ht).function A| ≤
      2 * ∫ x, |L.weight x| ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  rw [speed_mul_function_sliceTerm ht hA, ← integral_const_mul]
  have h0 : Integrable (fun x => 2 * |L.weight x|) (frameVolume e) :=
    (L.contMDiff_weight.continuous.abs.const_mul 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (Real.norm_eq_abs _).symm.trans_le
    (MeasureTheory.norm_integral_le_of_norm_le h0 (.of_forall fun x => ?_))
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  by_cases hx : x ∈ L.region
  · have h1 : |(L.holonomy A x).re| ≤ 1 := (abs_re_le_norm _).trans_eq (by
      rw [holonomy, (isImaginaryPath_along hA hx).norm_transport])
    refine mul_le_mul_of_nonneg_right (abs_le.2 ?_) (abs_nonneg _)
    constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  · simp [L.weight_eq_zero hx]

variable [T2Space N] [Finite G] (hN : IsFramedNeck I e q d d' up low) {hκ : IsLoopProfile κ}

namespace IsFramedNeck

/-- The value of the function of one family of loops. -/
theorem function_layer (hA : IsConnection I q A) (h : IsNeckFrame he q d d' up low A s g g')
    (k : Fin 2) : ((hN.layer he hκ k).sliceTerm hN.isTwist).function A =
      (loopSign s k - 1) * ∫ x, (hN.layer he hκ k).weight x ∂frameVolume e := by
  have h1 := LoopLayer.speed_mul_function_sliceTerm (L := hN.layer he hκ k) hN.isTwist hA
  have h2 : (hN.layer he hκ k).speed = 1 := rfl
  rw [h2, one_mul] at h1
  rw [h1, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ (hN.layer he hκ k).region
  · simp [hN.holonomy_eq_loopSign_of_mem hA h hx, mul_comm]
  · simp [LoopLayer.weight_eq_zero _ hx]

/-- **The value of the function** at a critical point. -/
theorem function_eq (hA : IsConnection I q A) (h : IsNeckFrame he q d d' up low A s g g') :
    (hN.term he hκ).function A =
      ∑ k, (loopSign s k - 1) * ∫ x, (hN.layer he hκ k).weight x ∂frameVolume e := by
  rw [Fin.sum_univ_two, ← hN.function_layer hA h, ← hN.function_layer hA h]
  exact SliceTerm.add_function _ _ hA

/-- The value if both families have the same total weight. -/
theorem function_eq_card (hA : IsConnection I q A) (h : IsNeckFrame he q d d' up low A s g g')
    {w : ℝ} (hw : ∀ k, ∫ x, (hN.layer he hκ k).weight x ∂frameVolume e = w) :
    (hN.term he hκ).function A = -(2 * w * Finset.card {k : Fin 2 | s (![1, 0] k) = -1}) := by
  have h1 : ∀ k, (loopSign s k - 1) * w = -(2 * w) * if s (![1, 0] k) = -1 then 1 else 0 :=
    fun k => by
      rcases Int.units_eq_one_or (s (![1, 0] k)) with h | h <;> simp [loopSign, h]
      ring
  rw [hN.function_eq hA h]
  simp only [hw, h1]
  rw [← Finset.mul_sum, Finset.sum_boole, neg_mul]

theorem abs_function_layer_le (hA : IsConnection I q A) (k : Fin 2) :
    |((hN.layer he hκ k).sliceTerm hN.isTwist).function A| ≤
      2 * ∫ x, |(hN.layer he hκ k).weight x| ∂frameVolume e := by
  have h1 := (hN.layer he hκ k).abs_speed_mul_function_le hN.isTwist hA
  have h2 : (hN.layer he hκ k).speed = 1 := rfl
  rwa [h2, one_mul] at h1

/-- The function is bounded. -/
theorem abs_function_le (hA : IsConnection I q A) : |(hN.term he hκ).function A| ≤
    2 * ∑ k, ∫ x, |(hN.layer he hκ k).weight x| ∂frameVolume e := by
  rw [Fin.sum_univ_two, mul_add]
  exact (congrArg abs (SliceTerm.add_function _ _ hA)).trans_le ((abs_add_le _ _).trans
    (add_le_add (hN.abs_function_layer_le hA 0) (hN.abs_function_layer_le hA 1)))

/-- The total weights of the families are positive. -/
theorem integral_weight_pos (h0 : ∀ k t r, 0 ≤ κ k t r) (hκ' : IsSmallProfile κ) (k : Fin 2) :
    0 < ∫ x, (hN.layer he hκ k).weight x ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨t, r, htr⟩ : ∃ t r, κ k t r ≠ 0 := by
    by_contra! h1
    have h2 := (hκ' k).1
    simp [loopWeight, h1] at h2
  have hx : ((t, ⟨r, r⟩) : ℝ × ℂ) ∈ loopPart k := by
    by_contra h1
    refine htr ?_
    have h2 := profileWeight_eq_zero hκ h1
    fin_cases k <;> exact h2
  have h1 : (hN.layer he hκ k).weight (up (t, ⟨r, r⟩)) = κ k t r := by
    rw [hN.weight_up (widePlane_subset (loopPart_subset hx))]
    fin_cases k <;> rfl
  have hc := (hN.layer he hκ k).contMDiff_weight.continuous
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (hN.weight_nonneg h0 k) (h1.trans_ne htr)

theorem integral_weight_neg (h0 : ∀ k t r, κ k t r ≤ 0) (hκ' : IsSmallProfile κ) (k : Fin 2) :
    ∫ x, (hN.layer he hκ k).weight x ∂frameVolume e < 0 := by
  have h1 := hN.integral_weight_pos (he := he) (hκ := hκ.const_mul (-1))
    (fun k t r => by simpa using h0 k t r) (hκ'.const_mul fun k => by simp) k
  simp only [hN.weight_const_mul (hκ := hκ), integral_const_mul] at h1
  simpa using h1

/-- **A profile for which both families of loops have the same total weight.** -/
theorem exists_isLoopProfile (he : IsLocalFrameOn I E ∞ e univ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ, ∃ hκ : IsLoopProfile κ, IsSmallProfile κ ∧ (∀ k t r, κ k t r ∈ Icc (-ε) 0) ∧
      ∃ w ∈ Ico (-ε) 0, ∀ k, ∫ x, (hN.layer he hκ k).weight x ∂frameVolume e = w := by
  obtain ⟨κ, hκ, hκ', hκ0⟩ := PropertyP.exists_isLoopProfile
  have hW := hN.integral_weight_neg (he := he) (hκ := hκ) (fun k t r => (hκ0 k t r).2) hκ'
  set W : Fin 2 → ℝ := fun k => ∫ x, (hN.layer he hκ k).weight x ∂frameVolume e
  obtain ⟨δ, hδ, h1⟩ := exists_pos_mul_lt (lt_min one_pos hε) (-W 0 - W 1 + W 0 * W 1)
  have hWW : 0 < W 0 * W 1 := mul_pos_of_neg_of_neg (hW 0) (hW 1)
  have hc : ∀ k, -W (k + 1) * δ ∈ Ioc 0 (min 1 ε) := fun k => by
    refine ⟨mul_pos (neg_pos.2 (hW _)) hδ, le_trans ?_ h1.le⟩
    refine mul_le_mul_of_nonneg_right ?_ hδ.le
    have h2 : W (k + 1) = W 0 ∨ W (k + 1) = W 1 := by
      fin_cases k
      exacts [Or.inr rfl, Or.inl rfl]
    rcases h2 with h2 | h2 <;> rw [h2] <;> linarith [hW 0, hW 1]
  refine ⟨_, hκ.const_mul fun k => -W (k + 1) * δ, hκ'.const_mul_of_abs_le_one
    (fun k => (hc k).1.ne') (fun k => ?_), fun k t r => ⟨?_, ?_⟩, -(W 0 * W 1 * δ), ⟨?_, ?_⟩,
      fun k => ?_⟩
  · rw [abs_of_pos (hc k).1]
    exact (hc k).2.trans (min_le_left _ _)
  · nlinarith [(hc k).1, (hc k).2.trans (min_le_right _ _), (hκ0 k t r).1, (hκ0 k t r).2]
  · exact mul_nonpos_of_nonneg_of_nonpos (hc k).1.le (hκ0 k t r).2
  · refine neg_le_neg (le_trans ?_ (h1.le.trans (min_le_right _ _)))
    exact mul_le_mul_of_nonneg_right (by linarith [hW 0, hW 1]) hδ.le
  · exact neg_neg_of_pos (mul_pos hWW hδ)
  · simp only [hN.weight_const_mul (hκ := hκ), integral_const_mul]
    show -W (k + 1) * δ * W k = -(W 0 * W 1 * δ)
    have h2 : W (k + 1) * W k = W 0 * W 1 := by
      fin_cases k
      exacts [mul_comm _ _, rfl]
    linear_combination -δ * h2

end IsFramedNeck

end FurtherProofs.PropertyP
