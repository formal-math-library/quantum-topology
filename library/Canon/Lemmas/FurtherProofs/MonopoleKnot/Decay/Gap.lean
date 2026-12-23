/-
Near a pair where the functional is Morse the derivative of the gradient has a gap.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel

/-!
# The gap near a stationary pair

The extended Hessian is a fixed operator of first order plus an operator which is bounded in square
mean and depends continuously on the pair.  Where the functional is Morse it is bounded below on the
variations orthogonal to the gauge orbit, so near such a pair the derivative of the gradient is
bounded below on these variations.

## Main results

* `FurtherProofs.MonopoleKnot.exists_norm_sliceOperator_sub_le`: the extended Hessian near a pair.
* `FurtherProofs.MonopoleKnot.IsMorseAt.exists_gap_near`: the gap.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed (FrameFields meanNorm meanNorm_le_mul)
open SeibergWitten (direction contMDiff_direction linearizationCross linearizationSymbol)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x : MonopoleFloer.Field Y} [CompactSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

set_option maxSynthPendingDepth 3 in
/-- The terms of order zero at two pairs differ by a multiple of the distance of the pairs. -/
theorem exists_norm_sliceTerm_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y : MonopoleFloer.Field Y) (p : Y)
    {r : ℝ}, ‖(y - x).1 p‖ ≤ r → ‖(y - x).2 p‖ ≤ r →
      ‖sliceTerm u y he p - sliceTerm u x he p‖ ≤ C * r := by
  have hc : Continuous fun p => linearizationCross (direction he u p) :=
    (SeibergWitten.contMDiff_linearizationCross_direction he ⟨hu, hu0⟩).continuous
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨‖tripleValue‖ * (|K| * 2 * ‖valueTriple‖), by positivity, fun x y p r h1 h2 => ?_⟩
  have hr : 0 ≤ r := (norm_nonneg _).trans h1
  have h3 : ∀ z v, sliceTerm u z he p v = tripleValue (linearizationSymbol he u p 0 0
      (valueTriple v, 0) + linearizationCross (direction he u p) ((2 : ℝ) • z.2 p, z.1 p)
        (valueTriple v)) := fun z v =>
    congrArg tripleValue (SeibergWitten.linearizationSymbol_eq_add_cross he u p _ _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h4 : (sliceTerm u y he p - sliceTerm u x he p) v = tripleValue (linearizationCross
      (direction he u p) ((2 : ℝ) • (y - x).2 p, (y - x).1 p) (valueTriple v)) := by
    have h5 : (((2 : ℝ) • (y - x).2 p, (y - x).1 p) : ℍ[ℝ] × (Fin 3 → ℝ)) =
        ((2 : ℝ) • y.2 p, y.1 p) - ((2 : ℝ) • x.2 p, x.1 p) :=
      Prod.ext (smul_sub _ _ _) rfl
    rw [h5, map_sub, _root_.sub_apply, _root_.sub_apply, map_sub, h3, h3, map_add, map_add,
      add_sub_add_left_eq_sub]
  have h5 : ‖(((2 : ℝ) • (y - x).2 p, (y - x).1 p) : ℍ[ℝ] × (Fin 3 → ℝ))‖ ≤ 2 * r := by
    refine max_le ?_ (h1.trans (by linarith))
    rw [norm_smul, Real.norm_ofNat]
    linarith
  rw [h4]
  calc _ ≤ ‖tripleValue‖ * (|K| * (2 * r) * (‖valueTriple‖ * ‖v‖)) :=
        tripleValue.le_opNorm_of_le (ContinuousLinearMap.le_of_opNorm₂_le_of_le _
          ((hK p (mem_univ p)).trans (le_abs_self K)) h5 (valueTriple.le_opNorm v))
    _ = _ := by ring

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] (hq : IsTame he u q)

include hq

/-- **The extended Hessian near a pair** differs little from that at the pair, in square mean. -/
theorem exists_norm_sliceOperator_sub_le [ConnectedSpace Y] (hx : IsSmoothField x) {η : ℝ}
    (hη : 0 < η) : ∃ ε > 0, ∀ (y : MonopoleFloer.Field Y) (hy : IsSmoothField y),
      fieldNorm e 2 (y - x) ≤ ε → ∀ v : FrameFields he SpinorPair,
        ‖sliceOperator (contMDiff_direction he u hu hu0) hq.smooth hy v -
          sliceOperator (contMDiff_direction he u hu hu0) hq.smooth hx v‖ ≤ η * ‖v‖ := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨C, hC, h1⟩ := exists_norm_sliceTerm_sub_le (he := he) hu hu0
  obtain ⟨K, hK, h2⟩ := exists_norm_le_fieldNorm he
  obtain ⟨A, hA⟩ := exists_jetNorm_extendedSection_le he 0
  obtain ⟨B, hB⟩ := exists_fieldNorm_symm_le he 0
  obtain ⟨ε, hε, h3⟩ := exists_near_of_extendsContinuously he
    (hq.derivative_sobolev 2 le_rfl 0 (Nat.zero_le 2) 0) hx
    (show 0 < η / (2 * (|A| * |B| + 1)) by positivity)
  refine ⟨min ε (η / (2 * (C * K + 1))), lt_min hε (by positivity), fun y hy hyx v => ?_⟩
  have hxy : IsSmoothField (y - x) := ⟨hy.1.sub hx.1, hy.2.sub hx.2⟩
  have h4 : ‖sliceOperator (he := he) hn isSmoothMap_zero hy v -
      sliceOperator (he := he) hn isSmoothMap_zero hx v‖ ≤ η / 2 * ‖v‖ := by
    rw [FrameFields.norm_eq, FrameFields.norm_eq]
    refine meanNorm_le_mul he v.contMDiff.continuous (by positivity) fun p => ?_
    have h5 := h1 x y p (h2 _ hxy p).1 (h2 _ hxy p).2
    have h6 : C * (K * fieldNorm e 2 (y - x)) ≤ η / 2 := by
      have h7 := mul_le_mul_of_nonneg_left (hyx.trans (min_le_right _ _)) (mul_nonneg hC hK)
      refine (mul_assoc _ _ _).symm.trans_le (h7.trans ?_)
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [mul_nonneg hC hK]
    rw [FrameFields.coe_sub, coe_sliceOperator_zero hn hy, coe_sliceOperator_zero hn hx]
    refine le_of_eq_of_le ?_ ((sliceTerm u y he p - sliceTerm u x he p).le_of_opNorm_le
      (h5.trans h6) (v p))
    simp [FarTopology.InstantonClosed.systemApply]
  have h5 : ‖perturbationOperator (he := he) hq.smooth hy v -
      perturbationOperator (he := he) hq.smooth hx v‖ ≤ η / 2 * ‖v‖ := by
    have hv := (isSmoothExtended_symm v.contMDiff).2
    set w := (extendedSection.symm v).2 with hw
    have hD := isSmoothField_fieldDerivative hq.smooth hy hv
    have hD' := isSmoothField_fieldDerivative hq.smooth hx hv
    have h6 := h3 y hy (hyx.trans (min_le_left _ _)) ![w] fun i => by
      fin_cases i
      exact hv
    rw [pathNormNat_const, Fin.prod_univ_one] at h6
    replace h6 : _ ≤ _ * pathNormNat e 0 fun _ => w := h6
    rw [pathNormNat_const] at h6
    have h7 : ⇑(perturbationOperator (he := he) hq.smooth hy v -
        perturbationOperator (he := he) hq.smooth hx v) =
          extendedSection (0, fieldDerivative q ![w] y - fieldDerivative q ![w] x) := by
      have h8 : ((0 : Y → ℝ), fieldDerivative q ![w] y - fieldDerivative q ![w] x) =
          (0, fieldDerivative q ![w] y) - (0, fieldDerivative q ![w] x) :=
        Prod.ext (sub_zero _).symm rfl
      rw [h8, map_sub]
      rfl
    rw [FrameFields.norm_eq, FrameFields.norm_eq, h7]
    have h8 := hA (fieldDerivative q ![w] y - fieldDerivative q ![w] x)
      ⟨hD.1.sub hD'.1, hD.2.sub hD'.2⟩
    have h9 := hB _ v.contMDiff
    set m := meanNorm e ⇑v
    have hm : 0 ≤ m := ENNReal.toReal_nonneg
    have h10 : fieldNorm e 0 w ≤ |B| * m :=
      h9.trans (mul_le_mul_of_nonneg_right (le_abs_self B) hm)
    refine h8.trans (((mul_le_mul_of_nonneg_right (le_abs_self A) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left h10 (by positivity)))
        (abs_nonneg A))).trans ?_)
    have h11 : |A| * (η / (2 * (|A| * |B| + 1)) * (|B| * m)) =
        (|A| * |B|) / (|A| * |B| + 1) * (η / 2 * m) := by
      field_simp
    rw [h11]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  rw [sliceOperator_eq_add hn hq.smooth hy, sliceOperator_eq_add hn hq.smooth hx,
    LinearMap.add_apply, LinearMap.add_apply, add_sub_add_comm]
  exact (norm_add_le_of_le h4 h5).trans_eq (by ring)

/-- **The gap near a pair where the functional is Morse**: the derivative of the gradient is bounded
below on the variations orthogonal to the gauge orbit. -/
theorem IsMorseAt.exists_gap_near [PreconnectedSpace Y] (hx : IsMorseAt he u q x) :
    ∃ ε > 0, ∃ c > 0, ∀ y, IsSmoothField y → fieldNorm e 2 (y - x) ≤ ε →
      ∀ v, IsSmoothField v → orbitAdjoint he u y v = 0 →
        c * fieldInner e v v ≤ fieldInner e (fieldDerivative (gradient he u q) ![v] y)
          (fieldDerivative (gradient he u q) ![v] y) := by
  have hn := contMDiff_direction he u hu hu0
  cases isEmpty_or_nonempty Y
  · exact ⟨1, one_pos, 1, one_pos, fun y _ _ v _ _ => by
      simp [fieldInner, Measure.eq_zero_of_isEmpty (frameVolume e)]⟩
  have : ConnectedSpace Y := ⟨‹_›⟩
  obtain ⟨C, hC⟩ := exists_norm_le_sliceOperator (he := he) hu hu0 hq hx.smooth
  obtain ⟨ε, hε, h1⟩ := exists_norm_sliceOperator_sub_le hu hu0 hq hx.smooth (he := he)
    (show 0 < 1 / (2 * (|C| + 1)) by positivity)
  refine ⟨ε, hε, 1 / (2 * (|C| + 1)) ^ 2, by positivity, fun y hy hyx v hv hv0 => ?_⟩
  have hs : ∀ {w : MonopoleFloer.Field Y}, IsSmoothField w →
      ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (extendedSection (0, w)) := fun hw =>
    contMDiff_extendedSection ⟨contMDiff_const, hw⟩
  have h2 : ∀ {w : MonopoleFloer.Field Y} (hw : IsSmoothField w),
      ‖FrameFields.mk he (extendedSection (0, w)) (hs hw)‖ ^ 2 = fieldInner e w w := fun hw => by
    rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def]
    refine integral_congr_ae (ae_of_all _ fun y => (inner_extendedSection _ _ y).trans ?_)
    simp
  have hD := isSmoothField_fieldDerivative (isSmoothMap_gradient hn hq.smooth) hy hv
  have h3 : sliceOperator hn hq.smooth hy (.mk he (extendedSection (0, v)) (hs hv)) =
      .mk he (extendedSection (0, fieldDerivative (gradient he u q) ![v] y)) (hs hD) := by
    refine FrameFields.ext' ((coe_sliceOperator hn hq.smooth hy _).trans (congrArg _ ?_))
    rw [FrameFields.coe_mk, LinearEquiv.symm_apply_apply]
    refine Prod.ext hv0 ?_
    show fieldDerivative (gradient he u q) ![v] y + orbitDirection he u y 0 = _
    rw [orbitDirection_zero, add_zero]
  rw [← h2 hv, ← h2 hD, ← h3]
  set W := FrameFields.mk he (extendedSection (0, v)) (hs hv)
  have h4 := h1 y hy hyx W
  have h5 := (hC W fun z hz => hx.inner_extendedSection_eq_zero hu hu0 hq hz (hs hv)).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (lt_add_one _).le) (norm_nonneg _))
  have h6 := norm_sub_norm_le (sliceOperator (he := he) hn hq.smooth hx.smooth W)
    (sliceOperator hn hq.smooth hy W)
  rw [norm_sub_rev] at h6
  have h7 : ‖W‖ ≤ 2 * (|C| + 1) * ‖sliceOperator (he := he) hn hq.smooth hy W‖ := by
    have h8 := mul_le_mul_of_nonneg_left (h6.trans h4) (show 0 ≤ |C| + 1 by positivity)
    have h9 : (|C| + 1) * (1 / (2 * (|C| + 1)) * ‖W‖) = ‖W‖ / 2 := by field_simp
    rw [h9] at h8
    linarith
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h7 2

end FurtherProofs.MonopoleKnot
