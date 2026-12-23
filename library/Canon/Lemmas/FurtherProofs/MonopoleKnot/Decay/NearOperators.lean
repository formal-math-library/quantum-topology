/-
The extended Hessian at nearby pairs, with small perturbations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Gap

/-!
# Operators at nearby pairs

The unperturbed extended Hessian changes by a small bounded operator if the pair moves a little.  So
it does if a perturbation is added whose derivative is small in the mean.

## Main results

* `FurtherProofs.MonopoleKnot.exists_norm_sliceOperator_zero_sub_le`: the unperturbed operators at
  two pairs.
* `FurtherProofs.MonopoleKnot.norm_perturbationOperator_le`: small derivatives.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed
open SeibergWitten (direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- **The unperturbed extended Hessian at nearby pairs.** -/
theorem exists_norm_sliceOperator_zero_sub_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    ∃ C, 0 ≤ C ∧ ∀ {x x' : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hx' : IsSmoothField x')
      {δ : ℝ}, 0 ≤ δ → (∀ y, ‖x'.1 y - x.1 y‖ ≤ δ ∧ ‖x'.2 y - x.2 y‖ ≤ δ) →
        ∀ f, ‖sliceOperator hn isSmoothMap_zero hx' f - sliceOperator hn isSmoothMap_zero hx f‖ ≤
          C * δ * ‖f‖ := by
  obtain ⟨C, hC, h1⟩ := exists_norm_sliceTerm_sub_le (he := he) hu hu0
  refine ⟨C, hC, fun {x x'} hx hx' δ hδ h f => ?_⟩
  rw [FrameFields.norm_eq, FrameFields.norm_eq]
  refine meanNorm_le_mul he f.contMDiff.continuous (mul_nonneg hC hδ) fun y => ?_
  have h2 : (sliceOperator hn isSmoothMap_zero hx' f - sliceOperator hn isSmoothMap_zero hx f) y =
      (sliceTerm u x' he y - sliceTerm u x he y) (f y) := by
    rw [FrameFields.coe_sub, coe_sliceOperator_zero, coe_sliceOperator_zero]
    exact add_sub_add_left_eq_sub _ _ _
  rw [h2]
  exact ContinuousLinearMap.le_of_opNorm_le _ (h1 x x' y (h y).1 (h y).2) _

variable (he) in
include he in
/-- Bounds for maps of smooth pairs are not negative. -/
theorem nonneg_of_fieldNorm_le [Nonempty Y] {F : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {η : ℝ} (h : ∀ k, IsSmoothField k → fieldNorm e 0 (F k) ≤ η * fieldNorm e 0 k) : 0 ≤ η := by
  have h1 := h (0, fun _ => 1) ⟨contMDiff_const, contMDiff_const⟩
  refine nonneg_of_mul_nonneg_left ((Real.sqrt_nonneg _).trans h1)
    (lt_of_le_of_ne (Real.sqrt_nonneg _) fun h0 => ?_)
  have h2 := fieldNorm_zero_sq (e := e) (0, fun _ => 1)
  have h3 : fieldNorm e 0 ((0, fun _ => 1) : MonopoleFloer.Field Y) = 0 := h0.symm
  have := isOpenPosMeasure_frameVolume he
  have := isLocallyFiniteMeasure_frameVolume he
  have h4 : 0 < (frameVolume e).real (univ : Set Y) := ENNReal.toReal_pos
    (isOpen_univ.measure_ne_zero _ univ_nonempty) isCompact_univ.measure_lt_top.ne
  rw [h3] at h2
  exact h4.ne (by simpa using h2)

variable {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsSmoothMap q)
  {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) {η : ℝ}

/-- **Perturbations with a small derivative.** -/
theorem norm_perturbationOperator_le (hη : 0 ≤ η) (h : ∀ k, IsSmoothField k →
      fieldNorm e 0 (fieldDerivative q ![k] x) ≤ η * fieldNorm e 0 k)
    (f : FrameFields he SpinorPair) : ‖perturbationOperator hq hx f‖ ≤ 2 * η * ‖f‖ := by
  have hk := (isSmoothExtended_symm f.contMDiff).2
  have hd := isSmoothField_fieldDerivative hq hx hk
  have h1 : ‖perturbationOperator hq hx f‖ ≤
      fieldNorm e 0 (fieldDerivative q ![(extendedSection.symm ⇑f).2] x) := by
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def, sq]
    refine Eq.trans_le (integral_congr_ae (.of_forall fun y => ?_))
      ((le_abs_self _).trans (abs_fieldInner_le he hd hd))
    exact (inner_extendedSection _ _ y).trans (by simp)
  have h2 : fieldNorm e 0 (extendedSection.symm ⇑f).2 ≤ 2 * ‖f‖ := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
      ((fieldNorm_zero_sq_le_fieldInner he hk).trans ?_)
    rw [mul_pow, ← real_inner_self_eq_norm_sq, FrameFields.inner_def, show (2 : ℝ) ^ 2 = 4 by
      norm_num]
    refine mul_le_mul_of_nonneg_left (integral_mono (integrable_frameVolume he
      (continuous_fieldInner hk hk)) (FrameFields.integrable_inner f f) fun y => ?_) zero_le_four
    have h3 := inner_extendedSection (extendedSection.symm ⇑f) (extendedSection.symm ⇑f) y
    rw [LinearEquiv.apply_symm_apply] at h3
    exact (le_add_of_nonneg_left (mul_self_nonneg _)).trans_eq h3.symm
  linarith [mul_le_mul_of_nonneg_left h2 hη, h _ hk]

end FurtherProofs.MonopoleKnot
