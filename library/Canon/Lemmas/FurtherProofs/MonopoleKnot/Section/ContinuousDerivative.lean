/-
The derivatives of equivariant functions are continuous in the norm of `L²`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Trace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Equivariant

/-!
# Continuous derivatives of equivariant functions

An equivariant function of the pairs on a slice is smooth in the norm of `L²`.  So its derivative at
a smooth pair extends to a continuous map of all square integrable variations.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsDerivAt D f x Λ`: the derivative of `f` at `x` is `Λ`.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsEquivariantFunction.exists_isDerivAt`: it exists.
-/

open scoped RealInnerProductSpace
open MeasureTheory UniformSpace MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable (D : SliceDatum)

/-- The continuous map `Λ` is the derivative of the function `f` of pairs at `x`. -/
def IsDerivAt (f : MonopoleFloer.Field D.Slice → ℂ) (x : MonopoleFloer.Field D.Slice)
    (Λ : Completion (SmoothSection D.pairs) →L[ℝ] ℂ) : Prop :=
  ∀ v : FrameFields D.isLocalFrameOn SpinorPair,
    Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs)) =
      deriv (fun s : ℝ => f (x + s • (extendedSection.symm ⇑v).2)) 0

/-- The variation of pairs of a triple, as a section. -/
private def variation : FrameFields D.isLocalFrameOn SpinorPair →ₗ[ℝ] SmoothSection D.pairs where
  toFun v := .mk D.pairs (D.toSection (0, (extendedSection.symm v).2))
    (D.isSmooth_toSection ⟨contMDiff_const, (isSmoothExtended_symm v.contMDiff).2⟩)
  map_add' v w := DFunLike.ext _ _ fun y => by
    refine Eq.trans (congrArg (fun w => D.toSection w y) ?_) (congrFun (D.toSection_add
      (0, (extendedSection.symm v).2) (0, (extendedSection.symm w).2)) y)
    rw [FrameFields.coe_add, map_add]
    exact Prod.ext (add_zero 0).symm rfl
  map_smul' c v := DFunLike.ext _ _ fun y => by
    refine Eq.trans (congrArg (fun w => D.toSection w y) ?_)
      (congrFun (D.toSection_smul c (0, (extendedSection.symm v).2)) y)
    rw [FrameFields.coe_smul, map_smul]
    exact Prod.ext (smul_zero c).symm rfl

private theorem norm_variation_le (v : FrameFields D.isLocalFrameOn SpinorPair) :
    ‖D.variation v‖ ≤ ‖v‖ := by
  have h1 (y : D.Slice) : ⟪D.variation v y, D.variation v y⟫ ≤ ⟪v y, v y⟫ := by
    have h2 := inner_extendedSection (extendedSection.symm v) (extendedSection.symm v) y
    have h3 := inner_extendedSection (0, (extendedSection.symm v).2)
      (0, (extendedSection.symm v).2) y
    rw [LinearEquiv.apply_symm_apply] at h2
    refine (real_inner_self_eq_norm_sq _).trans_le
      ((congrArg (· ^ 2) (D.norm_toSection (0, (extendedSection.symm v).2) y)).trans_le ?_)
    rw [← real_inner_self_eq_norm_sq, h2, h3]
    simpa using mul_self_nonneg ((extendedSection.symm v).1 y)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, SmoothSection.inner_def,
    FrameFields.inner_def]
  exact integral_mono_of_nonneg (ae_of_all _ fun y => real_inner_self_nonneg)
    (integrable_frameVolume D.isLocalFrameOn (v.contMDiff.continuous.inner v.contMDiff.continuous))
    (ae_of_all _ h1)

variable {D}

/-- **The derivative of an equivariant function** is continuous. -/
theorem IsEquivariantFunction.exists_isDerivAt {χ : (D.Slice → ℂ) → ℂ}
    {f : MonopoleFloer.Field D.Slice → ℂ} (hf : D.IsEquivariantFunction χ f)
    {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) : ∃ Λ, D.IsDerivAt f x Λ := by
  obtain ⟨c, hc, hfc⟩ := hf.exists_contDiff
  set w : Lp SlicePair 2 D.metric.volume := SmoothSection.toLp D.pairs
    (.mk _ (D.toSection (0, x)) (D.isSmooth_toSection ⟨contMDiff_const, hx⟩)) with hw
  set φ : FrameFields D.isLocalFrameOn SpinorPair →ₗ[ℝ] ℂ := (fderiv ℝ c w).toLinearMap ∘ₗ
    (SmoothSection.toLp D.pairs).toLinearMap ∘ₗ D.variation
  refine ⟨(φ ∘ₗ D.sectionEquiv.symm.toLinearEquiv.toLinearMap).extendOfNorm
    Completion.toComplₗᵢ.toLinearMap, fun v => (LinearMap.extendOfNorm_eq Completion.denseRange_coe
      ⟨‖fderiv ℝ c w‖, fun s => ?_⟩ (D.sectionEquiv v)).trans ?_⟩
  · refine ((fderiv ℝ c w).le_opNorm (SmoothSection.toLp D.pairs
      (D.variation (D.sectionEquiv.symm s)))).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [LinearIsometry.norm_map]
    refine (D.norm_variation_le _).trans_eq ?_
    rw [LinearIsometryEquiv.norm_map]
    exact (Completion.norm_coe _).symm
  · have h1 : HasDerivAt (fun s : ℝ => w + s • SmoothSection.toLp D.pairs (D.variation v))
        (SmoothSection.toLp D.pairs (D.variation v)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add w
    have h2 : HasDerivAt (fun s : ℝ => f (x + s • (extendedSection.symm ⇑v).2)) (φ v) 0 := by
      refine (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ((hc.differentiable (by norm_num)) w
        ).hasFDerivAt h1 (by simp)).congr_of_eventuallyEq (.of_forall fun s => ?_)
      refine hfc _ (isSmoothField_add_smul hx (isSmoothExtended_symm v.contMDiff).2 s) _ ?_
      show ⇑(w + s • SmoothSection.toLp D.pairs (D.variation v)) =ᵐ[_] _
      rw [hw, ← map_smul, ← map_add, show ((0, x + s • (extendedSection.symm ⇑v).2) :
        Extended D.Slice) = (0, x) + s • (0, (extendedSection.symm ⇑v).2) from
          Prod.ext (by simp) rfl, toSection_add, toSection_smul]
      exact SmoothSection.coeFn_toLp _
    exact (congrArg φ (D.sectionEquiv.symm_apply_apply v)).trans h2.deriv.symm

end FurtherProofs.MonopoleKnot.SliceDatum
