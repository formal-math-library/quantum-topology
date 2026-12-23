/-
The levels of flat connections on tori with half translations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.FlatTori
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignFlow

/-!
# Levels on tori with half translations

Let a closed framed three-manifold consist of tori on which the group of the changes of two signs
acts by half translations.  The flat connections on it are trivial as connections of rotations, so
the operators on the slices have no kernel there, and all flat connections have the same level.

## Main results

* `FurtherProofs.PropertyP.IsHalfTorusUnion.exists_isTrivialisation`
* `FurtherProofs.PropertyP.IsHalfTorusUnion.hasNoKernel`
* `FurtherProofs.PropertyP.IsHalfTorusUnion.level_eq`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP.IsHalfTorusUnion

open FarTopology.InstantonClosed
open InstantonFloer.Closed (OrientedFrame)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] {κ : Type*} {p : κ → (Fin 3 → ℝ) → N}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {A : Fin 3 → N → ℍ[ℝ]}

/-- **Trivialisations** of the connections with turns. -/
theorem exists_isTrivialisation (h : IsHalfTorusUnion p f) {σ : κ → ℤˣ}
    {u : κ → (Fin 3 → ℝ) → ℍ[ℝ]} (hu : ∀ k, IsSignedTurn (σ k) (u k)) (hA : IsTurned p u A) :
    ∃ T, IsTrivialisation (𝓡 3) f pairTwist A univ T := by
  obtain ⟨T, hT⟩ := h.exists_comp_eq (F := fun k x =>
    ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (u k x) (u k x)⁻¹) fun k i x => by
      obtain ⟨τ, -, hτ⟩ := (hu k).exists_add_single_eq i
      rw [hτ]
      rcases Int.units_eq_one_or τ with h | h <;> simp [h]
  have hTv : ∀ k x v, T (p k x) v = u k x * v * (u k x)⁻¹ := fun k x v => by
    rw [hT, ContinuousLinearMap.mulLeftRight_apply]
  have hTs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ T := h.contMDiff fun k => by
    simp only [hT]
    exact ((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]).contDiff.comp (hu k).contDiff).clm_apply
      (hu k).inv.contDiff
  refine ⟨T, hTs.contMDiffOn, fun y _ => ?_, fun g y _ v => ?_, fun i y _ v => ?_⟩
  · obtain ⟨k, x, rfl⟩ := h.exists_eq y
    exact ⟨u k x, (hu k).norm_eq_one x, hTv k x⟩
  · obtain ⟨k, x, rfl⟩ := h.exists_eq y
    have h0 := pairTwist_ne_zero g
    rw [h.smul_eq, hTv, hTv, (hu k).add_halfShift_eq]
    simp [mul_assoc, h0]
  · obtain ⟨k, x, rfl⟩ := h.exists_eq y
    have h0 := (hu k).ne_zero x
    have hd := (hu k).contDiff.differentiable (by simp) x
    have h1 : HasFDerivAt (fun x => u k x * v * (u k x)⁻¹) _ x := (hd.hasFDerivAt.mul_const' v).mul'
      ((hu k).inv.contDiff.differentiable (by simp) x).hasFDerivAt
    rw [h.frameDeriv_eq (hTs.clm_apply contMDiff_const)]
    simp only [hTv]
    rw [h1.fderiv]
    show u k x * v * fderiv ℝ (fun x => (u k x)⁻¹) x (Pi.single i 1) +
      fderiv ℝ (u k) x (Pi.single i 1) * v * (u k x)⁻¹ = _
    rw [fderiv_inv_apply hd h0, hA, Ring.lie_def]
    simp only [mul_sub, sub_mul, mul_assoc, mul_inv_cancel_left₀ h0, mul_neg]
    abel

variable [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o} {ht : IsTwist e.toFun pairTwist}

/-- **The operators on the slices have no kernel** at flat connections. -/
theorem hasNoKernel (h : IsHalfTorusUnion p e.toFun) (hA : IsConnection (𝓡 3) pairTwist A)
    (hF : ∀ i j y, curvature e.isFrame A i j y = 0) :
    (0 : SliceTerm e.isFrame pairTwist).HasNoKernel ht hA := by
  obtain ⟨σ, u, hu, huA⟩ := h.exists_isTurned_of_curvature_eq_zero e.isFrame hA hF
  exact SliceTerm.injective_of_isRegular (P := InstantonFloer.Closed.loopFreeFamily e) (π := 0)
    ht hA (fun b hb => SliceTerm.gradientDeriv_eq (fun A _ => gradient_loopFreeFamily 0 A) hA hb)
    (h.isRegular e.isFrame hu huA hA)

/-- **All flat connections have the same level.** -/
theorem level_eq (h : IsHalfTorusUnion p e.toFun) (hA : IsConnection (𝓡 3) pairTwist A)
    (hF : ∀ i j y, curvature e.isFrame A i j y = 0)
    {K : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume e.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume e.toFun))}
    (hK : K ∈ symmOps _) :
    (0 : SliceTerm e.isFrame pairTwist).level ht K hA =
      boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms e.isFrame)
        (sliceOperator ht e.isFrame) K 0 := by
  obtain ⟨σ, u, hu, huA⟩ := h.exists_isTurned_of_curvature_eq_zero e.isFrame hA hF
  obtain ⟨T, hT⟩ := h.exists_isTrivialisation hu huA
  refine SliceTerm.level_eq_boundedFlow ht hT hA hK zero_mem_symmOps fun {U} _ => ?_
  rw [← SliceTerm.eq_operator (S := 0) (K := 0) ht hA fun w => ?_]
  · exact ContinuousLinearMap.ext fun v => (map_zero U.symm).symm
  · filter_upwards [Lp.coeFn_zero FormSpace 2 (frameVolume e.toFun)] with x hx
    exact hx.trans (selfDualForm_zero x).symm

end FurtherProofs.PropertyP.IsHalfTorusUnion
