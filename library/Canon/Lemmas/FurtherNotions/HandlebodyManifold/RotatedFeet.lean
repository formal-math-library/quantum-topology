/-
Linear isometries applied to the feet of a 1-handle.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.OneHandleRegion

/-!
# Rotated feet of a 1-handle

A linear isometry of space acts on the half-space behind it.  It commutes with the inversion, so a
1-handle that is attached along two half-balls is also attached along the rotated ones.

## Main results

* `FurtherNotions.RelativeHandlebody.IsOneHandleAttachment.comp_thicken`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

section Rotation

variable (A : Space ≃ₗᵢ[ℝ] Space) (v : EuclideanHalfSpace 4)

/-- A linear isometry of space preserves the norm in the half-space. -/
theorem norm_thicken_linearIsometryEquiv : ‖(thicken A v).1‖ = ‖v.1‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_split, norm_sq_eq_split v.1]
  refine congrArg₂ (fun a b : ℝ => a ^ 2 + b ^ 2) (thicken_apply_zero A v) ?_
  exact (congrArg norm (face_thicken A v)).trans (A.norm_map _)

/-- A linear isometry of space commutes with the inversion of the half-space. -/
theorem halfInvert_thicken_linearIsometryEquiv :
    halfInvert (thicken A v) = thicken A (halfInvert v) := by
  refine ext_face ?_ ?_
  · rw [face_halfInvert, face_thicken, face_thicken, face_halfInvert, map_smul,
      norm_thicken_linearIsometryEquiv]
  · rw [val_halfInvert, thicken_apply_zero, val_halfInvert, norm_thicken_linearIsometryEquiv]
    exact congrArg ((‖v.1‖ ^ 2)⁻¹ * ·) (thicken_apply_zero A v)

/-- The inverse rotation of the half-space undoes the rotation. -/
@[simp] theorem thicken_symm_thicken : thicken A.symm (thicken A v) = v :=
  ext_face (by simp) (by simp)

/-- The rotation of the half-space undoes the inverse rotation. -/
@[simp] theorem thicken_thicken_symm : thicken A (thicken A.symm v) = v :=
  ext_face (by simp) (by simp)

end Rotation

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {B' : Type*} [TopologicalSpace B'] [ChartedSpace (EuclideanHalfSpace 4) B']
  {β : Bool → EuclideanHalfSpace 4 → B} {g : B → B'}

omit [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B] in
/-- Rotated feet have the same cores. -/
theorem footCores_comp_thicken (A : Space ≃ₗᵢ[ℝ] Space) :
    footCores (fun b => β b ∘ thicken A) = footCores β := by
  ext x
  constructor
  · rintro ⟨b, v, hv, e⟩
    exact ⟨b, _, (norm_thicken_linearIsometryEquiv A v).trans_le hv, e⟩
  · rintro ⟨b, v, hv, e⟩
    exact ⟨b, _, (norm_thicken_linearIsometryEquiv A.symm v).trans_le hv, by simpa using e⟩

/-- A 1-handle is also attached along its rotated feet. -/
theorem IsOneHandleAttachment.comp_thicken (h : IsOneHandleAttachment β g)
    (A : Space ≃ₗᵢ[ℝ] Space) : IsOneHandleAttachment (fun b => β b ∘ thicken A) g where
  foot_isLocalDiffeomorphAt b v hv := by
    have hA : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (thicken A) v :=
      isLocalDiffeomorphAt_thicken (A.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _)
    exact hA.comp _ _ (h.foot_isLocalDiffeomorphAt b _
      ((norm_thicken_linearIsometryEquiv A v).trans_le hv))
  foot_injective b c v w hv hw e := by
    obtain ⟨rfl, e'⟩ := h.foot_injective b c _ _
      ((norm_thicken_linearIsometryEquiv A v).trans_le hv)
      ((norm_thicken_linearIsometryEquiv A w).trans_le hw) e
    exact ⟨rfl, by simpa using congrArg (thicken A.symm) e'⟩
  isLocalDiffeomorphAt := by
    rw [footCores_comp_thicken]
    exact h.isLocalDiffeomorphAt
  eq_iff := by
    rw [footCores_comp_thicken]
    intro x hx y hy
    rw [h.eq_iff x hx y hy]
    refine or_congr_right (exists_congr fun b => ⟨?_, ?_⟩)
    · rintro ⟨v, hv, rfl, rfl⟩
      refine ⟨thicken A.symm v, ?_, by simp, ?_⟩
      · rwa [halfShell, mem_ofPred_eq, norm_thicken_linearIsometryEquiv]
      · rw [halfInvert_thicken_linearIsometryEquiv, comp_apply, thicken_thicken_symm]
    · rintro ⟨v, hv, rfl, rfl⟩
      refine ⟨thicken A v, ?_, rfl, ?_⟩
      · rwa [halfShell, mem_ofPred_eq, norm_thicken_linearIsometryEquiv]
      · rw [halfInvert_thicken_linearIsometryEquiv, comp_apply]
  exists_eq := by
    rw [footCores_comp_thicken]
    exact h.exists_eq

end FurtherNotions.RelativeHandlebody

end
