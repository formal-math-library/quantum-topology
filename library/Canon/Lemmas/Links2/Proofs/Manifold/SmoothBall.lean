import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Criterion.Coordinates
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Orientation
import Canon.Lemmas.Links2.SmoothBall.Criterion

/-!
# Smooth closed balls in space

The proofs on diffeomorphisms of the 3-sphere call a subset of `ℂ × ℝ` a ball when it is the image
of the closed unit ball under an orientation-preserving diffeomorphism of the whole space.  In the
coordinates of `ℝ³` these are the smoothly embedded closed balls of dimension three, the official
`Published2.SmoothBall.IsSmoothBall`: every smooth embedding of the closed unit ball extends to a
diffeomorphism of the space, and the reflection in the origin keeps the unit ball.

## Main results

* `Published2.Links.SmoothBall.isBall_iff`: the two notions agree.
-/

open Set Metric HandleCalculus.Gamma4
open scoped Manifold ContDiff

namespace Published2.Links.SmoothBall

/-- The reflection of `ℂ × ℝ` in the origin. -/
noncomputable def reflection : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
  (ContinuousLinearEquiv.neg ℝ (M := ℂ × ℝ)).toDiffeomorph

/-- The reflection in the origin reverses the orientation. -/
theorem det_fderiv_reflection (x : ℂ × ℝ) :
    LinearMap.det ((fderiv ℝ reflection x : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ) = -1 := by
  have h : fderiv ℝ reflection x = (ContinuousLinearEquiv.neg ℝ (M := ℂ × ℝ) :
      (ℂ × ℝ) →L[ℝ] ℂ × ℝ) := (ContinuousLinearEquiv.neg ℝ (M := ℂ × ℝ)).fderiv
  have h' : (((ContinuousLinearEquiv.neg ℝ (M := ℂ × ℝ) : (ℂ × ℝ) →L[ℝ] ℂ × ℝ)) :
      (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ) = (-1 : ℝ) • LinearMap.id := by
    ext <;> simp
  rw [h, h', LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_prod,
    Complex.finrank_real_complex, Module.finrank_self]
  norm_num

/-- The reflection in the origin keeps the unit ball. -/
theorem image_reflection : reflection '' unitBall = unitBall := by
  have h : ∀ p ∈ unitBall, reflection p ∈ unitBall := fun p hp => by
    show ‖-p.1‖ ^ 2 + (-p.2) ^ 2 ≤ 1
    rw [norm_neg, neg_sq]
    exact hp
  exact subset_antisymm (image_subset_iff.2 h) fun p hp =>
    ⟨reflection p, h p hp, neg_neg p⟩

/-- A diffeomorphism of `ℂ × ℝ` preserves the orientation, or it does so after the reflection in the
origin. -/
theorem isPositive_or (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) :
    IsPositive φ ∨ IsPositive (reflection.trans φ) := by
  have hc : Continuous fun x => LinearMap.det ((fderiv ℝ φ x : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) :
      (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ) :=
    ContinuousLinearMap.continuous_det.comp (φ.contDiff.continuous_fderiv (by simp))
  rcases lt_or_gt_of_ne (det_fderiv_ne_zero φ 0) with h | h
  · refine Or.inr fun x => ?_
    rw [det_fderiv_trans, det_fderiv_reflection, mul_neg_one, neg_pos]
    refine lt_of_not_ge fun hx => ?_
    obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨0, h.le⟩ ⟨_, hx⟩
    exact det_fderiv_ne_zero φ y hy
  · refine Or.inl fun x => lt_of_not_ge fun hx => ?_
    obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨x, hx⟩ ⟨0, h.le⟩
    exact det_fderiv_ne_zero φ y hy

/-- A subset of space is an official smooth closed ball of dimension three exactly when it is a ball
in the sense of the proofs in the coordinates `(x + i y, z)`, for every subset. -/
theorem isBall_iff (B : Set (EuclideanSpace ℝ (Fin 3))) :
    IsBall (spaceCoord '' B) ↔ SmoothBall.IsSmoothBall (𝓡 3) 3 B := by
  rw [SmoothBall.isSmoothBall_iff_exists_diffeomorph]
  constructor
  · rintro ⟨φ, -, hφ⟩
    refine ⟨pullCoord φ, ?_⟩
    show (fun x => spaceCoord.symm (φ (spaceCoord x))) '' _ = _
    rw [← image_image (fun p => spaceCoord.symm (φ p)) spaceCoord, image_spaceCoord_closedBall,
      ← image_image spaceCoord.symm φ, hφ, image_image]
    simp only [ContinuousLinearEquiv.symm_apply_apply, image_id']
  · rintro ⟨K, rfl⟩
    have h : pushCoord K '' unitBall = spaceCoord '' (K '' closedBall 0 1) := by
      show (fun p => spaceCoord (K (spaceCoord.symm p))) '' _ = _
      rw [← image_spaceCoord_closedBall, image_image, image_image]
      simp only [ContinuousLinearEquiv.symm_apply_apply]
    rcases isPositive_or (pushCoord K) with hK | hK
    · exact ⟨_, hK, h⟩
    · refine ⟨_, hK, ?_⟩
      rw [Diffeomorph.coe_trans, image_comp, image_reflection, h]

end Published2.Links.SmoothBall
