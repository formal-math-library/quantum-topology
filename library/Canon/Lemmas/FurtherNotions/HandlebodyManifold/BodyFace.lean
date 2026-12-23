/-
The front boundary of the 1-handles as the boundary of their 4-manifold.
-/
import Canon.Lemmas.Manifold.HalfSpaceModelMap
import Canon.Lemmas.Manifold.LocalDiffeomorphFibres
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Body

/-!
# The boundary of the 4-manifold of the 1-handles

The region is the face of the half-space behind it, so the front boundary of the 1-handles lies in
the 4-manifold with these 1-handles.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Region.frontFace`: the inclusion of the front boundary.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.boundary_body`: its image is the boundary.
* `FurtherNotions.RelativeHandlebody.Region.injective_frontFace`,
  `FurtherNotions.RelativeHandlebody.Region.contMDiff_frontFace`,
  `FurtherNotions.RelativeHandlebody.Region.injective_mfderiv_frontFace`: it is an injective immersion.
-/

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A thickened map is the given map on the face. -/
theorem thicken_behind_zero (ψ : Space → Space) (v : Space) :
    thicken ψ (behind v 0) = behind (ψ v) 0 :=
  ext_face (by simp) (by simp)

namespace Region

variable (R : Region)

/-- The points outside the feet lie in the face of the points behind the region. -/
theorem behind_mem_back {p : Space} (hp : p ∈ R.outside) : behind p 0 ∈ R.back := by
  refine ⟨by simpa using hp.1, fun h => hp.2 ?_⟩
  obtain ⟨φ, hφ, b, x, hx, e⟩ : ∃ φ ∈ R.feet, ∃ b, ∃ x : EuclideanHalfSpace 4,
      ‖x.1‖ ≤ 1 / 2 ∧ thicken (φ b) x = behind p 0 := by simpa using h
  have h1 : φ b (face x) = p := by rw [← face_thicken (φ b), e, face_behind]
  simp only [mem_iUnion]
  exact ⟨φ, hφ, b, face x, face_mem_closedBall hx, h1⟩

variable {R} in
/-- Points of the region that are identified in the front boundary are identified in the
4-manifold. -/
theorem Rel.backRel {p q : Space} (h : R.Rel p q) : R.BackRel (behind p 0) (behind q 0) := by
  obtain rfl | ⟨φ, hφ, b, v, hv, rfl, rfl⟩ := h
  · exact Or.inl rfl
  · refine Or.inr ⟨φ, hφ, b, behind v 0, ?_, ?_, ?_⟩
    · rwa [halfShell, mem_ofPred_eq, norm_behind_zero]
    · rw [thicken_behind_zero]
    · rw [halfInvert_behind_zero, thicken_behind_zero]

/-- The inclusion of the front boundary in the 4-manifold. -/
def frontFace : R.Front → R.Body :=
  Quotient.map' (s₁ := R.setoid) (s₂ := R.backSetoid)
    (fun p => ⟨behind p 0, R.behind_mem_back p.2⟩) fun _ _ h => Rel.backRel h

/-- The inclusion on the points of the region. -/
theorem frontFace_toFront (p : R.outside) :
    R.frontFace (R.toFront p) = R.toBody ⟨behind p 0, R.behind_mem_back p.2⟩ :=
  rfl

/-- The inclusion of the front boundary is injective. -/
theorem injective_frontFace : Injective R.frontFace := by
  intro x y h
  obtain ⟨p, rfl⟩ := R.surjective_toFront x
  obtain ⟨q, rfl⟩ := R.surjective_toFront y
  rw [frontFace_toFront, frontFace_toFront, toBody_eq_toBody_iff] at h
  refine toFront_eq_toFront_iff.2 ?_
  obtain h | ⟨φ, hφ, b, v, hv, h1, h2⟩ := h
  · exact Or.inl (by simpa using congrArg face h)
  · have hv0 : v = behind (face v) 0 :=
      ext_face (by simp) (by simpa using (congrArg (fun x => x.1 0) h1).symm)
    rw [hv0] at hv h2
    rw [halfShell, mem_ofPred_eq, norm_behind_zero] at hv
    rw [halfInvert_behind_zero, thicken_behind_zero] at h2
    exact Or.inr ⟨φ, hφ, b, face v, hv, by simpa using congrArg face h1,
      by simpa using congrArg face h2⟩

/-- The points of the region as points behind it. -/
def faceBack (p : R.outside) : R.back :=
  ⟨behind p 0, R.behind_mem_back p.2⟩

/-- It is a smooth map. -/
theorem contMDiff_faceBack : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ R.faceBack := fun p => by
  have h : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ fun p : Space => behind p 0 :=
    isSmoothDomain_halfSpace.contMDiff_of_comp
      (split.symm.contDiff.comp ((contDiff_const (c := |(0 : ℝ)|)).prodMk contDiff_id)).contMDiff
  exact Manifold.contMDiffWithinAt_opens_iff.2 (h.comp contMDiff_subtype_val p)

/-- It is an immersion. -/
theorem injective_mfderiv_faceBack (p : R.outside) :
    Injective (mfderiv (𝓡 3) (𝓡∂ 4) R.faceBack p) := by
  have h1 : ContMDiff (𝓡∂ 4) (𝓡 3) ∞ fun x : R.back => face x.1 :=
    (contDiff_snd.comp split.contDiff).contMDiff.comp
      (contMDiff_val_halfSpace.comp contMDiff_subtype_val)
  have h2 := (h1.mdifferentiable (by simp) (R.faceBack p)).hasMFDerivAt.comp p
    (R.contMDiff_faceBack.mdifferentiable (by simp) p).hasMFDerivAt
  rw [show (fun x : R.back => face x.1) ∘ R.faceBack = Subtype.val from
    funext fun p => face_behind _ _] at h2
  have h3 := ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) (I := 𝓡 3) R.outside
    p).mfderivToContinuousLinearEquiv (by simp)).injective
  rw [← ContinuousLinearEquiv.coe_coe, IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe,
    h2.mfderiv] at h3
  exact Injective.of_comp h3

/-- The inclusion of the front boundary is smooth. -/
theorem contMDiff_frontFace : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ R.frontFace :=
  R.isLocalDiffeomorph_toFront.contMDiff_of_comp R.surjective_toFront
    (R.isLocalDiffeomorph_toBody.contMDiff.comp R.contMDiff_faceBack)

/-- The inclusion of the front boundary is an immersion. -/
theorem injective_mfderiv_frontFace (x : R.Front) :
    Injective (mfderiv (𝓡 3) (𝓡∂ 4) R.frontFace x) := by
  obtain ⟨p, rfl⟩ := R.surjective_toFront x
  have h0 := R.isLocalDiffeomorph_toFront p
  have h1 := R.isLocalDiffeomorph_toBody (R.faceBack p)
  have h2 := (R.contMDiff_frontFace.mdifferentiable (by simp) (R.toFront p)).hasMFDerivAt.comp p
    (h0.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := (h1.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (R.contMDiff_faceBack.mdifferentiable (by simp) p).hasMFDerivAt
  have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h2 h3)
  exact (Injective.of_comp_iff' _ (h0.mfderivToContinuousLinearEquiv (by simp)).bijective).1
    fun v w h => (h1.mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (R.injective_mfderiv_faceBack p) ((h4 v).symm.trans (h.trans (h4 w)))

/-- **The front boundary is the boundary of the 4-manifold.** -/
theorem boundary_body : (𝓡∂ 4).boundary R.Body = range R.frontFace := by
  have key (x : R.back) : R.toBody x ∈ (𝓡∂ 4).boundary R.Body ↔ x.1.1 0 = 0 :=
    ((R.isLocalDiffeomorph_toBody x).isBoundaryPoint_iff (by simp)).symm.trans
      (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.trans
        Manifold.HalfSpace.mem_boundary_iff)
  refine Subset.antisymm (fun y hy => ?_) ?_
  · obtain ⟨x, rfl⟩ := R.surjective_toBody y
    have hx : behind (face x.1) 0 = x.1 := by rw [← (key x).1 hy, behind_face]
    have hp : face x.1 ∈ R.outside := ⟨x.2.1, fun h => x.2.2 ?_⟩
    · exact ⟨R.toFront ⟨_, hp⟩, congrArg R.toBody (Subtype.ext hx)⟩
    · simp only [mem_iUnion] at h ⊢
      obtain ⟨φ, hφ, b, v, hv, h⟩ := h
      refine ⟨φ, hφ, b, behind v 0, ?_, ?_⟩
      · rw [mem_ofPred_eq, norm_behind_zero]
        exact mem_closedBall_zero_iff.1 hv
      · rw [thicken_behind_zero, h, hx]
  · rintro _ ⟨x, rfl⟩
    obtain ⟨p, rfl⟩ := R.surjective_toFront x
    exact (key _).2 (by simp)

end Region

end FurtherNotions.RelativeHandlebody

end
