/-
Maps of the 4-manifolds of 1-handles induced by maps of space.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.BodyFace
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Map

/-!
# Maps of the 4-manifolds of 1-handles

A smooth open embedding of space in itself that carries a region into another one, and the feet in
it to the feet that meet its image, induces an open embedding of the 4-manifolds of the 1-handles.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Region.IsBodyEmbedding R R' g`: the hypotheses on the embedding
  `g`.
* `FurtherNotions.RelativeHandlebody.Region.IsBodyEmbedding.map`: the induced embedding.

## Main results

* `FurtherNotions.RelativeHandlebody.isLocalDiffeomorphAt_thicken`: the map `ψ × id` of the half-space
  is a local diffeomorphism where `ψ` is.
* `FurtherNotions.RelativeHandlebody.Region.IsBodyEmbedding.isLocalDiffeomorph_map`,
  `FurtherNotions.RelativeHandlebody.Region.IsBodyEmbedding.injective_map`,
  `FurtherNotions.RelativeHandlebody.Region.IsBodyEmbedding.preserves_map`.
* `FurtherNotions.RelativeHandlebody.Region.IsBodyEmbedding.map_frontFace`: on the front boundary it is
  the induced map of the front boundaries.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The map `ψ × id` of the half-space is a local diffeomorphism where `ψ` is. -/
theorem isLocalDiffeomorphAt_thicken {ψ : Space → Space} {x : EuclideanHalfSpace 4}
    (h : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ (face x)) :
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (thicken ψ) x := by
  obtain ⟨Φ, hx, hΦ⟩ := h
  have key : ∀ (f : Space → Space) (U : Set Space), IsOpen U → ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
      ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (thicken f) (face ⁻¹' U) := fun f U hU hf z hz =>
    (contMDiffAt_of_ambient (contDiffAt_thickenAmbient
      (contMDiffAt_iff_contDiffAt.1 (hf.contMDiffAt (hU.mem_nhds hz))))
      (.of_forall (val_thicken f))).contMDiffWithinAt
  refine ⟨{ toFun := thicken Φ
            invFun := thicken Φ.symm
            source := face ⁻¹' Φ.source
            target := face ⁻¹' Φ.target
            map_source' := fun z hz => ?_
            map_target' := fun z hz => ?_
            left_inv' := fun z hz => ?_
            right_inv' := fun z hz => ?_
            open_source := Φ.open_source.preimage continuous_face
            open_target := Φ.open_target.preimage continuous_face
            contMDiffOn_toFun := key _ _ Φ.open_source Φ.contMDiffOn
            contMDiffOn_invFun := key _ _ Φ.open_target Φ.symm.contMDiffOn }, hx, fun z hz => ?_⟩
  · rw [mem_preimage, face_thicken]
    exact Φ.map_source hz
  · rw [mem_preimage, face_thicken]
    exact Φ.map_target hz
  · exact ext_face (by simpa using Φ.left_inv hz) (by simp)
  · exact ext_face (by simpa using Φ.right_inv hz) (by simp)
  · exact ext_face (by simpa using hΦ hz) (by simp)

namespace Region

variable {R R' : Region} {g : Space → Space}

/-- The open embedding `g` of space in itself carries the region `R` with its feet to an open part
of the region `R'` with the feet that meet it. -/
structure IsBodyEmbedding (R R' : Region) (g : Space → Space) : Prop where
  contDiff : ContDiff ℝ ∞ g
  injective : Injective g
  det_pos : ∀ p, 0 < (fderiv ℝ g p).det
  mem_carrier : ∀ p ∈ R.carrier, g p ∈ R'.carrier
  exists_foot : ∀ φ ∈ R.feet, ∃ ψ ∈ R'.feet, ∀ b, EqOn (ψ b) (g ∘ φ b) (closedBall 0 2)
  exists_foot_of_eq : ∀ ψ ∈ R'.feet, ∀ b, ∀ v ∈ closedBall (0 : Space) 2, ∀ p ∈ R.carrier,
    ψ b v = g p → ∃ φ ∈ R.feet, ∀ c, EqOn (ψ c) (g ∘ φ c) (closedBall 0 2)

namespace IsBodyEmbedding

variable (h : R.IsBodyEmbedding R' g)

include h

/-- The map `g × id` of the half-space is injective. -/
theorem injective_thicken : Injective (thicken g) := fun x y hxy => by
  refine ext_face (h.injective ?_) ?_
  · rw [← face_thicken g, hxy, face_thicken]
  · rw [← thicken_apply_zero g, hxy, thicken_apply_zero]

/-- A foot of `R'` that meets the image of `R` is the image of a foot of `R`. -/
theorem exists_foot_of_thicken_eq {ψ : AttachingMap} (hψ : ψ ∈ R'.feet) {b : Bool}
    {v x : EuclideanHalfSpace 4} (hv : ‖v.1‖ ≤ 2) (hx : face x ∈ R.carrier)
    (e : thicken (ψ b) v = thicken g x) : ∃ φ ∈ R.feet, ∀ c, ∀ w : EuclideanHalfSpace 4, ‖w.1‖ ≤ 2 →
      thicken (ψ c) w = thicken g (thicken (φ c) w) := by
  obtain ⟨φ, hφ, he⟩ := h.exists_foot_of_eq ψ hψ b _ (face_mem_closedBall hv) _ hx
    (by rw [← face_thicken (ψ b), e, face_thicken])
  refine ⟨φ, hφ, fun c w hw => ext_face ?_ ?_⟩
  · simpa using he c (face_mem_closedBall hw)
  · simp

/-- The map `g × id` carries the points behind the first region to points behind the second one. -/
theorem mem_back (x : R.back) : thicken g x ∈ R'.back := by
  refine ⟨?_, fun hx => ?_⟩
  · change face (thicken g x) ∈ R'.carrier
    rw [face_thicken]
    exact h.mem_carrier _ x.2.1
  · simp only [mem_iUnion] at hx
    obtain ⟨ψ, hψ, b, v, hv, e⟩ := hx
    have hv' : ‖v.1‖ ≤ 2 := le_trans hv (by norm_num)
    obtain ⟨φ, hφ, he⟩ := h.exists_foot_of_thicken_eq hψ hv' x.2.1 e
    rw [he b v hv'] at e
    exact x.2.2 (mem_biUnion hφ (mem_iUnion.2 ⟨b, v, hv, h.injective_thicken e⟩))

/-- Two points are identified behind the first region exactly when their images are behind the
second one. -/
theorem backRel_iff (x y : R.back) :
    R'.BackRel (thicken g x) (thicken g y) ↔ R.BackRel x y := by
  constructor
  · rintro (e | ⟨ψ, hψ, b, v, hv, e, e'⟩)
    · exact Or.inl (h.injective_thicken e)
    · obtain ⟨φ, hφ, he⟩ := h.exists_foot_of_thicken_eq hψ hv.2.le x.2.1 e.symm
      rw [he _ _ hv.2.le] at e
      rw [he _ _ (halfInvert_mem_halfShell hv).2.le] at e'
      exact Or.inr ⟨φ, hφ, b, v, hv, h.injective_thicken e, h.injective_thicken e'⟩
  · rintro (e | ⟨φ, hφ, b, v, hv, e, e'⟩)
    · exact Or.inl (congrArg _ e)
    · obtain ⟨ψ, hψ, he⟩ := h.exists_foot φ hφ
      refine Or.inr ⟨ψ, hψ, b, v, hv, ext_face ?_ ?_, ext_face ?_ ?_⟩
      · simpa [e] using (he b (face_mem_closedBall hv.2.le)).symm
      · simp [e]
      · simpa [e'] using (he (!b) (face_mem_closedBall (halfInvert_mem_halfShell hv).2.le)).symm
      · simp [e']

/-- The map of the points behind the regions. -/
def mapBack (x : R.back) : R'.back :=
  ⟨thicken g x, h.mem_back x⟩

/-- The induced map of the 4-manifolds. -/
def map : R.Body → R'.Body :=
  Quotient.map h.mapBack fun x y hxy => (h.backRel_iff x y).2 hxy

/-- The induced map on the point that a point behind the region gives. -/
theorem map_toBody (x : R.back) : h.map (R.toBody x) = R'.toBody (h.mapBack x) :=
  rfl

/-- The induced map of the 4-manifolds is injective. -/
theorem injective_map : Injective h.map := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := R.surjective_toBody x
  obtain ⟨y, rfl⟩ := R.surjective_toBody y
  rw [h.map_toBody, h.map_toBody, toBody_eq_toBody_iff] at hxy
  exact toBody_eq_toBody_iff.2 ((h.backRel_iff x y).1 hxy)

/-- The map `g × id` of the half-space is a local diffeomorphism. -/
theorem isLocalDiffeomorph_thicken : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ (thicken g) := fun x =>
  isLocalDiffeomorphAt_thicken (Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (.of_forall fun _ => h.contDiff.contDiffAt)
    (h.contDiff.differentiable (by simp) (face x)).hasFDerivAt
    ((fderiv ℝ g (face x)).toContinuousLinearEquivOfDetNeZero (h.det_pos _).ne').bijective)

/-- The map of the points behind the regions is a local diffeomorphism. -/
theorem isLocalDiffeomorph_mapBack : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ h.mapBack := fun x => by
  have hc : Continuous h.mapBack :=
    ((continuous_thicken h.contDiff.continuous).comp continuous_subtype_val).subtype_mk _
  exact .of_comp_left hc.continuousAt
    (Manifold.isLocalDiffeomorph_subtype_val R'.back (h.mapBack x))
    ((Manifold.isLocalDiffeomorph_subtype_val R.back x).comp _ _ (h.isLocalDiffeomorph_thicken _))

/-- The induced map of the 4-manifolds is a local diffeomorphism. -/
theorem isLocalDiffeomorph_map : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ h.map := fun x => by
  obtain ⟨x, rfl⟩ := R.surjective_toBody x
  exact Manifold.isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_toBody x)
    ((h.isLocalDiffeomorph_mapBack x).comp _ _ (isLocalDiffeomorph_toBody _))

/-- On the front boundary the induced map is that of the front boundaries. -/
theorem map_frontFace (h' : R.IsEmbedding R' g) (x : R.Front) :
    h.map (R.frontFace x) = R'.frontFace (h'.map x) := by
  obtain ⟨p, rfl⟩ := R.surjective_toFront x
  exact congrArg R'.toBody (Subtype.ext (thicken_behind_zero g p))

/-- The induced map preserves orientation. -/
theorem preserves_map : R.bodyOrientation.Preserves R'.bodyOrientation h.map := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  intro x
  obtain ⟨x, rfl⟩ := R.surjective_toBody x
  have hd : ContDiffAt ℝ ∞ (thickenAmbient g) x.1.1 :=
    contDiffAt_thickenAmbient h.contDiff.contDiffAt
  have hdet : 0 < (fderiv ℝ (thickenAmbient g) x.1.1).det := by
    rw [det_fderiv_thickenAmbient (h.contDiff.differentiable hn).differentiableAt]
    exact h.det_pos _
  have hb := (h.isLocalDiffeomorph_mapBack x).mdifferentiableAt hn
  have h1 : R.backOrientation.PreservesAt R'.backOrientation h.mapBack x := by
    have hv := fun R : Region => Manifold.Orientation.restrictOpens_preserves
      (Manifold.Orientation.ofModel (𝓡∂ 4) (-(Manifold.Orientation.euclidean 4).toFun 0)) R.back
    have hvd := fun (R : Region) (x : R.back) =>
      (Manifold.isLocalDiffeomorph_subtype_val (n := ∞) (I := 𝓡∂ 4) R.back x).mdifferentiableAt hn
    refine (hv R' _).of_comp_left ?_ (hvd R' _) hb
    exact (preservesAt_of_ambient hd (.of_forall fun z => val_thicken g z) hdet _).comp (hv R x)
      ((h.isLocalDiffeomorph_thicken _).mdifferentiableAt hn) (hvd R x)
  exact (preserves_toBody x).of_comp_right ((preserves_toBody _).comp h1
    ((isLocalDiffeomorph_toBody _).mdifferentiableAt hn) hb)
    ((h.isLocalDiffeomorph_map _).mdifferentiableAt hn)
    ((isLocalDiffeomorph_toBody x).mdifferentiableAt hn)

end IsBodyEmbedding

end Region

end FurtherNotions.RelativeHandlebody

end
