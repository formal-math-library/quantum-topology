/-
The 4-manifold of a region with one more 1-handle.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.BodyMap
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.OneHandle

/-!
# One more 1-handle

When a region gets one more pair of feet, all in the region, the 4-manifold behind the new region
arises from the old one by attaching a 1-handle along the half-balls of the new feet.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.exists_isOneHandleAttachment`: the new 1-handle.
-/

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

namespace Region

variable {R R' : Region} {φ : AttachingMap}

/-- **One more 1-handle.**  When a region gets one more pair of feet, all in the region, its
4-manifold gets a 1-handle. -/
theorem exists_isOneHandleAttachment (hφ : φ ∉ R.feet) (hc : R'.carrier = R.carrier)
    (hf : R'.feet = insert φ R.feet) (hm : ∀ b, ∀ v ∈ closedBall (0 : Space) 2, φ b v ∈ R.carrier) :
    ∃ (β : Bool → EuclideanHalfSpace 4 → R.Body) (g : R.Body → R'.Body),
      IsOneHandleAttachment β g ∧
      (∀ b v (h : thicken (φ b) v ∈ R.back), β b v = R.toBody ⟨thicken (φ b) v, h⟩) ∧
      (∀ x (h : x ∈ R.back) (h' : x ∈ R'.back), g (R.toBody ⟨x, h⟩) = R'.toBody ⟨x, h'⟩) ∧
      ∀ x ∉ footCores β, R.bodyOrientation.PreservesAt R'.bodyOrientation g x := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hφ' : φ ∈ R'.feet := hf ▸ mem_insert _ _
  have hsub : ∀ ψ ∈ R.feet, ψ ∈ R'.feet := fun ψ h => hf ▸ mem_insert_of_mem _ h
  -- the new feet are disjoint from the old ones
  have hne : ∀ ψ ∈ R.feet, ∀ b c, ∀ v w : EuclideanHalfSpace 4, ‖v.1‖ ≤ 2 → ‖w.1‖ ≤ 2 →
      thicken (φ b) v ≠ thicken (ψ c) w := fun ψ hψ b c v w hv hw e =>
    hφ ((R'.isFeet.thicken_injective hφ' (hsub ψ hψ) hv hw e).1 ▸ hψ)
  have hmem : ∀ b, ∀ v : EuclideanHalfSpace 4, ‖v.1‖ ≤ 2 → thicken (φ b) v ∈ R.back := by
    refine fun b v hv => ⟨?_, fun h => ?_⟩
    · rw [mem_ofPred_eq, face_thicken]
      exact hm b _ (face_mem_closedBall hv)
    · simp only [mem_iUnion] at h
      obtain ⟨ψ, hψ, c, w, hw, e⟩ := h
      exact hne ψ hψ b c v w hv (hw.trans (by norm_num)) e.symm
  have hback : ∀ x, x ∈ R'.back ↔ x ∈ R.back ∧
      ∀ b, ∀ v : EuclideanHalfSpace 4, ‖v.1‖ ≤ 1 / 2 → thicken (φ b) v ≠ x := by
    intro x
    change (face x ∈ R'.carrier ∧ x ∉ _) ↔ (face x ∈ R.carrier ∧ x ∉ _) ∧ _
    rw [hc, hf, biUnion_insert, mem_union, not_or, and_assoc, and_comm (a := x ∉ iUnion _)]
    simp
  have hrel : ∀ x y, R'.BackRel x y ↔ R.BackRel x y ∨
      ∃ b, ∃ v ∈ halfShell, x = thicken (φ b) v ∧ y = thicken (φ !b) (halfInvert v) := by
    intro x y
    rw [BackRel, BackRel, hf, exists_mem_insert, or_assoc, or_comm (b := ∃ ψ ∈ R.feet, _)]
  have hrel₀ : ∀ b, ∀ v : EuclideanHalfSpace 4, ‖v.1‖ ≤ 2 → ∀ x, R.BackRel x (thicken (φ b) v) →
      x = thicken (φ b) v := by
    rintro b v hv x (e | ⟨ψ, hψ, c, w, hw, -, e⟩)
    · exact e
    · exact absurd e (hne ψ hψ b _ v _ hv (halfInvert_mem_halfShell hw).2.le)
  -- the points behind the new region
  have hshell : ∀ b, ∀ v ∈ halfShell, thicken (φ b) v ∈ R'.back := fun b v hv =>
    (hback _).2 ⟨hmem b v hv.2.le, fun c w hw e => by
      have h := (R'.isFeet.thicken_injective hφ' hφ' (hw.trans (by norm_num)) hv.2.le e).2.2
      rw [h] at hw
      exact absurd hv.1 (not_lt.2 hw)⟩
  let i : R'.back → R.back := fun x => ⟨x, ((hback x).1 x.2).1⟩
  have hfac : R'.toBody.FactorsThrough (R.toBody ∘ i) := fun x y e =>
    toBody_eq_toBody_iff.2 ((hrel _ _).2 (Or.inl (toBody_eq_toBody_iff.1 e)))
  let x₀ : R'.back := ⟨thicken (φ true) (behind (EuclideanSpace.single 0 1) 0),
    hshell _ _ ⟨by rw [norm_behind_zero]; norm_num, by rw [norm_behind_zero]; norm_num⟩⟩
  let f : Bool → EuclideanHalfSpace 4 → R.back := fun b v =>
    if h : thicken (φ b) v ∈ R.back then ⟨_, h⟩ else i x₀
  let β : Bool → EuclideanHalfSpace 4 → R.Body := fun b v => R.toBody (f b v)
  have hβ : ∀ b v (h : thicken (φ b) v ∈ R.back), β b v = R.toBody ⟨thicken (φ b) v, h⟩ :=
    fun b v h => congrArg R.toBody (dif_pos h)
  let g : R.Body → R'.Body := extend (R.toBody ∘ i) R'.toBody fun _ => R'.toBody x₀
  have hg : ∀ x, g (R.toBody (i x)) = R'.toBody x := hfac.extend_apply _
  have hcore : ∀ x ∉ footCores β, ∃ z, x = R.toBody (i z) := by
    intro x hx
    obtain ⟨z, rfl⟩ := R.surjective_toBody x
    refine ⟨⟨z, (hback z).2 ⟨z.2, fun b v hv e => hx ⟨b, v, hv, ?_⟩⟩⟩, rfl⟩
    rw [hβ b v (e ▸ z.2)]
    exact congrArg _ (Subtype.ext e)
  have hnot : ∀ z, R.toBody (i z) ∉ footCores β := by
    rintro z ⟨b, v, hv, e⟩
    have hv' : ‖v.1‖ ≤ 2 := hv.trans (by norm_num)
    rw [hβ b v (hmem b v hv')] at e
    exact ((hback z).1 z.2).2 b v hv (hrel₀ b v hv' _ (toBody_eq_toBody_iff.1 e).symm).symm
  -- the inclusion of the points behind the new region
  have hil : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ i := fun x =>
    .of_comp_left (continuous_subtype_val.subtype_mk _).continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val R.back (i x))
      (Manifold.isLocalDiffeomorph_subtype_val R'.back x)
  have hl : ∀ x, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (R.toBody ∘ i) x := fun x =>
    (hil x).comp _ _ (isLocalDiffeomorph_toBody _)
  have hgi : g ∘ (R.toBody ∘ i) = R'.toBody := funext hg
  have hgl : ∀ x, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g (R.toBody (i x)) := fun x =>
    Manifold.isLocalDiffeomorphAt_of_comp_right (j := R.toBody ∘ i) (hl x)
      (hgi ▸ isLocalDiffeomorph_toBody x)
  refine ⟨β, g, ⟨fun b v hv => ?_, fun b c v w hv hw e => ?_, fun x hx => ?_,
    fun x hx y hy => ?_, fun y => ?_⟩, hβ, fun x h h' => hg ⟨x, h'⟩, fun x hx => ?_⟩
  · have hs := R'.isFeet.contDiff φ hφ' b
    have ht := isLocalDiffeomorphAt_thicken (Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (.of_forall fun _ => hs.contDiffAt) (hs.differentiable hn (face v)).hasFDerivAt
      ((fderiv ℝ (φ b) (face v)).toContinuousLinearEquivOfDetNeZero
        (R'.det_ne_zero hφ' b (face_mem_closedBall hv))).bijective)
    have hfv : ∀ᶠ w in 𝓝 v, (f b w : EuclideanHalfSpace 4) = thicken (φ b) w := by
      filter_upwards [ht.contMDiffAt.continuousAt.eventually
        (R.back.isOpen.mem_nhds (hmem b v hv))] with w hw
      exact congrArg Subtype.val (dif_pos hw)
    have hfl := Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ht
      (hfv.mono fun _ h => h.symm)
    have hfb : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (f b) v :=
      .of_comp_left (IsInducing.subtypeVal.continuousAt_iff.2 hfl.contMDiffAt.continuousAt)
        (Manifold.isLocalDiffeomorph_subtype_val R.back (f b v)) hfl
    exact hfb.comp _ _ (isLocalDiffeomorph_toBody _)
  · rw [hβ b v (hmem b v hv), hβ c w (hmem c w hw), toBody_eq_toBody_iff] at e
    exact (R'.isFeet.thicken_injective hφ' hφ' hv hw (hrel₀ c w hw _ e)).2
  · obtain ⟨z, rfl⟩ := hcore x hx
    exact hgl z
  · obtain ⟨z, rfl⟩ := hcore x hx
    obtain ⟨w, rfl⟩ := hcore y hy
    rw [hg, hg, toBody_eq_toBody_iff, toBody_eq_toBody_iff, hrel]
    refine or_congr_right (exists_congr fun b => exists_congr fun v => and_congr_right fun hv => ?_)
    have hv' := halfInvert_mem_halfShell hv
    rw [hβ b v (hmem b v hv.2.le), hβ _ _ (hmem _ _ hv'.2.le), toBody_eq_toBody_iff,
      toBody_eq_toBody_iff]
    exact ⟨fun h => ⟨Or.inl h.1, Or.inl h.2⟩, fun h => ⟨hrel₀ _ _ hv.2.le _ h.1,
      hrel₀ _ _ hv'.2.le _ h.2⟩⟩
  · obtain ⟨z, rfl⟩ := R'.surjective_toBody y
    exact ⟨_, hnot z, hg z⟩
  · obtain ⟨z, rfl⟩ := hcore x hx
    have hv := fun R : Region => Manifold.Orientation.restrictOpens_preserves
      (Manifold.Orientation.ofModel (𝓡∂ 4) (-(Manifold.Orientation.euclidean 4).toFun 0)) R.back
    have hvd := fun (R : Region) (x : R.back) =>
      (Manifold.isLocalDiffeomorph_subtype_val (n := ∞) (I := 𝓡∂ 4) R.back x).mdifferentiableAt hn
    have hid := (hil z).mdifferentiableAt hn
    have hi : R'.backOrientation.PreservesAt R.backOrientation i z :=
      (hv R _).of_comp_left (hv R' z) (hvd R _) hid
    exact ((preserves_toBody _).comp hi ((isLocalDiffeomorph_toBody _).mdifferentiableAt hn)
      hid).of_comp_right (j := R.toBody ∘ i) (hgi ▸ preserves_toBody z)
      ((hgl z).mdifferentiableAt hn) ((hl z).mdifferentiableAt hn)

end Region

end FurtherNotions.RelativeHandlebody

end
