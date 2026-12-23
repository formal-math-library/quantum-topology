/-
Attaching 1-handles to a region of space: the 4-manifold behind the front boundary.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HalfSpace
import Canon.Manifold.Orientation.Euclidean

/-!
# The 4-manifold of the 1-handles

A region of space is the front face of the half-space behind it.  A 4-dimensional 1-handle
`B¹ × B³` is attached to this half-space along its feet, as in `Region.Front` one dimension higher:
the half-balls round the centres of the two feet are removed and the half-spheres that bound them
are identified.  So the pair of half-spheres becomes the handle, of length zero, and its collars are
the half-shells, which are identified by the inversion in the unit sphere.  No corners arise.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Region.Body`: the 4-manifold, a smooth manifold with boundary.
* `FurtherNotions.RelativeHandlebody.Region.toBody`: its points given by the points behind the region.
* `FurtherNotions.RelativeHandlebody.Region.bodyOrientation`: its orientation.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.toBody_eq_toBody_iff`: which points are identified.
* `FurtherNotions.RelativeHandlebody.Region.isLocalDiffeomorph_toBody`,
  `FurtherNotions.RelativeHandlebody.Region.preserves_toBody`.
-/

open Set Function Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The half-shell between the half-spheres of radius `1 / 2` and `2`. -/
def halfShell : Set (EuclideanHalfSpace 4) :=
  {x | 1 / 2 < ‖x.1‖ ∧ ‖x.1‖ < 2}

/-- The half-shell is open. -/
theorem isOpen_halfShell : IsOpen halfShell :=
  (isOpen_lt continuous_const continuous_subtype_val.norm).inter
    (isOpen_lt continuous_subtype_val.norm continuous_const)

/-- The inversion carries the half-shell to itself. -/
theorem halfInvert_mem_halfShell {x : EuclideanHalfSpace 4} (hx : x ∈ halfShell) :
    halfInvert x ∈ halfShell := by
  obtain ⟨h1, h2⟩ := hx
  have h0 : 0 < ‖x.1‖ := by linarith
  refine ⟨?_, ?_⟩ <;> rw [norm_halfInvert]
  · rw [lt_inv_comm₀ (by norm_num) h0]
    linarith
  · rw [inv_lt_comm₀ h0 (by norm_num)]
    linarith

/-- The origin does not lie in the half-shell. -/
theorem val_ne_zero_of_mem_halfShell {x : EuclideanHalfSpace 4} (hx : x ∈ halfShell) : x.1 ≠ 0 :=
  fun h => by
    have h1 := hx.1
    rw [h, norm_zero] at h1
    linarith

/-- The inversion of the half-space is continuous off the origin. -/
theorem continuousAt_halfInvert {x : EuclideanHalfSpace 4} (hx : x.1 ≠ 0) :
    ContinuousAt halfInvert x := by
  have h : ContinuousAt (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 4)) 1) x.1 :=
    (EuclideanGeometry.hasFDerivAt_inversion hx).continuousAt
  exact IsInducing.subtypeVal.continuousAt_iff.2 (h.comp continuous_subtype_val.continuousAt)

/-- The projection to the boundary carries a half-ball to the ball of the same radius. -/
theorem face_mem_closedBall {x : EuclideanHalfSpace 4} {r : ℝ} (hx : ‖x.1‖ ≤ r) :
    face x ∈ closedBall (0 : Space) r :=
  mem_closedBall_zero_iff.2 ((norm_face_le x).trans hx)

/-- Closed half-balls are compact. -/
theorem isCompact_halfBall (r : ℝ) : IsCompact {x : EuclideanHalfSpace 4 | ‖x.1‖ ≤ r} := by
  have h : IsClosed {y : EuclideanSpace ℝ (Fin 4) | 0 ≤ y 0} :=
    isClosed_le continuous_const (EuclideanSpace.proj 0).continuous
  have h1 : {x : EuclideanHalfSpace 4 | ‖x.1‖ ≤ r} = Subtype.val ⁻¹' closedBall 0 r :=
    Set.ext fun x => mem_closedBall_zero_iff.symm
  rw [h1]
  exact h.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall 0 r)

/-- The projection of the half-space to its boundary is continuous. -/
theorem continuous_face : Continuous face :=
  continuous_snd.comp (split.continuous.comp continuous_subtype_val)

/-- The map `ψ × id` of the half-space is continuous if `ψ` is. -/
theorem continuous_thicken {ψ : Space → Space} (h : Continuous ψ) : Continuous (thicken ψ) := by
  refine continuous_induced_rng.2 (split.symm.continuous.comp ?_)
  exact (((EuclideanSpace.proj (0 : Fin 4)).continuous.comp continuous_subtype_val).abs).prodMk
    (h.comp continuous_face)

/-- The thickened attaching maps embed the half-balls of radius `2` disjointly. -/
theorem IsFeet.thicken_injective {F : Set AttachingMap} (hF : IsFeet F) {φ ψ : AttachingMap}
    (hφ : φ ∈ F) (hψ : ψ ∈ F) {b c : Bool} {v w : EuclideanHalfSpace 4} (hv : ‖v.1‖ ≤ 2)
    (hw : ‖w.1‖ ≤ 2) (h : thicken (φ b) v = thicken (ψ c) w) : φ = ψ ∧ b = c ∧ v = w := by
  have h1 := congrArg face h
  rw [face_thicken, face_thicken] at h1
  obtain ⟨h2, h3, h4⟩ := hF.injective φ hφ ψ hψ b c _ (face_mem_closedBall hv) _
    (face_mem_closedBall hw) h1
  refine ⟨h2, h3, ext_face h4 ?_⟩
  rw [← thicken_apply_zero (φ b) v, h, thicken_apply_zero]

namespace Region

variable (R : Region)

/-- The points behind the region outside the half-balls of radius `1 / 2` in the feet. -/
def back : Opens (EuclideanHalfSpace 4) where
  carrier := {x | face x ∈ R.carrier} \ ⋃ φ ∈ R.feet, ⋃ b, thicken (φ b) '' {x | ‖x.1‖ ≤ 1 / 2}
  is_open' := by
    have : T2Space (EuclideanHalfSpace 4) := IsEmbedding.subtypeVal.t2Space
    exact (R.carrier.isOpen.preimage continuous_face).sdiff <|
      R.isFeet.finite.isClosed_biUnion fun φ hφ => isClosed_iUnion_of_finite fun b =>
        ((isCompact_halfBall (1 / 2)).image
          (continuous_thicken (R.isFeet.contDiff φ hφ b).continuous)).isClosed

/-- Two points behind the region are identified when they are equal or correspond to each other in
the half-shells of the two feet of a handle. -/
def BackRel (x y : EuclideanHalfSpace 4) : Prop :=
  x = y ∨ ∃ φ ∈ R.feet, ∃ b, ∃ v ∈ halfShell,
    x = thicken (φ b) v ∧ y = thicken (φ !b) (halfInvert v)

variable {R}

/-- The identification of the points behind a region is symmetric. -/
theorem BackRel.symm {x y : EuclideanHalfSpace 4} (h : R.BackRel x y) : R.BackRel y x := by
  obtain rfl | ⟨φ, hφ, b, v, hv, rfl, rfl⟩ := h
  · exact Or.inl rfl
  · exact Or.inr ⟨φ, hφ, !b, halfInvert v, halfInvert_mem_halfShell hv, rfl, by simp⟩

/-- The identification of the points behind a region is transitive. -/
theorem BackRel.trans {x y z : EuclideanHalfSpace 4} (h : R.BackRel x y) (h' : R.BackRel y z) :
    R.BackRel x z := by
  obtain rfl | ⟨φ, hφ, b, v, hv, rfl, rfl⟩ := h
  · exact h'
  obtain rfl | ⟨ψ, hψ, c, w, hw, e, rfl⟩ := h'
  · exact Or.inr ⟨φ, hφ, b, v, hv, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := R.isFeet.thicken_injective hφ hψ (halfInvert_mem_halfShell hv).2.le
    hw.2.le e
  exact Or.inl (by simp)

variable (R)

/-- The identification of the half-shells of the feet, as an equivalence relation. -/
def backSetoid : Setoid R.back where
  r x y := R.BackRel x y
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.symm, fun h h' => h.trans h'⟩

/-- The **4-manifold of the 1-handles**: the half-space behind the region without the open
half-balls of the feet, the half-spheres of the two feet of every handle being identified. -/
def Body : Type :=
  Quotient R.backSetoid

instance : TopologicalSpace R.Body :=
  inferInstanceAs (TopologicalSpace (Quotient R.backSetoid))

/-- The point of the 4-manifold given by a point behind the region outside the feet. -/
def toBody (x : R.back) : R.Body :=
  Quotient.mk R.backSetoid x

/-- Every point of the 4-manifold is given by a point behind the region. -/
theorem surjective_toBody : Surjective R.toBody :=
  Quotient.mk_surjective

variable {R}

/-- Two points behind the region give the same point of the 4-manifold exactly when they are
identified. -/
theorem toBody_eq_toBody_iff {x y : R.back} : R.toBody x = R.toBody y ↔ R.BackRel x y :=
  Quotient.eq (r := R.backSetoid)

/-- Near a point the identification with a given point is a smooth map that preserves the
orientation of the half-space. -/
theorem exists_backTransition {x y : EuclideanHalfSpace 4} (h : R.BackRel x y) :
    ∃ (g : EuclideanHalfSpace 4 → EuclideanHalfSpace 4)
      (G : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)), g x = y ∧
      (∀ᶠ z in 𝓝 x, R.BackRel z (g z)) ∧ (∀ᶠ z in 𝓝 x, (g z).1 = G z.1) ∧
      ContDiffAt ℝ ∞ G x.1 ∧ 0 < (fderiv ℝ G x.1).det := by
  obtain rfl | ⟨φ, hφ, b, v, hv, rfl, rfl⟩ := h
  · refine ⟨id, id, rfl, .of_forall fun _ => Or.inl rfl, .of_forall fun _ => rfl, contDiffAt_id, ?_⟩
    rw [fderiv_id]
    exact one_pos.trans_eq LinearMap.det_id.symm
  have hv' : face v ∈ closedBall (0 : Space) 2 := face_mem_closedBall hv.2.le
  have hdet := R.det_ne_zero hφ b hv'
  have hc : ContDiffAt ℝ ∞ (φ b) (face v) := (R.isFeet.contDiff φ hφ b).contDiffAt
  have hd : HasFDerivAt (φ b) (((fderiv ℝ (φ b) (face v)).toContinuousLinearEquivOfDetNeZero hdet :
      Space ≃L[ℝ] Space) : Space →L[ℝ] Space) (face v) := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  set ψ := hc.localInverse hd (by simp) with hψ
  have hl : ψ (φ b (face v)) = face v := hc.localInverse_apply_image hd (by simp)
  have hlc : ContDiffAt ℝ ∞ ψ (φ b (face v)) := hc.to_localInverse hd (by simp)
  have hr : ∀ᶠ z in 𝓝 (φ b (face v)), φ b (ψ z) = z :=
    (hc.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse
  have hx : thicken ψ (thicken (φ b) v) = v := ext_face (by simp [hl]) (by simp)
  have hψd : ContDiffAt ℝ ∞ ψ (split (thicken (φ b) v).1).2 := by
    rw [← face, face_thicken]
    exact hlc
  have hψa := contDiffAt_thickenAmbient hψd
  have hx' : thickenAmbient ψ (thicken (φ b) v).1 = v.1 := by rw [← val_thicken, hx]
  have hv0 := val_ne_zero_of_mem_halfShell hv
  have hi : ContDiffAt ℝ ∞ (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (thickenAmbient ψ (thicken (φ b) v).1) := by
    rw [hx']
    exact contDiffAt_const.inversion contDiffAt_const contDiffAt_id hv0
  have hφ' := R.isFeet.contDiff φ hφ !b
  have hφa := contDiffAt_thickenAmbient (y := EuclideanGeometry.inversion 0 1
    (thickenAmbient ψ (thicken (φ b) v).1)) hφ'.contDiffAt
  refine ⟨fun z => thicken (φ !b) (halfInvert (thicken ψ z)), thickenAmbient (φ !b) ∘
    EuclideanGeometry.inversion 0 1 ∘ thickenAmbient ψ,
    congrArg (fun w => thicken (φ !b) (halfInvert w)) hx, ?_, ?_, (hφa.comp _ hi).comp _ hψa, ?_⟩
  · have hcont : ContinuousAt (thicken ψ) (thicken (φ b) v) := by
      refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
      exact (hψa.continuousAt.comp continuous_subtype_val.continuousAt).congr
        (.of_forall fun z => (val_thicken ψ z).symm)
    have h1 : ∀ᶠ z in 𝓝 (thicken (φ b) v), φ b (ψ (face z)) = face z :=
      continuous_face.continuousAt.eventually (by rwa [face_thicken])
    filter_upwards [h1, hcont.eventually (isOpen_halfShell.mem_nhds (by rwa [hx]))] with z h2 h3
    exact Or.inr ⟨φ, hφ, b, _, h3, ext_face (by simp [h2]) (by simp), rfl⟩
  · refine .of_forall fun z => ?_
    rw [val_thicken, comp_apply, comp_apply, ← val_thicken ψ]
    rfl
  · have hdψ : (fderiv ℝ (φ b) (face v)).det * (fderiv ℝ ψ (φ b (face v))).det = 1 := by
      have h1 : fderiv ℝ (φ b ∘ ψ) (φ b (face v)) = ContinuousLinearMap.id ℝ Space := by
        rw [← fderiv_id (x := φ b (face v))]
        exact Filter.EventuallyEq.fderiv_eq hr
      rw [fderiv_comp _ (by rw [hl]; exact hc.differentiableAt (by simp))
        (hlc.differentiableAt (by simp)), hl] at h1
      have h2 := congrArg ContinuousLinearMap.det h1
      exact (LinearMap.det_comp _ _).symm.trans (h2.trans LinearMap.det_id)
    have h3 : (fderiv ℝ (thickenAmbient (φ !b) ∘ EuclideanGeometry.inversion 0 1 ∘
        thickenAmbient ψ) (thicken (φ b) v).1).det =
        (fderiv ℝ (φ !b) (face (halfInvert v))).det *
          ((fderiv ℝ (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 4)) 1) v.1).det *
            (fderiv ℝ ψ (φ b (face v))).det) := by
      rw [fderiv_comp (thicken (φ b) v).1 (hφa.differentiableAt (by simp))
        ((hi.comp _ hψa).differentiableAt (by simp)), fderiv_comp (thicken (φ b) v).1
        (hi.differentiableAt (by simp)) (hψa.differentiableAt (by simp))]
      refine (LinearMap.det_comp _ _).trans (congrArg₂ _ ?_ ((LinearMap.det_comp _ _).trans
        (congrArg₂ _ ?_ ?_)))
      · rw [comp_apply, hx']
        exact det_fderiv_thickenAmbient (hφ'.differentiable (by simp)).differentiableAt
      · rw [hx']
      · refine (det_fderiv_thickenAmbient (hψd.differentiableAt (by simp))).trans ?_
        rw [← face, face_thicken]
    rw [h3]
    have h4 := det_fderiv_inversion_neg hv0
    have h5 : face (halfInvert v) ∈ closedBall (0 : Space) 2 :=
      face_mem_closedBall (halfInvert_mem_halfShell hv).2.le
    cases b
    · have h6 := R.isFeet.det_false_pos φ hφ _ hv'
      have h7 := R.isFeet.det_true_neg φ hφ _ h5
      have h8 : 0 < (fderiv ℝ ψ (φ false (face v))).det := by
        by_contra h
        nlinarith
      exact mul_pos_of_neg_of_neg h7 (mul_neg_of_neg_of_pos h4 h8)
    · have h6 := R.isFeet.det_true_neg φ hφ _ hv'
      have h7 := R.isFeet.det_false_pos φ hφ _ h5
      have h8 : (fderiv ℝ ψ (φ true (face v))).det < 0 := by
        by_contra h
        nlinarith
      exact mul_pos h7 (mul_pos_of_neg_of_neg h4 h8)

variable (R) in
/-- The orientation of the points behind the region.  It is opposite to the orientation of `ℝ⁴` in
the coordinates `(w, p)`, `w` being the depth, so that the boundary, oriented with the outward
normal first, has the orientation of space. -/
def backOrientation : Manifold.Orientation (𝓡∂ 4) R.back :=
  (Manifold.Orientation.ofModel (𝓡∂ 4)
    (-(Manifold.Orientation.euclidean 4).toFun 0)).restrictOpens R.back

/-- The same in the manifold of the points behind the region outside the feet. -/
theorem exists_transition_toBody {x y : R.back} (h : R.toBody x = R.toBody y) :
    ∃ f : R.back → R.back, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x ∧ f x = y ∧
      (∀ᶠ z in 𝓝 x, R.toBody (f z) = R.toBody z) ∧
      R.backOrientation.PreservesAt R.backOrientation f x := by
  classical
  obtain ⟨g, G, hgx, hr, hgG, hG, hdet⟩ := exists_backTransition (toBody_eq_toBody_iff.1 h)
  have hg : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ g x := contMDiffAt_of_ambient hG hgG
  have hmem : ∀ᶠ z in 𝓝 (x : EuclideanHalfSpace 4), g z ∈ R.back :=
    hg.continuousAt.eventually (R.back.isOpen.mem_nhds (by rw [hgx]; exact y.2))
  let f : R.back → R.back := fun z => if hz : g z ∈ R.back then ⟨g z, hz⟩ else y
  have hf : ∀ᶠ z in 𝓝 x, (f z : EuclideanHalfSpace 4) = g z := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually hmem] with z hz
    exact congrArg Subtype.val (dif_pos hz)
  have hfs : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x :=
    Manifold.contMDiffWithinAt_opens_iff.2
      ((hg.comp x contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq hf)
  refine ⟨f, hfs, Subtype.ext (hf.self_of_nhds.trans hgx), ?_, ?_⟩
  · filter_upwards [hf, continuous_subtype_val.continuousAt.eventually hr] with z h1 h2
    refine (toBody_eq_toBody_iff.2 ?_).symm
    rwa [h1]
  · have hv := Manifold.Orientation.restrictOpens_preserves (Manifold.Orientation.ofModel (𝓡∂ 4)
      (-(Manifold.Orientation.euclidean 4).toFun 0)) R.back
    rw [Manifold.Orientation.preserves_iff_forall_preservesAt] at hv
    have hd : ∀ z : R.back, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4)
        (Subtype.val : R.back → EuclideanHalfSpace 4) z :=
      fun z => contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
    refine Manifold.Orientation.PreservesAt.of_comp_left (hv (f x)) ?_ (hd _)
      (hfs.mdifferentiableAt (by simp))
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_
      (f := g ∘ Subtype.val) (hf.mono fun z hz => hz.symm)
    exact Manifold.Orientation.PreservesAt.comp (preservesAt_of_ambient hG hgG hdet _) (hv x)
      (hg.mdifferentiableAt (by simp)) (hd x)

/-- Points behind the region that give the same point of the 4-manifold are related by smooth local
transitions. -/
theorem hasContMDiffTransitions_toBody :
    Manifold.HasContMDiffTransitions (𝓡∂ 4) ∞ R.toBody := fun _ _ h => by
  obtain ⟨f, h1, h2, h3, -⟩ := exists_transition_toBody h
  exact ⟨f, h1, h2, h3⟩

/-- The map of the points behind the region onto the 4-manifold is open. -/
theorem isOpenQuotientMap_toBody : IsOpenQuotientMap R.toBody := by
  refine ⟨R.surjective_toBody, continuous_quotient_mk', fun U hU => ?_⟩
  refine isOpen_coinduced.2 (isOpen_iff_mem_nhds.2 fun x ⟨y, hy, hxy⟩ => ?_)
  obtain ⟨f, hf, hfx, hr⟩ := hasContMDiffTransitions_toBody x y hxy.symm
  filter_upwards [hr, hf.continuousAt.eventually (hU.mem_nhds (by rwa [hfx]))] with z h1 h2
  exact ⟨f z, h2, h1⟩

/-- The map of the points behind the region onto the 4-manifold is a local homeomorphism. -/
theorem isLocalHomeomorph_toBody : IsLocalHomeomorph R.toBody := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x => ?_
  obtain ⟨U, hU, h⟩ := R.exists_nhds_subsingleton (face x)
  obtain ⟨V, hVU, hV, hxV⟩ := _root_.mem_nhds_iff.1 hU
  have hV' : IsOpen {z : R.back | face z ∈ V} :=
    hV.preimage (continuous_face.comp continuous_subtype_val)
  refine ⟨{z : R.back | face z ∈ V}, hV'.mem_nhds hxV, .of_continuous_injective_isOpenMap
    (isOpenQuotientMap_toBody.continuous.comp continuous_subtype_val) ?_
    (isOpenQuotientMap_toBody.isOpenMap.comp hV'.isOpenMap_subtype_val)⟩
  rintro ⟨y, hy⟩ ⟨z, hz⟩ hyz
  obtain e | ⟨φ, hφ, b, v, hv, hy', hz'⟩ := toBody_eq_toBody_iff.1 hyz
  · exact Subtype.ext (Subtype.ext e)
  · have h' := h φ hφ φ hφ b (!b)
      ⟨face y, hVU hy, face v, face_mem_closedBall hv.2.le, by rw [hy', face_thicken]⟩
      ⟨face z, hVU hz, _, face_mem_closedBall (halfInvert_mem_halfShell hv).2.le, by
        rw [hz', face_thicken]⟩
    cases b <;> simp at h'

/-- The 4-manifold is a Hausdorff space. -/
instance t2Space_body : T2Space R.Body := by
  have : T2Space (EuclideanHalfSpace 4) := IsEmbedding.subtypeVal.t2Space
  rw [t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_toBody (R := R))]
  have h : {x : R.back × R.back | R.toBody x.1 = R.toBody x.2} =
      {x | x.1 = x.2} ∪ ⋃ φ ∈ R.feet, ⋃ b,
        {x | ((x.1 : EuclideanHalfSpace 4), (x.2 : EuclideanHalfSpace 4)) ∈
          (fun v => (thicken (φ b) v, thicken (φ !b) (halfInvert v))) ''
            ({v | ‖v.1‖ ≤ 2} ∩ {v | 1 / 2 ≤ ‖v.1‖})} := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, toBody_eq_toBody_iff, BackRel, mem_image,
      Prod.mk.injEq, exists_prop, Subtype.ext_iff (a1 := x), mem_inter_iff]
    refine or_congr_right (exists_congr fun φ => and_congr_right fun hφ => exists_congr fun b =>
      exists_congr fun v => ⟨fun ⟨hv, hx, hy⟩ => ⟨⟨hv.2.le, hv.1.le⟩, hx.symm, hy.symm⟩,
        fun ⟨hv, hx, hy⟩ => ⟨⟨?_, ?_⟩, hx.symm, hy.symm⟩⟩)
    · by_contra hle
      exact x.2.2 (mem_biUnion hφ (mem_iUnion.2 ⟨b, v, not_lt.1 hle, hx⟩))
    · by_contra hle
      refine y.2.2 (mem_biUnion hφ (mem_iUnion.2 ⟨!b, halfInvert v, ?_, hy⟩))
      rw [mem_ofPred_eq, norm_halfInvert, inv_le_comm₀ (by linarith [hv.2]) (by norm_num)]
      linarith [not_lt.1 hle]
  rw [h]
  refine (isClosed_eq continuous_fst continuous_snd).union
    (R.isFeet.finite.isClosed_biUnion fun φ hφ => isClosed_iUnion_of_finite fun b => ?_)
  refine IsClosed.preimage (by fun_prop) (IsCompact.isClosed ?_)
  refine ((isCompact_halfBall 2).inter_right (isClosed_le continuous_const
    continuous_subtype_val.norm)).image_of_continuousOn fun v hv => ?_
  refine ((continuous_thicken (R.isFeet.contDiff φ hφ b).continuous).continuousAt.prodMk
    ((continuous_thicken (R.isFeet.contDiff φ hφ !b).continuous).continuousAt.comp
      (continuousAt_halfInvert ?_))).continuousWithinAt
  intro h0
  have h1 : (1 / 2 : ℝ) ≤ ‖v.1‖ := hv.2
  rw [h0, norm_zero] at h1
  linarith

/-- The smooth structure of the 4-manifold: the map of the points behind the region onto it is a
local diffeomorphism. -/
instance chartedSpace_body : ChartedSpace (EuclideanHalfSpace 4) R.Body :=
  isLocalHomeomorph_toBody.chartedSpace R.surjective_toBody

instance isManifold_body : IsManifold (𝓡∂ 4) ∞ R.Body :=
  Manifold.isManifold_chartedSpace _ _ hasContMDiffTransitions_toBody

instance isManifold_one_body : IsManifold (𝓡∂ 4) 1 R.Body :=
  IsManifold.of_le (n := ∞) (by simp)

/-- The projection from the points behind the region to the 4-manifold is a local diffeomorphism. -/
theorem isLocalDiffeomorph_toBody : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ R.toBody :=
  Manifold.isLocalDiffeomorph_chartedSpace _ _ hasContMDiffTransitions_toBody

/-- The 4-manifold has exactly one orientation that the projection from the half-space preserves. -/
theorem existsUnique_bodyOrientation :
    ∃! o : Manifold.Orientation (𝓡∂ 4) R.Body, R.backOrientation.Preserves o R.toBody := by
  refine Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp) _
    isLocalDiffeomorph_toBody R.surjective_toBody fun x y h => ?_
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_transition_toBody h
  exact ⟨f, h2, h3, h1.mdifferentiableAt (by simp), h4⟩

variable (R) in
/-- The orientation of the 4-manifold. -/
def bodyOrientation : Manifold.Orientation (𝓡∂ 4) R.Body :=
  existsUnique_bodyOrientation.choose

/-- The projection from the points behind the region to the 4-manifold preserves the
orientations. -/
theorem preserves_toBody : R.backOrientation.Preserves R.bodyOrientation R.toBody :=
  existsUnique_bodyOrientation.choose_spec.1

end Region

end FurtherNotions.RelativeHandlebody

end
