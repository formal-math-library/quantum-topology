/-
Attaching 1-handles to a region of space: the new front boundary.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Maps.OpenQuotient

/-!
# The front boundary after 1-handles are attached

A 4-dimensional 1-handle `B¹ × B³` is attached to a collar of a 3-manifold along a pair of balls,
its feet.  In the front boundary the two balls are replaced by the tube `B¹ × S²`: the open balls
are removed and their boundary spheres are identified.  The feet are given here by embeddings
`φ false`, `φ true` of the ball of radius `2`; the foot is the image of the unit ball, and the
rest is a collar of its boundary.  The point `φ b v`, for `1 / 2 < ‖v‖ < 2`, is identified with the
point `φ (!b) v'`, where `v'` is the image of `v` under the inversion in the unit sphere.  So the
images of the unit spheres are identified, and so are the parallel spheres `‖v‖ = r` and
`‖v‖ = 1 / r`.

## Main definitions

* `FurtherNotions.RelativeHandlebody.IsFeet F`: a finite family of disjoint pairs of feet.
* `FurtherNotions.RelativeHandlebody.Region`: an open region of space with a family of feet.
* `FurtherNotions.RelativeHandlebody.Region.Front`: its front boundary, a smooth 3-manifold.
-/

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- Three-dimensional space. -/
abbrev Space : Type :=
  EuclideanSpace ℝ (Fin 3)

/-- The attaching map of a 1-handle: two maps of the ball, one for each end of `B¹`. -/
abbrev AttachingMap : Type :=
  Bool → Space → Space

/-- The attaching maps `F` of finitely many 1-handles: the maps `φ b`, for `φ` in `F`, embed the
balls of radius `2` disjointly and smoothly, one of the two ends of each handle with and the
other against the orientation of space, so that the handle is oriented. -/
structure IsFeet (F : Set AttachingMap) : Prop where
  finite : F.Finite
  contDiff : ∀ φ ∈ F, ∀ b, ContDiff ℝ ∞ (φ b)
  injective : ∀ φ ∈ F, ∀ ψ ∈ F, ∀ b c, ∀ v ∈ closedBall (0 : Space) 2,
    ∀ w ∈ closedBall (0 : Space) 2, φ b v = ψ c w → φ = ψ ∧ b = c ∧ v = w
  det_false_pos : ∀ φ ∈ F, ∀ v ∈ closedBall (0 : Space) 2, 0 < (fderiv ℝ (φ false) v).det
  det_true_neg : ∀ φ ∈ F, ∀ v ∈ closedBall (0 : Space) 2, (fderiv ℝ (φ true) v).det < 0

/-- The inversion in the unit sphere. -/
def invert (v : Space) : Space :=
  EuclideanGeometry.inversion 0 1 v

/-- The inversion inverts the norm. -/
theorem norm_invert (v : Space) : ‖invert v‖ = ‖v‖⁻¹ := by
  have h := EuclideanGeometry.dist_inversion_center (0 : Space) v 1
  simpa [invert] using h

/-- The inversion is an involution. -/
theorem invert_invert (v : Space) : invert (invert v) = v :=
  EuclideanGeometry.inversion_inversion 0 one_ne_zero v

/-- The shell between the spheres of radius `1 / 2` and `2`. -/
def shell : Set Space :=
  {v | 1 / 2 < ‖v‖ ∧ ‖v‖ < 2}

/-- The shell is open. -/
theorem isOpen_shell : IsOpen shell :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The inversion keeps the shell. -/
theorem invert_mem_shell {v : Space} (hv : v ∈ shell) : invert v ∈ shell := by
  obtain ⟨h1, h2⟩ := hv
  have h0 : 0 < ‖v‖ := by linarith
  refine ⟨?_, ?_⟩ <;> rw [norm_invert]
  · rw [lt_inv_comm₀ (by norm_num) h0]
    linarith
  · rw [inv_lt_comm₀ h0 (by norm_num)]
    linarith

/-- The origin does not lie in the shell. -/
theorem ne_zero_of_mem_shell {v : Space} (hv : v ∈ shell) : v ≠ 0 := by
  rintro rfl
  have h := hv.1
  rw [norm_zero] at h
  linarith

/-- The shell lies in the ball of radius `2`. -/
theorem mem_closedBall_of_mem_shell {v : Space} (hv : v ∈ shell) : v ∈ closedBall (0 : Space) 2 :=
  mem_closedBall_zero_iff.2 hv.2.le

/-- The inversion is smooth away from the origin. -/
theorem contDiffAt_invert {v : Space} (hv : v ≠ 0) : ContDiffAt ℝ ∞ invert v :=
  contDiffAt_const.inversion contDiffAt_const contDiffAt_id hv

/-- An open region of space together with the feet of 1-handles.  A foot may leave the region: then
only the part in the region counts. -/
structure Region where
  /-- The region. -/
  carrier : Opens Space
  /-- The attaching maps of the 1-handles. -/
  feet : Set AttachingMap
  isFeet : IsFeet feet

namespace Region

variable (R : Region)

/-- The attaching maps are injective with invertible differentials. -/
theorem det_ne_zero {φ : AttachingMap} (hφ : φ ∈ R.feet) (b : Bool) {v : Space}
    (hv : v ∈ closedBall (0 : Space) 2) : (fderiv ℝ (φ b) v).det ≠ 0 := by
  cases b
  · exact (R.isFeet.det_false_pos φ hφ v hv).ne'
  · exact (R.isFeet.det_true_neg φ hφ v hv).ne

/-- The part of the region outside the balls of radius `1 / 2` in the feet. -/
def outside : Opens Space where
  carrier := (R.carrier : Set Space) \ ⋃ φ ∈ R.feet, ⋃ b, φ b '' closedBall 0 (1 / 2)
  is_open' := R.carrier.isOpen.sdiff <| R.isFeet.finite.isClosed_biUnion fun φ hφ =>
    isClosed_iUnion_of_finite fun b =>
      ((isCompact_closedBall 0 (1 / 2)).image (R.isFeet.contDiff φ hφ b).continuous).isClosed

/-- Two points outside are identified when they are equal or correspond to each other in the
collars of the two feet of a handle. -/
def Rel (p q : Space) : Prop :=
  p = q ∨ ∃ φ ∈ R.feet, ∃ b, ∃ v ∈ shell, p = φ b v ∧ q = φ (!b) (invert v)

variable {R}

/-- The identification is symmetric. -/
theorem Rel.symm {p q : Space} (h : R.Rel p q) : R.Rel q p := by
  obtain rfl | ⟨φ, hφ, b, v, hv, rfl, rfl⟩ := h
  · exact Or.inl rfl
  · exact Or.inr ⟨φ, hφ, !b, invert v, invert_mem_shell hv, rfl, by
      rw [invert_invert, Bool.not_not]⟩

/-- The identification is transitive. -/
theorem Rel.trans {p q r : Space} (h : R.Rel p q) (h' : R.Rel q r) : R.Rel p r := by
  obtain rfl | ⟨φ, hφ, b, v, hv, rfl, rfl⟩ := h
  · exact h'
  obtain rfl | ⟨ψ, hψ, c, w, hw, e, rfl⟩ := h'
  · exact Or.inr ⟨φ, hφ, b, v, hv, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := R.isFeet.injective φ hφ ψ hψ (!b) c (invert v)
    (mem_closedBall_of_mem_shell (invert_mem_shell hv)) w (mem_closedBall_of_mem_shell hw) e
  exact Or.inl (by rw [invert_invert, Bool.not_not])

variable (R)

/-- The identification of the collars of the feet, as an equivalence relation. -/
def setoid : Setoid R.outside where
  r p q := R.Rel p q
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.symm, fun h h' => h.trans h'⟩

/-- The **front boundary** after the 1-handles are attached: the region without the open feet, the
boundary spheres of the two feet of every handle being identified. -/
def Front : Type :=
  Quotient R.setoid

instance : TopologicalSpace R.Front :=
  inferInstanceAs (TopologicalSpace (Quotient R.setoid))

/-- The point of the front boundary given by a point outside the feet. -/
def toFront (p : R.outside) : R.Front :=
  Quotient.mk R.setoid p

/-- Every point of the front boundary is given by a point outside the feet. -/
theorem surjective_toFront : Surjective R.toFront :=
  Quotient.mk_surjective

variable {R}

/-- Two points outside the feet give the same point of the front boundary exactly when they are
identified. -/
theorem toFront_eq_toFront_iff {p q : R.outside} : R.toFront p = R.toFront q ↔ R.Rel p q :=
  Quotient.eq (r := R.setoid)

/-- Near a point the identification with a given point is a smooth map. -/
theorem exists_transition {p q : R.outside} (h : R.Rel p q) :
    ∃ g : Space → Space, ContDiffAt ℝ ∞ g p ∧ g p = q ∧ ∀ᶠ z in 𝓝 (p : Space), R.Rel z (g z) := by
  obtain h | ⟨φ, hφ, b, v, hv, hp, hq⟩ := h
  · exact ⟨id, contDiffAt_id, h, Filter.Eventually.of_forall fun _ => Or.inl rfl⟩
  have hdet := R.det_ne_zero hφ b (mem_closedBall_of_mem_shell hv)
  have hc : ContDiffAt ℝ ∞ (φ b) v := (R.isFeet.contDiff φ hφ b).contDiffAt
  have hd : HasFDerivAt (φ b) (((fderiv ℝ (φ b) v).toContinuousLinearEquivOfDetNeZero hdet :
      Space ≃L[ℝ] Space) : Space →L[ℝ] Space) v := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  have hl := hc.localInverse_apply_image hd (by simp)
  have hlc := hc.to_localInverse hd (by simp)
  have hr := (hc.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse
  refine ⟨fun z => φ (!b) (invert (hc.localInverse hd (by simp) z)), ?_, ?_, ?_⟩
  · rw [hp]
    have hi : ContDiffAt ℝ ∞ invert (hc.localInverse hd (by simp) (φ b v)) := by
      rw [hl]
      exact contDiffAt_invert (ne_zero_of_mem_shell hv)
    exact (R.isFeet.contDiff φ hφ !b).contDiffAt.comp _ (hi.comp _ hlc)
  · rw [hp, hq]
    exact congrArg (fun w => φ (!b) (invert w)) hl
  · rw [hp]
    filter_upwards [hr, hlc.continuousAt.eventually (isOpen_shell.mem_nhds (by rwa [hl]))]
      with z h1 h2
    exact Or.inr ⟨φ, hφ, b, _, h2, h1.symm, rfl⟩

/-- The same in the manifold of the points outside the feet. -/
theorem hasContMDiffTransitions_toFront :
    Manifold.HasContMDiffTransitions (𝓡 3) ∞ R.toFront := by
  classical
  intro p q h
  obtain ⟨g, hg, hgp, hr⟩ := exists_transition (toFront_eq_toFront_iff.1 h)
  have hmem : ∀ᶠ z in 𝓝 (p : Space), g z ∈ R.outside :=
    hg.continuousAt.eventually (R.outside.isOpen.mem_nhds (by rw [hgp]; exact q.2))
  let f : R.outside → R.outside := fun z => if hz : g z ∈ R.outside then ⟨g z, hz⟩ else q
  have hf : ∀ᶠ z in 𝓝 p, (f z : Space) = g z := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually hmem] with z hz
    exact congrArg Subtype.val (dif_pos hz)
  have hfp : f p = q := Subtype.ext ((hf.self_of_nhds).trans hgp)
  have hsmooth : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (Subtype.val ∘ f) p :=
    (hg.contMDiffAt.comp p contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq hf
  refine ⟨f, ?_, hfp, ?_⟩
  · refine ((Manifold.isLocalDiffeomorph_subtype_val R.outside
      (f p)).contMDiffAt_comp_iff_left ?_).1 hsmooth
    exact IsInducing.subtypeVal.continuousAt_iff.2 hsmooth.continuousAt
  · filter_upwards [hf, continuous_subtype_val.continuousAt.eventually hr] with z h1 h2
    refine (toFront_eq_toFront_iff.2 ?_).symm
    rwa [h1]

/-- Every point of space has a neighbourhood that meets at most one of the balls of the feet. -/
theorem exists_nhds_subsingleton (p : Space) :
    ∃ U ∈ 𝓝 p, ∀ φ ∈ R.feet, ∀ ψ ∈ R.feet, ∀ b c, (U ∩ φ b '' closedBall 0 2).Nonempty →
      (U ∩ ψ c '' closedBall 0 2).Nonempty → φ = ψ ∧ b = c := by
  let K : AttachingMap × Bool → Set Space := fun i => i.1 i.2 '' closedBall 0 2
  have hK : ∀ i ∈ R.feet ×ˢ univ, IsClosed (K i) := fun i hi =>
    ((isCompact_closedBall 0 2).image (R.isFeet.contDiff i.1 hi.1 i.2).continuous).isClosed
  have hfin : (R.feet ×ˢ (univ : Set Bool)).Finite := R.isFeet.finite.prod finite_univ
  refine ⟨(⋃ i ∈ {i ∈ R.feet ×ˢ univ | p ∉ K i}, K i)ᶜ, ?_, ?_⟩
  · refine IsOpen.mem_nhds (isOpen_compl_iff.2 ?_) ?_
    · exact (hfin.subset fun _ h => h.1).isClosed_biUnion fun i hi => hK i hi.1
    · simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun i hi => hi.2
  · have key : ∀ φ ∈ R.feet, ∀ b, ((⋃ i ∈ {i ∈ R.feet ×ˢ univ | p ∉ K i}, K i)ᶜ ∩
        φ b '' closedBall 0 2).Nonempty → p ∈ φ b '' closedBall 0 2 := by
      rintro φ hφ b ⟨x, hx, hx'⟩
      by_contra h
      exact hx (mem_biUnion (x := (φ, b)) ⟨⟨hφ, mem_univ _⟩, h⟩ hx')
    intro φ hφ ψ hψ b c h h'
    obtain ⟨v, hv, hv'⟩ := key φ hφ b h
    obtain ⟨w, hw, hw'⟩ := key ψ hψ c h'
    obtain ⟨h1, h2, -⟩ := R.isFeet.injective φ hφ ψ hψ b c v hv w hw (hv'.trans hw'.symm)
    exact ⟨h1, h2⟩

/-- The map of the points outside the feet onto the front boundary is open. -/
theorem isOpenQuotientMap_toFront : IsOpenQuotientMap R.toFront := by
  refine ⟨R.surjective_toFront, continuous_quotient_mk', fun U hU => ?_⟩
  refine isOpen_coinduced.2 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
  obtain ⟨q, hq, hpq⟩ := hp
  obtain ⟨f, hf, hfp, hr⟩ := hasContMDiffTransitions_toFront p q hpq.symm
  filter_upwards [hr, hf.continuousAt.eventually (hU.mem_nhds (by rwa [hfp]))] with z h1 h2
  exact ⟨f z, h2, h1⟩

/-- The map of the points outside the feet onto the front boundary is a local homeomorphism. -/
theorem isLocalHomeomorph_toFront : IsLocalHomeomorph R.toFront := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun p => ?_
  obtain ⟨U, hU, h⟩ := R.exists_nhds_subsingleton p
  obtain ⟨V, hVU, hV, hpV⟩ := _root_.mem_nhds_iff.1 hU
  refine ⟨Subtype.val ⁻¹' V, (hV.preimage continuous_subtype_val).mem_nhds hpV,
    .of_continuous_injective_isOpenMap ?_ ?_ ?_⟩
  · exact isOpenQuotientMap_toFront.continuous.comp continuous_subtype_val
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain e | ⟨φ, hφ, b, v, hv, hx', hy'⟩ := toFront_eq_toFront_iff.1 hxy
    · exact Subtype.ext (Subtype.ext e)
    · have h' := h φ hφ φ hφ b (!b) ⟨x, hVU hx, v, mem_closedBall_of_mem_shell hv, hx'.symm⟩
        ⟨y, hVU hy, _, mem_closedBall_of_mem_shell (invert_mem_shell hv), hy'.symm⟩
      cases b <;> simp at h'
  · exact isOpenQuotientMap_toFront.isOpenMap.comp
      (hV.preimage continuous_subtype_val).isOpenMap_subtype_val

/-- The front boundary is a Hausdorff space. -/
instance t2Space_front : T2Space R.Front := by
  rw [t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_toFront (R := R))]
  have h : {x : R.outside × R.outside | R.toFront x.1 = R.toFront x.2} =
      {x | x.1 = x.2} ∪ ⋃ φ ∈ R.feet, ⋃ b, {x | ((x.1 : Space), (x.2 : Space)) ∈
        (fun v => (φ b v, φ (!b) (invert v))) '' (closedBall 0 2 \ ball 0 (1 / 2))} := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, toFront_eq_toFront_iff, Rel, mem_image,
      Prod.mk.injEq, exists_prop, Subtype.ext_iff]
    refine or_congr_right (exists_congr fun φ => and_congr_right fun hφ => exists_congr fun b =>
      exists_congr fun v => ⟨fun ⟨hv, hx, hy⟩ => ⟨⟨mem_closedBall_of_mem_shell hv, ?_⟩,
        hx.symm, hy.symm⟩, fun ⟨hv, hx, hy⟩ => ⟨⟨?_, ?_⟩, hx.symm, hy.symm⟩⟩)
    · simpa using hv.1.le
    · by_contra hle
      exact x.2.2 (mem_biUnion hφ (mem_iUnion.2 ⟨b, v, by simpa using hle, hx⟩))
    · have h0 : 1 / 2 ≤ ‖v‖ := by simpa using hv.2
      by_contra hle
      refine y.2.2 (mem_biUnion hφ (mem_iUnion.2 ⟨!b, invert v, ?_, hy⟩))
      rw [mem_closedBall_zero_iff, norm_invert, inv_le_comm₀ (by linarith) (by norm_num)]
      linarith [not_lt.1 hle]
  rw [h]
  refine (isClosed_eq continuous_fst continuous_snd).union
    (R.isFeet.finite.isClosed_biUnion fun φ hφ => isClosed_iUnion_of_finite fun b => ?_)
  refine IsClosed.preimage (by fun_prop) (IsCompact.isClosed ?_)
  refine ((isCompact_closedBall 0 2).diff isOpen_ball).image_of_continuousOn fun v hv => ?_
  have h0 : v ≠ 0 := by
    rintro rfl
    exact hv.2 (mem_ball_self (by norm_num))
  exact ((R.isFeet.contDiff φ hφ b).continuous.continuousAt.prodMk
    ((R.isFeet.contDiff φ hφ !b).continuous.continuousAt.comp
      (contDiffAt_invert h0).continuousAt)).continuousWithinAt

/-- The smooth structure of the front boundary: the map of the points outside the feet onto it is
a local diffeomorphism. -/
instance chartedSpace_front : ChartedSpace Space R.Front :=
  isLocalHomeomorph_toFront.chartedSpace R.surjective_toFront

instance isManifold_front : IsManifold (𝓡 3) ∞ R.Front :=
  Manifold.isManifold_chartedSpace _ _ hasContMDiffTransitions_toFront

/-- The map of the points outside the feet onto the front boundary is a local diffeomorphism. -/
theorem isLocalDiffeomorph_toFront : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ R.toFront :=
  Manifold.isLocalDiffeomorph_chartedSpace _ _ hasContMDiffTransitions_toFront

end Region

end FurtherNotions.RelativeHandlebody

end
