/-
The complement of an open cube in a closed oriented 3-manifold, as a cobordism between discs.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.PieceCarries
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryPiece
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.CubeOutside
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.OwnPiece
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.ReversedBall

/-!
# Punctured closed 3-manifolds

A reversed ball of a connected closed oriented 3-manifold contains a cube.  What remains outside
the open cube is a cobordism from the disc to itself, with the boundary of the cube as its
parametrised boundary.  By the disc theorem it does not depend on the ball.

## Main definitions and results

* `FurtherTheorems.HomologySphereFiltration.IsReversedBall.puncture`: the cobordism.
* `FurtherTheorems.HomologySphereFiltration.IsReversedBall.isOrientedPiece_puncture`: the smooth
  structure of its interior.
* `FurtherTheorems.HomologySphereFiltration.IsReversedBall.equivalent_puncture`: independence of the
  ball.
-/

open AlgebraicTopology Set Topology TopManifold TopologicalSpace Module Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.HomologySphereFiltration

open FiniteTypeFoundations FiniteTypeFoundations.LocalDegree

variable {N : Type} [TopologicalSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N} {i : Space → N}

namespace IsReversedBall

section

variable (h : IsReversedBall oN i)

include h

/-- The embedded open cube is open. -/
theorem isOpen_image_openCube : IsOpen (i '' openCube) := by
  obtain ⟨b, hb, ho, -, -⟩ := exists_ball_reading h.isOpenEmbedding
  exact ho ▸ hb.isOpenMap _ isOpen_ball

/-- The boundary of the cube, outside the open cube. -/
def outsideParam : C(modelSurface 0 0, ↥(i '' openCube)ᶜ) where
  toFun p := ⟨i p, fun ⟨_, hq, e⟩ => (mem_modelSurface_zero.1 p.2).2 (h.injective e ▸ hq)⟩
  continuous_toFun := (h.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _

/-- There is something outside the open cube. -/
theorem nonempty_outside : (i '' openCube)ᶜ.Nonempty :=
  ⟨_, (h.outsideParam ⟨_, mem_modelSurface_of_patch (q := !₂[0, 3 / 4, 1])
    (by simp [patchBox]; norm_num) (by simp)⟩).2⟩

variable [T2Space N]

/-- The embedded cube is closed. -/
theorem isClosed_image_standardCube : IsClosed (i '' standardCube) := by
  obtain ⟨b, hb, -, hc, -⟩ := exists_ball_reading h.isOpenEmbedding
  exact hc ▸ ((isCompact_closedBall _ _).image hb.continuous).isClosed

/-- The outside of the open cube is a manifold. -/
theorem isTopologicalManifold_outside [SecondCountableTopology N] :
    IsTopologicalManifold 3 ↥(i '' openCube)ᶜ :=
  isTopologicalManifold_of_flatSide (n := 2)
    (fun x => ⟨chartAt Space x, mem_chart_source Space x⟩)
    (isFlatSideAt_compl_image_openCube h.isOpenEmbedding)

/-- The boundary of the outside of the open cube is the boundary of the cube. -/
theorem range_outsideParam :
    range h.outsideParam = manifoldBoundary 3 ↥(i '' openCube)ᶜ := by
  have hb : manifoldBoundary 3 ↥(i '' openCube)ᶜ = Subtype.val ⁻¹' frontier (i '' openCube)ᶜ :=
    boundary_of_flatSide (n := 2) (fun x => ⟨chartAt Space x, mem_chart_source Space x⟩)
      (isFlatSideAt_compl_image_openCube h.isOpenEmbedding)
  rw [hb, frontier_compl_image_openCube h.isOpenEmbedding]
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, p.2, rfl⟩
  · rintro ⟨p, hp, e⟩
    exact ⟨⟨p, hp⟩, Subtype.ext e⟩

/-- A point outside the open cube is in the interior when it is not in the cube. -/
theorem mem_manifoldInterior_outside_iff (x : ↥(i '' openCube)ᶜ) :
    x ∈ manifoldInterior 3 ↥(i '' openCube)ᶜ ↔ (x : N) ∉ i '' standardCube := by
  have hb := h.range_outsideParam
  have hx : x ∈ manifoldInterior 3 ↥(i '' openCube)ᶜ ↔
      x ∉ manifoldBoundary 3 ↥(i '' openCube)ᶜ :=
    ⟨fun hx => hx, fun hx _ => hx⟩
  rw [hx, ← hb, not_iff_not]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, (mem_modelSurface_zero.1 p.2).1, rfl⟩
  · rintro ⟨p, hp, e⟩
    exact ⟨⟨p, mem_modelSurface_zero.2 ⟨hp, fun ho => x.2 ⟨p, ho, e⟩⟩⟩, Subtype.ext e⟩

/-- The orientation of the outside of the cube. -/
theorem exists_orientation [SecondCountableTopology N] :
    ∃ o : TopManifold.Orientation 3 ↥(i '' openCube)ᶜ,
      PreservesBoundaryOrientation o
        h.outsideParam ∧
      ∀ (U : Opens N) (j : U → ↥(i '' openCube)ᶜ), (∀ w, (j w : N) = w) →
        (∀ w ∈ U, w ∉ i '' standardCube) → IsOrientedPiece (oN.restrictOpens U) o j := by
  classical
  have hi := h.isOpenEmbedding
  have hC := h.isTopologicalManifold_outside
  have hN : IsTopologicalManifold 3 N := isTopologicalManifold_of_chartedSpace
  have := regularSpace_of_manifold hN
  have := hC.t2Space
  obtain ⟨oT, hoT⟩ := exists_isOrientedPiece_id oN
  obtain ⟨T, hTs, hTr, hT⟩ := exists_topMirror
  set m := h.outsideParam
  have hne : Nonempty ↥(i '' openCube)ᶜ := h.nonempty_outside.to_subtype
  let φ : N → ↥(i '' openCube)ᶜ := fun x =>
    if hx : x ∈ (i '' openCube)ᶜ then ⟨x, hx⟩ else Classical.choice hne
  have hφ : ∀ x ∈ (i '' openCube)ᶜ, (φ x : N) = x := fun x hx => by
    simp only [φ, dif_pos hx]
  let U₀ : Set N := (i '' standardCube)ᶜ
  have hU₀ : IsOpen U₀ := h.isClosed_image_standardCube.isOpen_compl
  have hsub : U₀ ⊆ (i '' openCube)ᶜ := compl_subset_compl.2 (image_mono fun x hx =>
    (mem_openCube_iff.1 hx).1)
  -- the inclusion of what is outside the cube
  have hφU : IsOpenEmbedding (U₀.domRestrict φ) := by
    have he : Subtype.val ∘ U₀.domRestrict φ = (Subtype.val : U₀ → N) :=
      funext fun x => hφ x (hsub x.2)
    have hc : Continuous (U₀.domRestrict φ) :=
      continuous_induced_rng.2 (he ▸ continuous_subtype_val)
    refine ⟨IsEmbedding.of_comp hc continuous_subtype_val (he ▸ IsEmbedding.subtypeVal), ?_⟩
    have hr : range (U₀.domRestrict φ) = Subtype.val ⁻¹' U₀ := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact mem_preimage.2 ((hφ y (hsub y.2)).symm ▸ y.2 : ((φ y : ↥(i '' openCube)ᶜ) : N) ∈ U₀)
      · intro hx
        exact ⟨⟨x, hx⟩, Subtype.ext (hφ x x.2)⟩
    rw [hr]
    exact hU₀.preimage continuous_subtype_val
  have hint : φ '' U₀ = manifoldInterior 3 ↥(i '' openCube)ᶜ := by
    ext x
    rw [h.mem_manifoldInterior_outside_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hφ y (hsub hy)]
      exact hy
    · intro hx
      exact ⟨x, hx, Subtype.ext (hφ x x.2)⟩
  obtain ⟨ν, hν⟩ := exists_carries hU₀ hφU (localClass oT)
  have hfam : IsFamilyOn ν (manifoldInterior 3 ↥(i '' openCube)ᶜ) := by
    rw [← hint]
    exact ((isFamilyOn_localClass oT hN).mono hU₀ fun x _ =>
      mem_manifoldInterior_of_chartedSpace x).image hφU hν
  obtain ⟨o, ho⟩ := LocalDegree.exists_orientation hC hfam
  have hcar : ∀ x ∈ U₀, Carries (localClass oT) (localClass o) φ x := fun x hx =>
    (hν x hx).congr_target (ho _ (hint.subset (mem_image_of_mem φ hx))).symm
  have hpres : oT.PreservesOn o φ U₀ :=
    (preservesOn_iff hN hC hU₀ hφU).2 fun x hx _ => hcar x hx
  refine ⟨o, preservesBoundaryOrientation_iff.2 ⟨φ ∘ i ∘ T, ?_, fun q hq => ?_⟩,
    fun U j hj hU => ?_⟩
  · -- the patch
    have hout : ∀ q ∈ patchBox, i (T q) ∈ (i '' openCube)ᶜ := fun q hq ⟨p, hp, e⟩ => by
      obtain rfl := hi.injective e
      have h2 := hp.2.2
      rw [(hT q).2.2] at h2
      linarith [(abs_lt.1 h2).2, hq.2.2.2]
    have he : Subtype.val ∘ patchBox.domRestrict (φ ∘ i ∘ T) = (i ∘ T) ∘ Subtype.val :=
      funext fun x => hφ _ (hout x x.2)
    have hc : Continuous (patchBox.domRestrict (φ ∘ i ∘ T)) :=
      continuous_induced_rng.2 (he ▸ (hi.continuous.comp T.continuous).comp continuous_subtype_val)
    refine ⟨continuousOn_iff_continuous_domRestrict.2 hc, ⟨IsEmbedding.of_comp hc
      continuous_subtype_val (he ▸ (hi.isEmbedding.comp T.isEmbedding).comp IsEmbedding.subtypeVal),
      ?_⟩, fun p q h2 hpq => ?_⟩
    · have hO : IsOpen {p : Space | p 0 ∈ Ioo (-1) 1 ∧ p 1 ∈ Ioo (1 / 2) 1 ∧ p 2 ∈ Ioo 0 2} :=
        (isOpen_Ioo.preimage (continuous_coord 0)).inter
          ((isOpen_Ioo.preimage (continuous_coord 1)).inter
            (isOpen_Ioo.preimage (continuous_coord 2)))
      have hr : range (patchBox.domRestrict (φ ∘ i ∘ T)) = Subtype.val ⁻¹'
          (i '' {p : Space | p 0 ∈ Ioo (-1) 1 ∧ p 1 ∈ Ioo (1 / 2) 1 ∧ p 2 ∈ Ioo 0 2}) := by
        ext x
        constructor
        · rintro ⟨q, rfl⟩
          refine ⟨T q, ?_, (hφ _ (hout q q.2)).symm⟩
          obtain ⟨h0, h1, h2⟩ := hT q
          refine ⟨h0 ▸ q.2.1, h1 ▸ q.2.2.1, ?_⟩
          rw [h2]
          exact ⟨by linarith [q.2.2.2.2], by linarith [q.2.2.2.1]⟩
        · rintro ⟨p, ⟨h0, h1, h2⟩, e⟩
          have hp2 : 1 ≤ p 2 := by
            by_contra hlt
            exact x.2 ⟨p, ⟨abs_lt.2 h0, abs_lt.2 ⟨by linarith [h1.1], h1.2⟩,
              abs_lt.2 ⟨by linarith [h2.1], not_le.1 hlt⟩⟩, e⟩
          have hTT : T (T p) = p := by
            ext k
            fin_cases k <;> simp [hT]
          have hq : T p ∈ patchBox := by
            obtain ⟨k0, k1, k2⟩ := hT p
            refine ⟨k0.symm ▸ h0, k1.symm ▸ h1, ?_⟩
            rw [k2]
            exact ⟨by linarith [h2.2], by linarith⟩
          refine ⟨⟨T p, hq⟩, Subtype.ext ?_⟩
          show ((φ (i (T (T p))) : ↥(i '' openCube)ᶜ) : N) = x
          rw [hφ _ (hout _ hq), hTT, e]
      rw [hr]
      exact (hi.isOpenMap _ hO).preimage continuous_subtype_val
    · refine Subtype.ext ?_
      show i p = φ (i (T q))
      rw [hφ _ (hout q q.2), hpq]
      refine congrArg i ?_
      ext k
      fin_cases k
      · exact (hT q).1.symm
      · exact (hT q).2.1.symm
      · refine Eq.trans ?_ (hT q).2.2.symm
        show (q : Space) 2 = _
        rw [h2]
        norm_num
  · have hTq : i (T q) ∈ U₀ := fun ⟨p, hp, e⟩ => by
      obtain rfl := hi.injective e
      have h2 := hp.2.2
      rw [(hT q).2.2] at h2
      linarith [(abs_le.1 h2).2, hq.2.2.2]
    have h1 : Carries spaceClass (localClass oT) (id ∘ (i ∘ T)) q := by
      refine hoT.carries_comp isOpen_univ (mem_univ q)
        (hi.continuous.comp T.continuous).continuousOn (hi.injective.comp T.injective).injOn ?_ ?_
      · exact (h.contMDiff.comp hTs.contMDiff).mdifferentiableAt (by simp)
      · exact (Manifold.Orientation.preservesAt_neg_left_iff.2 (h.reverses (T q))).comp (hTr q)
          (h.contMDiff.mdifferentiableAt (by simp)) (hTs.contMDiff.mdifferentiableAt (by simp))
    exact h1.comp (hcar _ hTq)
  · have h1 := hoT.push hN hC hU₀ hφU hpres (U := U) hU
    have h2 : (fun w : U => φ (id (w : N))) = j := funext fun w => Subtype.ext
      ((hφ w (hsub (hU w w.2))).trans (hj w).symm)
    rwa [h2] at h1

end

variable [T2Space N] [SecondCountableTopology N] [CompactSpace N] [ConnectedSpace N]

/-- **The punctured manifold**: the cobordism outside the open cube of a ball. -/
def puncture (h : IsReversedBall oN i) : Cobordism 0 0 where
  carrier := ↥(i '' openCube)ᶜ
  isTopologicalManifold := h.isTopologicalManifold_outside
  compactSpace := isCompact_iff_compactSpace.1 h.isOpen_image_openCube.isClosed_compl.isCompact
  connectedSpace := by
    have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace Space N
    exact isConnected_iff_connectedSpace.1 ⟨h.nonempty_outside,
      isPreconnected_compl_image_openCube h.isOpenEmbedding⟩
  orientation := h.exists_orientation.choose
  param := h.outsideParam
  isEmbedding_param := IsEmbedding.of_comp h.outsideParam.continuous continuous_subtype_val
    (h.isOpenEmbedding.isEmbedding.comp IsEmbedding.subtypeVal)
  range_param := h.range_outsideParam
  preservesBoundaryOrientation := h.exists_orientation.choose_spec.1

/-- A smooth open part of the manifold outside the cube is a piece of the punctured manifold. -/
theorem isOrientedPiece_puncture (h : IsReversedBall oN i) (U : Opens N)
    (hU : ∀ w ∈ U, w ∉ i '' standardCube) {j : U → h.puncture.carrier}
    (hj : ∀ w, (j w : ↥(i '' openCube)ᶜ).1 = w) :
    IsOrientedPiece (oN.restrictOpens U) h.puncture.orientation j :=
  h.exists_orientation.choose_spec.2 U j hj hU

variable {N' : Type} [TopologicalSpace N'] [ChartedSpace Space N'] [IsManifold (𝓡 3) ∞ N']
  {oN' : Manifold.Orientation (𝓡 3) N'} {i' : Space → N'} [T2Space N'] [SecondCountableTopology N']
  [CompactSpace N'] [ConnectedSpace N']

/-- A homeomorphism which matches the cubes matches the punctured manifolds. -/
theorem equivalent_puncture_of_homeomorph (h : IsReversedBall oN i) (h' : IsReversedBall oN' i')
    (Φ : N ≃ₜ N') (hΦ : ∀ p ∈ standardCube, Φ (i p) = i' p) :
    h.puncture.Equivalent h'.puncture := by
  have hsub : openCube ⊆ standardCube := fun p hp => (mem_openCube_iff.1 hp).1
  have him : ∀ x, x ∈ (i '' openCube)ᶜ ↔ Φ x ∈ (i' '' openCube)ᶜ := fun x => by
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (hΦ p (hsub hp)).symm⟩
    · rintro ⟨p, hp, e⟩
      exact ⟨p, hp, Φ.injective ((hΦ p (hsub hp)).trans e)⟩
  refine Cobordism.equivalent_of_homeomorph (M := h.puncture) (N := h'.puncture)
    (Φ.subtype him) fun p => Subtype.ext ?_
  exact hΦ p (mem_modelSurface_zero.1 p.2).1

/-- **Independence of the ball**: two balls of a connected closed manifold give equivalent
cobordisms. -/
theorem equivalent_puncture {i' : Space → N} (h : IsReversedBall oN i)
    (h' : IsReversedBall oN i') : h.puncture.Equivalent h'.puncture := by
  obtain ⟨g, -, -, hg⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected (-oN) isOpen_univ
    isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (h.smul two_pos).isLocalDiffeomorph (h.smul two_pos).injective (h.smul two_pos).reverses
    (fun _ => mem_univ _) (h'.smul two_pos).isLocalDiffeomorph (h'.smul two_pos).injective
    (h'.smul two_pos).reverses fun _ => mem_univ _
  refine h.equivalent_puncture_of_homeomorph h' g.toHomeomorph fun p hp => ?_
  have hp' : (1 / 2 : ℝ) • p ∈ closedBall (0 : Space) 1 := by
    have h3 : ‖p‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      linarith [(sq_le_one_iff_abs_le_one _).2 hp.1, (sq_le_one_iff_abs_le_one _).2 hp.2.1,
        (sq_le_one_iff_abs_le_one _).2 hp.2.2]
    rw [mem_closedBall_zero_iff, norm_smul]
    norm_num
    linarith [abs_le_of_sq_le_sq' h3 two_pos.le]
  have := hg _ hp'
  rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at this

end IsReversedBall

end FurtherTheorems.HomologySphereFiltration

end
