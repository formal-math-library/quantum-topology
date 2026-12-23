/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SpaceMap
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionRaise

/-!
# The part of a web over an open face in half-space coordinates

The part of a web of the thickened surface over an open face is a web over the open half-space, and
isotopies with compact support there move the web of the surface.

## Main definitions and results

* `FurtherTheorems.SLnInjective.pullFrames`: the oriented framed points of a web in coordinates.
* `FurtherTheorems.SLnInjective.isHalfWeb_pullFrames`: they are a web over the half-space.
* `FurtherTheorems.SLnInjective.exists_isotopic_moved`: isotopies over the half-space move webs.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.WebPicture Skein.FramedWeb Manifold Function

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S} {φ : Space → S × ℝ}
  {Q : Set Space} {W : FramedWeb (𝓡∂ 2) S n}

namespace IsOrientedChart

/-- The differentials of an oriented chart are bijective. -/
theorem bijective_mfderiv (h : IsOrientedChart o φ Q) {p : Space} (hp : p ∈ Q) :
    Bijective (mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ p) := by
  obtain ⟨A, hA, -⟩ := h.preservesAt p hp
  have : (mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ p : _ → _) = A := funext fun v => (hA v).symm
  rw [this]
  exact A.bijective

/-- An oriented chart is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt (h : IsOrientedChart o φ Q) {p : Space} (hp : p ∈ Q) :
    IsLocalDiffeomorphAt (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ φ p := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint ?_
    (h.bijective_mfderiv hp)
  filter_upwards [h.isOpen.mem_nhds hp] with y hy
  exact h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hy)

/-- The inverse of an oriented chart is smooth. -/
theorem contMDiffAt_invFunOn (h : IsOrientedChart o φ Q) {p : Space} (hp : p ∈ Q) :
    ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (invFunOn φ Q) (φ p) :=
  (isLocalDiffeomorphAt_invFunOn h.isOpen h.injOn hp (h.isLocalDiffeomorphAt hp)).contMDiffAt

/-- The image of an open set under an oriented chart is open. -/
theorem isOpen_image (h : IsOrientedChart o φ Q) {B : Set Space} (hB : IsOpen B) (hBQ : B ⊆ Q) :
    IsOpen (φ '' B) :=
  isOpen_image_of_isLocalDiffeomorphAt hB fun _ hp => h.isLocalDiffeomorphAt (hBQ hp)

/-- The map on pairs of tangent vectors of an oriented chart is injective. -/
theorem injOn_tangentPairMap (h : IsOrientedChart o φ Q) :
    InjOn (tangentPairMap (J := 𝓡 3) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ) (pairsOver Q) := by
  rintro ⟨p, u, v⟩ hp ⟨q, u', v'⟩ hq he
  obtain rfl : p = q := h.injOn hp hq (congrArg Sigma.fst he)
  have h1 := eq_of_heq (Sigma.mk.inj he).2
  exact tangentPair_ext rfl ((h.bijective_mfderiv hp).1 (congrArg Prod.fst h1))
    ((h.bijective_mfderiv hp).1 (congrArg Prod.snd h1))

/-- The points with coordinates are interior points of the surface. -/
theorem fst_mem_interior (h : IsOrientedChart o φ Q) {p : Space} (hp : p ∈ Q) :
    (φ p).1 ∈ (𝓡∂ 2).interior S := by
  have h1 := ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hp)).mdifferentiableAt
    (by simp)).isInteriorPoint_of_surjective_mfderiv (h.bijective_mfderiv hp).2
      BoundarylessManifold.isInteriorPoint
  have h2 : φ p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).interior (S × ℝ) := h1
  rw [ModelWithCorners.interior_prod] at h2
  exact h2.1

/-- The coordinates of the point with given coordinates. -/
theorem invFunOn_apply (h : IsOrientedChart o φ Q) {p : Space} (hp : p ∈ Q) :
    invFunOn φ Q (φ p) = p :=
  h.injOn (invFunOn_mem ⟨p, hp, rfl⟩) hp (invFunOn_eq ⟨p, hp, rfl⟩)

end IsOrientedChart

/-- The oriented framed points of the web `W` in the coordinates `φ`. -/
def pullFrames (φ : Space → S × ℝ) (Q : Set Space) (W : FramedWeb (𝓡∂ 2) S n) :
    Set (TangentPair (𝓡 3) Space) :=
  {x | x.1 ∈ Q ∧ tangentPairMap φ x ∈ W.frames}

/-- The points of a web in coordinates. -/
theorem fst_image_pullFrames (h : IsOrientedChart o φ Q) :
    Sigma.fst '' pullFrames φ Q W = {p | p ∈ Q ∧ φ p ∈ W.carrier} := by
  ext p
  constructor
  · rintro ⟨x, ⟨hx, hxW⟩, rfl⟩
    exact ⟨hx, _, hxW, rfl⟩
  · rintro ⟨hp, y, hy, hyp⟩
    obtain ⟨q, u, v⟩ := y
    obtain rfl : q = φ p := hyp
    obtain ⟨u', hu⟩ := (h.bijective_mfderiv hp).2 u
    obtain ⟨v', hv⟩ := (h.bijective_mfderiv hp).2 v
    refine ⟨⟨p, u', v'⟩, ⟨hp, ?_⟩, rfl⟩
    have : tangentPairMap (J := 𝓡 3) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ ⟨p, u', v'⟩ = ⟨φ p, u, v⟩ :=
      tangentPair_ext rfl hu hv
    rwa [this]

/-- The picture of a web in coordinates. -/
theorem hasPicture_pullFrames (h : IsOrientedChart o φ Q) (W : FramedWeb (𝓡∂ 2) S n) :
    W.HasPicture φ Q (pullFrames φ Q W) {p | p ∈ Q ∧ φ p ∈ W.vertices} fun _ => ∅ := by
  refine ⟨?_, ?_, fun k => ?_⟩
  · ext ⟨q, u, v⟩
    constructor
    · rintro ⟨hx, p, hp, rfl⟩
      obtain ⟨u', rfl⟩ := (h.bijective_mfderiv hp).2 u
      obtain ⟨v', rfl⟩ := (h.bijective_mfderiv hp).2 v
      exact ⟨⟨p, u', v'⟩, ⟨⟨hp, hx⟩, hp⟩, rfl⟩
    · rintro ⟨x, ⟨⟨hx, hxW⟩, -⟩, he⟩
      rw [← he]
      exact ⟨hxW, mem_image_of_mem _ hx⟩
  · ext q
    constructor
    · rintro ⟨hq, p, hp, rfl⟩
      exact ⟨p, ⟨⟨hp, hq⟩, hp⟩, rfl⟩
    · rintro ⟨p, ⟨⟨hp, hpW⟩, -⟩, rfl⟩
      exact ⟨hpW, mem_image_of_mem _ hp⟩
  · rw [empty_inter, image_empty, eq_empty_iff_forall_notMem]
    rintro _ ⟨hq, p, hp, rfl⟩
    exact disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S)) (h.fst_mem_interior hp)
      (W.states_subset hq).2

/-- A picture of a web in coordinates determines the oriented framed points there. -/
theorem pullFrames_inter_pairsOver (h : IsOrientedChart o φ Q) {B : Set Space}
    {A : Set (TangentPair (𝓡 3) Space)} (hBQ : B ⊆ Q)
    (hW : W.frames ∩ pairsOver (φ '' B) = tangentPairMap φ '' (A ∩ pairsOver B)) :
    pullFrames φ Q W ∩ pairsOver B = A ∩ pairsOver B := by
  ext x
  constructor
  · rintro ⟨⟨hx, hxW⟩, hxB⟩
    obtain ⟨y, hy, hyx⟩ := hW.subset ⟨hxW, mem_image_of_mem _ hxB⟩
    rwa [← h.injOn_tangentPairMap (hBQ hy.2) hx hyx]
  · rintro hx
    exact ⟨⟨hBQ hx.2, (hW.symm.subset (mem_image_of_mem _ hx)).1⟩, hx.2⟩

/-- The points of a web in coordinates have dimension at most one. -/
theorem dimH_pullFrames_le (h : IsOrientedChart o φ Q) :
    dimH (Sigma.fst '' pullFrames φ Q W) ≤ 1 := by
  obtain ⟨nC, nE, c, e, s, hp, hf, -⟩ := W.exists_param
  let g : S × ℝ → Space := invFunOn φ Q
  have key : ∀ (γ : ℝ → S × ℝ) (T : Set ℝ), Convex ℝ T →
      ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ γ T →
        dimH ((g ∘ γ) '' {t ∈ T | γ t ∈ φ '' Q}) ≤ 1 := by
    intro γ T hT hγ
    refine (dimH_image_le_of_locally_lipschitzOn fun t ht => ?_).trans
      ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)
    obtain ⟨ht, p, hp, hpt⟩ := ht
    have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (g ∘ γ) T t := by
      have h2 := h.contMDiffAt_invFunOn hp
      rw [hpt] at h2
      exact h2.comp_contMDiffWithinAt t (hγ t ht)
    obtain ⟨K, U, hU, hK⟩ := (h1.contDiffWithinAt.of_le (by simp)).exists_lipschitzOnWith hT
    exact ⟨K, U, nhdsWithin_mono t (fun x hx => hx.1) hU, hK⟩
  have hsub : Sigma.fst '' pullFrames φ Q W ⊆
      (⋃ i, (g ∘ fun t => (c i t).proj) '' {t ∈ univ | (c i t).proj ∈ φ '' Q}) ∪
        ⋃ j, (g ∘ fun t => (e j t).proj) '' {t ∈ Icc 0 1 | (e j t).proj ∈ φ '' Q} := by
    rw [fst_image_pullFrames h]
    rintro p ⟨hpQ, hpW⟩
    have hgp : g (φ p) = p := h.invFunOn_apply hpQ
    rcases (mem_carrier_iff_of_frames_eq hf).1 hpW with ⟨i, t, ht⟩ | ⟨j, t, ht, hjt⟩
    · exact .inl (mem_iUnion.2 ⟨i, t, ⟨mem_univ t, ht ▸ mem_image_of_mem _ hpQ⟩, by
        rw [comp_apply, ht, hgp]⟩)
    · exact .inr (mem_iUnion.2 ⟨j, t, ⟨ht, hjt ▸ mem_image_of_mem _ hpQ⟩, by
        rw [comp_apply, hjt, hgp]⟩)
  refine (dimH_mono hsub).trans ?_
  rw [dimH_union, dimH_iUnion, dimH_iUnion]
  exact max_le (iSup_le fun i => key _ _ convex_univ (hp.1 i).1.1)
    (iSup_le fun j => key _ _ (convex_Icc 0 1) (hp.2.1 j).1.1)

/-- A vertex with straight edges has straight edges in coordinates. -/
theorem isLinearNear_pullFrames (h : IsOrientedChart o φ Q) (hlin : HasLinearVertices o W)
    {p : Space} (hp : p ∈ Q) (hpW : φ p ∈ W.vertices) :
    IsLinearNear n (pullFrames φ Q W) p := by
  obtain ⟨b, ψ, r, ⟨hψ, hψo, hψi⟩, hψ0, hr, hr1, hpic, -⟩ := hlin _ hpW
  have hO : IsOpen (ψ ⁻¹' (φ '' Q)) := (h.isOpen_image h.isOpen subset_rfl).preimage hψ.continuous
  obtain ⟨r', hr', hrO⟩ := Metric.isOpen_iff.1 hO 0 ⟨p, hp, hψ0.symm⟩
  let f : Space → Space := invFunOn φ Q ∘ ψ
  have hball : ∀ y ∈ Metric.ball (0 : Space) (min r r'), f y ∈ Q ∧ φ (f y) = ψ y := fun y hy => by
    have h1 : ψ y ∈ φ '' Q := hrO (Metric.ball_subset_ball (min_le_right _ _) hy)
    exact ⟨invFunOn_mem h1, invFunOn_eq h1⟩
  have hbr : Metric.ball (0 : Space) (min r r') ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hstd : Metric.ball (0 : Space) r ⊆ standardBall := fun y hy k => by
    have h1 := (PiLp.norm_apply_le y k).trans_lt (mem_ball_zero_iff.1 hy)
    rw [Real.norm_eq_abs] at h1
    linarith
  have hf : ∀ y ∈ Metric.ball (0 : Space) (min r r'), ContDiffAt ℝ ∞ f y := fun y hy => by
    obtain ⟨h1, h2⟩ := hball y hy
    have h3 := h.contMDiffAt_invFunOn h1
    rw [h2] at h3
    exact (h3.comp y (hψ y)).contDiffAt
  have hev : ∀ y ∈ Metric.ball (0 : Space) (min r r'), φ ∘ f =ᶠ[𝓝 y] ψ := fun y hy =>
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz => (hball z hz).2
  have hφd : ∀ q ∈ Q, MDifferentiableAt (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ q := fun q hq =>
    (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hq)).mdifferentiableAt (by simp)
  have hfd : ∀ y ∈ Metric.ball (0 : Space) (min r r'), MDifferentiableAt (𝓡 3) (𝓡 3) f y :=
    fun y hy => ((hf y hy).differentiableAt (by simp)).mdifferentiableAt
  have hmap : ∀ u : TangentPair (𝓡 3) Space, u.1 ∈ Metric.ball (0 : Space) (min r r') →
      tangentPairMap (J := 𝓡 3) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ
        (tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) f u) = tangentPairMap ψ u := fun u hu => by
    rw [← tangentPairMap_comp_apply (hφd _ (hball _ hu).1) (hfd _ hu)]
    exact tangentPairMap_congr (hev _ hu)
  refine ⟨b, f, min r r', lt_min hr hr', fun y hy => (hf y hy).contDiffWithinAt,
    fun y hy z hz he => ?_, fun y hy => ?_, ?_, ?_⟩
  · have h1 : ψ y = ψ z := by rw [← (hball y hy).2, ← (hball z hz).2, he]
    exact hψi (hstd (hbr hy)) (hstd (hbr hz)) h1
  · exact Lasagna.det_fderiv_pos_of_preservesAt (Orientation.PreservesAt.of_comp_left (g := φ)
      (h.preservesAt _ (hball y hy).1) ((hψo y).congr_of_eventuallyEq (hev y hy).symm)
      (hφd _ (hball y hy).1) (hfd y hy))
  · show invFunOn φ Q (ψ 0) = p
    rw [hψ0, h.invFunOn_apply hp]
  · ext x
    constructor
    · rintro ⟨⟨hxQ, hxW⟩, y, hy, hyx⟩
      obtain ⟨u, ⟨hu, hur⟩, hux⟩ := hpic.subset ⟨hxW, y, hbr hy, by
        rw [← (hball y hy).2, hyx]
        rfl⟩
      have huy : u.1 = y := by
        refine hψi (hstd hur) (hstd (hbr hy)) ((congrArg Sigma.fst hux).trans ?_)
        rw [← (hball y hy).2, hyx]
        rfl
      refine ⟨u, ⟨hu, show u.1 ∈ _ from huy ▸ hy⟩, h.injOn_tangentPairMap ?_ hxQ ?_⟩
      · exact (hball _ (huy ▸ hy)).1
      · rw [hmap u (huy ▸ hy), hux]
    · rintro ⟨u, ⟨hu, hur⟩, rfl⟩
      refine ⟨⟨(hball _ hur).1, ?_⟩, mem_image_of_mem _ hur⟩
      rw [hmap u hur]
      exact (hpic.symm.subset ⟨u, ⟨hu, hbr hur⟩, rfl⟩).1

/-- **The part of a web over an open face**, in half-space coordinates. -/
theorem isHalfWeb_pullFrames (h : IsOrientedChart o φ {p | 0 < p 0})
    (hcl : ∀ η > 0, IsClosed (φ '' {p | η ≤ p 0})) (hlin : HasLinearVertices o W) :
    IsHalfWeb n (pullFrames φ {p | 0 < p 0} W) {p | 0 < p 0 ∧ φ p ∈ W.vertices} := by
  refine ⟨fun x hx => hx.1, fun η hη => ?_, dimH_pullFrames_le h, ?_, ?_, fun p hp =>
    isLinearNear_pullFrames h hlin hp.1 hp.2⟩
  · have h1 : Sigma.fst '' pullFrames φ {p | 0 < p 0} W ∩ {p | η ≤ p 0} =
        invFunOn φ {p | 0 < p 0} '' (W.carrier ∩ φ '' {p | η ≤ p 0}) := by
      rw [fst_image_pullFrames h]
      ext p
      constructor
      · rintro ⟨⟨hp, hpW⟩, hpη⟩
        exact ⟨φ p, ⟨hpW, mem_image_of_mem _ hpη⟩, h.invFunOn_apply hp⟩
      · rintro ⟨_, ⟨hpW, p, hp, rfl⟩, rfl⟩
        have hp0 : 0 < p 0 := hη.trans_le hp
        rw [h.invFunOn_apply hp0]
        exact ⟨⟨hp0, hpW⟩, hp⟩
    rw [h1]
    refine ((isCompact_carrier W).inter_right (hcl η hη)).image_of_continuousOn ?_
    rintro _ ⟨-, p, hp, rfl⟩
    exact (h.contMDiffAt_invFunOn (hη.trans_le hp)).continuousAt.continuousWithinAt
  · rw [fst_image_pullFrames h]
    exact fun p hp => ⟨hp.1, W.vertices_subset_carrier hp.2⟩
  · refine Finite.of_finite_image (f := φ) (W.finite_vertices.subset ?_)
      (h.injOn.mono fun p hp => hp.1)
    rintro _ ⟨p, hp, rfl⟩
    exact hp.2

/-- **Isotopies over the half-space move webs.** -/
theorem exists_isotopic_moved [T2Space S] (h : IsOrientedChart o φ {p | 0 < p 0})
    {A' : Set (TangentPair (𝓡 3) Space)} {V' : Set Space}
    (hm : IsMoved (pullFrames φ {p | 0 < p 0} W) {p | 0 < p 0 ∧ φ p ∈ W.vertices} A' V') :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ AgreeOutside (φ '' {p | 0 < p 0}) W W' ∧
      W'.HasPicture φ {p | 0 < p 0} A' V' fun _ => ∅ := by
  obtain ⟨Θ, hΘ, rfl, rfl⟩ := hm
  obtain ⟨K, hK, hKQ, hid⟩ := hΘ.2.2.2
  obtain ⟨L, hL, hKL, hLQ⟩ := exists_compact_between hK h.isOpen hKQ
  have hmaps : ∀ s, ∀ p ∈ K, Θ s p ∈ K := fun s p hp => by
    by_contra hn
    have h1 : Θ s p = p := (hΘ.bijective s).1 (hid s _ hn)
    exact hn (h1.symm ▸ hp)
  obtain ⟨W', hW, -, hag, hpic⟩ := exists_isotopic_germ (O := interior L) (C := K) (U := univ)
    (f := Θ) h isOpen_interior (hL.isBounded.subset interior_subset)
    ((closure_minimal interior_subset hL.isClosed).trans hLQ) hK.isClosed hKL W isOpen_univ
    (fun _ _ _ => mem_univ _) hΘ.1.contDiffOn (fun p _ => hΘ.2.1 p) hid
    (fun s _ => (hΘ.bijective s).1.injOn) (fun s _ p _ _ => hΘ.bijective_fderiv s p)
    fun s _ p hp _ => hKL (hmaps s p hp)
  have hLQ' : interior L ⊆ {p : Space | 0 < p 0} := interior_subset.trans hLQ
  refine ⟨W', hW, agreeOutside_mono hag (image_mono hLQ'), ?_⟩
  have h1 := hpic _ hLQ' subset_rfl _ _ (hasPicture_pullFrames h W)
  rwa [inter_eq_left.2 (show pullFrames φ {p | 0 < p 0} W ⊆ pairsOver {p : Space | 0 < p 0} from
    fun x hx => hx.1), inter_eq_left.2 (show {p : Space | p ∈ {p | 0 < p 0} ∧ φ p ∈ W.vertices} ⊆
      {p | 0 < p 0} from fun p hp => hp.1)] at h1

end FurtherTheorems.SLnInjective
