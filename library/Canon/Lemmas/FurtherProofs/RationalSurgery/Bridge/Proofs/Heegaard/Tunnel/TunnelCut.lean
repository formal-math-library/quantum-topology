/-
A closed tube with the branches of the saddles outside it as tunnels has a handlebody exterior.
-/
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Bridge.Proofs.Heegaard.Tunnel.BranchParam
import Canon.Bridge.Proofs.Heegaard.Tunnel.TubeFlow
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedMap
import Canon.Lemmas.Manifold3.StabilisationImage
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.TunnelFilling.Splitting
import Canon.Lemmas.FurtherProofs.SmallFacts.Proofs.FlowMovable

/-!
# Tunnels from the saddles of a flow

The saddles of index one outside a tube which a flow crosses outwards give charts of tunnels: the
branches into each saddle run from the saddle to the tube. The flow crosses the boundary of the
tube with these tunnels outwards, so the exterior is a side of a Heegaard splitting.

## Main results

* `Bridge.isSmoothHandlebody_compl_of_isCutBy`: the side above a cut of a flow is a handlebody;
* `Bridge.exists_tunnelCharts`: the charts of the tunnels.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace FurtherProofs.RationalSurgery.Bridge

open _root_.Bridge
open Canon _root_.Manifold3 _root_.Manifold3.TunnelFilling
  FurtherProofs.RationalSurgery.Manifold3.TunnelFilling

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Canon.ClosedOrientedManifold 3} {L : Knot.Link (𝓡 3) M.carrier 1}

/-- The zeros below the cut given by a middle surface are those of index at most one. -/
theorem mem_lowSide_iff_of_mem_zeros {H : HeegaardFlow M} (m : H.MiddleSurface) {i : ℕ}
    {p : M.carrier} (hp : p ∈ H.zeros i) : p ∈ m.lowSide ↔ i ≤ 1 := by
  refine ⟨fun hmem => ?_, fun h => .inl ?_⟩
  · by_contra! h
    have h3 := H.le_three_of_mem_zeros hp
    have hhigh : p ∈ H.highGraph := by
      interval_cases i
      exacts [.inr ⟨p, hp, LinearZeroFlow.tendsto_atBot_self hp⟩, .inl hp]
    rcases hmem with hl | ⟨z, -, hz⟩
    · exact disjoint_left.1 (LinearZeroFlow.disjoint_lowGraph_highGraph H.hasBranchesToExtrema)
        hl hhigh
    · exact m.mem_lowGraph_union_highGraph_iff.1 (.inr hhigh) ⟨z, hz⟩
  · interval_cases i
    exacts [.inl hp, .inr ⟨p, hp, LinearZeroFlow.tendsto_atTop_self hp⟩]

/-- The side above a cut of a flow with branches to extrema is a smooth handlebody, whose genus is
that of the flow. -/
theorem isSmoothHandlebody_compl_of_isCutBy [ConnectedSpace M.carrier] {H : LinearZeroFlow M}
    {k : M.carrier → ℝ} (hk : H.IsCutBy k) (hH : H.HasBranchesToExtrema) {g : ℕ}
    (hg : H.genus = g) : IsSmoothHandlebody g {x | 0 ≤ k x} := by
  obtain ⟨H', hH', hg'⟩ := hk.exists_heegaardFlow hH
  obtain ⟨m⟩ := H'.nonempty_middleSurface
  obtain ⟨f₀, k', -, -, hk', hset, -⟩ := m.exists_isSplittingSet
  have hmove : IsFlowMovable 3 {x | k x < 0} m.lowSide := by
    rw [← hset]
    refine hH'.cut.isFlowMovable H'.contMDiff_field H'.isFlow H'.exists_tendsto_atBot
      H'.exists_tendsto_atTop hk'.cut fun p hp => ?_
    obtain ⟨i, hi⟩ := H'.exists_mem_zeros p hp
    exact (hH'.neg_iff i p hi).trans ((mem_lowSide_iff_of_mem_zeros m hi).symm.trans
      (Set.ext_iff.1 hset p).symm)
  obtain ⟨f, -, hf⟩ := SmallFacts.exists_diffeomorph_of_isFlowMovable hmove
  have hnode : (⟨H', m⟩ : SplittingNode M).genus = g := by
    have := (⟨H', m⟩ : SplittingNode M).coe_genus.trans (hg'.trans hg)
    exact_mod_cast this
  have h := IsSmoothHandlebody.image
    (isSmoothHeegaardSplitting_node ⟨H', m⟩).isSmoothHandlebody_snd f.symm
  rw [hnode] at h
  rwa [show f.symm '' m.lowSideᶜ = {x | 0 ≤ k x} by
    rw [← hf, image_compl_eq (f := ⇑f.symm) f.symm.bijective, ← image_comp, show ⇑f.symm ∘
      ⇑f = id from
      funext f.symm_apply_apply, image_id]
    exact Set.ext fun x => (not_lt : ¬k x < 0 ↔ 0 ≤ k x)] at h

/-- The tunnel model is where this function is not positive. -/
def tunnelDefect (y : E3) : ℝ := 1 - y 2 ^ 2 - 2 * (1 - smoothTransition (y 0 ^ 2 + y 1 ^ 2))

/-- The tunnel model in terms of the function. -/
theorem mem_tunnelModel_iff {y : E3} : y ∈ tunnelModel ↔ tunnelDefect y ≤ 0 := by
  rw [tunnelModel, mem_ofPred_eq, tunnelDefect]
  constructor <;> intro h <;> linarith

/-- The function is smooth. -/
theorem contDiff_tunnelDefect : ContDiff ℝ ∞ tunnelDefect :=
  (contDiff_const.sub (by fun_prop)).sub (contDiff_const.mul (contDiff_const.sub
    (smoothTransition.contDiff.comp (by fun_prop))))

/-- The field of the branches increases the function along its zero level. -/
theorem fderiv_tunnelDefect_pos {y : E3} (hy : tunnelDefect y = 0) :
    0 < fderiv ℝ tunnelDefect y (branchField y) := by
  have hp : ∀ l : Fin 3, HasFDerivAt (fun y : E3 => y l)
      (EuclideanSpace.proj l : E3 →L[ℝ] ℝ) y := fun l =>
    (EuclideanSpace.proj l : E3 →L[ℝ] ℝ).hasFDerivAt
  set u := y 0 ^ 2 + y 1 ^ 2 with hu
  have hs := (smoothTransition.contDiff (n := 1)).differentiable (by simp) u
  have hcomp : HasFDerivAt (fun y : E3 => smoothTransition (y 0 ^ 2 + y 1 ^ 2)) _ y :=
    HasFDerivAt.comp (g := smoothTransition) (f := fun y : E3 => y 0 ^ 2 + y 1 ^ 2) y hs.hasFDerivAt
      (((hp 0).pow 2).add ((hp 1).pow 2))
  have hd : HasFDerivAt tunnelDefect _ y :=
    (((hp 2).pow 2).const_sub 1).sub ((hcomp.const_sub 1).const_mul 2)
  rw [hd.fderiv]
  simp only [branchField]
  simp
  have h0 : 0 ≤ deriv smoothTransition u := smoothTransition.monotone.deriv_nonneg
  by_cases hz : y 2 = 0
  · have hhalf : smoothTransition u = 1 / 2 := by
      rw [tunnelDefect, hz, ← hu] at hy
      linarith
    have hu0 : 0 < u := not_le.1 fun h => by
      rw [smoothTransition.zero_of_nonpos h] at hhalf; norm_num at hhalf
    have hu1 : u < 1 := not_le.1 fun h => by
      rw [smoothTransition.one_of_one_le h] at hhalf; norm_num at hhalf
    have := Canon.deriv_smoothTransition_pos hu0 hu1
    rw [hz]
    nlinarith
  · have := pow_two_pos_of_ne_zero hz
    nlinarith [mul_nonneg h0 (add_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 1)))]

/-- The closed cylinder of radius one about the segment. -/
def tunnelCylinder : Set E3 := {y | y 0 ^ 2 + y 1 ^ 2 ≤ 1 ∧ |y 2| ≤ 1}

/-- The cylinder lies in the cube. -/
theorem abs_le_one_of_mem_tunnelCylinder {y : E3} (hy : y ∈ tunnelCylinder) (k : Fin 3) :
    |y k| ≤ 1 := by
  fin_cases k
  · exact (sq_le_one_iff_abs_le_one _).1
      ((le_add_of_nonneg_right (sq_nonneg _)).trans hy.1 : y 0 ^ 2 ≤ 1)
  · exact (sq_le_one_iff_abs_le_one _).1
      ((le_add_of_nonneg_left (sq_nonneg _)).trans hy.1 : y 1 ^ 2 ≤ 1)
  · exact hy.2

/-- The cylinder is compact. -/
theorem isCompact_tunnelCylinder : IsCompact tunnelCylinder := by
  refine (isCompact_closedBall (0 : E3) 2).of_isClosed_subset
    ((isClosed_le (f := fun y : E3 => y 0 ^ 2 + y 1 ^ 2) (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun y : E3 => |y 2|) (by fun_prop) continuous_const)) fun y hy => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left two_pos.le,
    Fin.sum_univ_three]
  have h := (sq_le_one_iff_abs_le_one _).2 hy.2
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [hy.1]

open Classical in
/-- A tube in a connected closed oriented manifold has charts of tunnels such that the closure of
the complement of the tube with the tunnels is a handlebody of genus one more than their number,
and whose segments end at distinct points of the boundary torus. -/
theorem exists_tunnelCharts [ConnectedSpace M.carrier] (T : Knot.Tube L) :
    ∃ (t : ℕ) (φ : Fin t → E3 → M.carrier),
      (∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ i) ∧ Injective (φ i)) ∧
      Pairwise (fun i j => Disjoint (range (φ i)) (range (φ j))) ∧
      (∀ i, φ i ⁻¹' T.closedTube = {q | 1 ≤ |q 2|}) ∧
      IsSmoothHandlebody (t + 1) (closure (T.closedTube ∪ ⋃ i, φ i '' tunnelModel)ᶜ) := by
  obtain ⟨H, h, hH, hT, hcard⟩ := exists_linearZeroFlow_isTubeCut T
  set S := (H.zeros 1).erase (tubeZero T 1)
  set t := S.card
  set q : Fin t → M.carrier := fun i => S.equivFin.symm i
  have hq : ∀ i, q i ∈ H.zeros 1 := fun i =>
    Finset.mem_of_mem_erase (S.equivFin.symm i).2
  have hqS : ∀ i, q i ≠ tubeZero T 1 := fun i =>
    Finset.ne_of_mem_erase (S.equivFin.symm i).2
  have hne : ∀ {i p}, p ∈ H.zeros i → h p ≠ 0 := fun hp =>
    hT.cut.ne_zero_of_field_eq_zero (LinearZeroFlow.field_eq_zero hp)
  have hsrc : h (tubeZero T 0) < 0 := by
    have : tubeZero T 0 ∈ T.closedTube :=
      (tubeParam_mem_closedTube_iff T).2 (by simp [radialSq, axisPoint_apply])
    rw [hT.sublevel] at this
    exact lt_of_le_of_ne this (hne hT.source_mem)
  have hhq : ∀ i, 0 < h (q i) := fun i => lt_of_le_of_ne (not_lt.1 fun hneg =>
    (hT.eq_or_eq 1 _ (hq i) hneg).elim
      (fun e => LinearZeroFlow.ne_of_mem_zeros_zero_of_mem_zeros_one
      hT.source_mem (hq i) e.symm) (hqS i)) (hne (hq i)).symm
  have hcross : ∀ i x, x ≠ q i → Tendsto (fun t => H.flow t x) atTop (𝓝 (q i)) →
      x ∈ IsFlowCut.crossed H.flow h := fun i x hx hlim => by
    obtain ⟨p, hp, hbot⟩ := hH.1 x (q i) (hq i) hx hlim
    obtain rfl : p = tubeZero T 0 :=
      Finset.card_le_one.1 hcard.le p hp _ hT.source_mem
    exact (hT.cut.mem_crossed_iff H.isFlow (LinearZeroFlow.field_eq_zero hp)
      (LinearZeroFlow.field_eq_zero (hq i)) hbot hlim).2 ⟨hsrc, hhq i⟩
  choose φ₀ W₀ hφ₀ using fun i => exists_isBranchParam hT.cut (hq i) (hhq i) (hcross i)
  -- disjoint neighbourhoods of the segments
  have hK : ∀ i, IsCompact (φ₀ i '' axisSegment) := fun i =>
    isCompact_axisSegment.image_of_continuousOn
    fun y hy => ((hφ₀ i).isLocalDiffeomorphAt y
      ((hφ₀ i).segment_subset hy)).contMDiffAt.continuousAt.continuousWithinAt
  have hsep : ∀ i j, i ≠ j → SeparatedNhds (φ₀ i '' axisSegment) (φ₀ j '' axisSegment) := by
    intro i j hij
    refine SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (disjoint_left.2 ?_)
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact hij (S.equivFin.symm.injective (Subtype.ext
      (tendsto_nhds_unique ((hφ₀ i).tendsto_atTop a ha) (hab ▸ (hφ₀ j).tendsto_atTop b hb))))
  choose U V hU hV hKU hKV hUV using hsep
  set O : Fin t → Set M.carrier := fun i =>
    ⋂ (j : Fin t) (h : i ≠ j), U i j h ∩ V j i h.symm
  have hO : ∀ i, IsOpen (O i) := fun i =>
    isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun h => (hU i j h).inter (hV j i _)
  have hOd : ∀ i j, i ≠ j → Disjoint (O i) (O j) := fun i j hij =>
    (hUV i j hij).mono (fun x hx => (mem_iInter₂.1 hx j hij).1)
      (fun x hx => (mem_iInter₂.1 hx i hij.symm).2)
  choose φ₁ W hφ₁ hbox hinj hsub using fun i => (hφ₀ i).exists_thin (hO i)
    fun x hx => mem_iInter₂.2 fun j hj => ⟨hKU i j hj hx, hKV j i hj.symm hx⟩
  choose β hβ hβi hβW hβid hβside using fun i =>
    exists_compression (hφ₁ i).isOpen (hbox i)
  set φ : Fin t → E3 → M.carrier := fun i => φ₁ i ∘ β i
  have hside : ∀ i, ∀ y ∈ W i, φ₁ i y ∈ T.closedTube ↔ 1 ≤ |y 2| := fun i y hy => by
    rw [hT.sublevel]; exact (hφ₁ i).sublevel_iff y hy
  have hpre : ∀ i, φ i ⁻¹' T.closedTube = {q | 1 ≤ |q 2|} := fun i => Set.ext fun y =>
    (hside i _ (hβW i y)).trans (hβside i y)
  have hcylW : ∀ i, tunnelCylinder ⊆ W i := fun i y hy =>
    hbox i y (abs_le_one_of_mem_tunnelCylinder hy)
  -- the neighbourhood
  set N := T.closedTube ∪ ⋃ i, φ i '' tunnelModel with hNdef
  have hN : N = T.closedTube ∪ ⋃ i, φ₁ i '' (tunnelModel ∩ tunnelCylinder) := by
    refine subset_antisymm (union_subset subset_union_left (iUnion_subset fun i => ?_))
      (union_subset subset_union_left (iUnion_subset fun i => ?_))
    · rintro _ ⟨y, hy, rfl⟩
      by_cases hy2 : 1 ≤ |y 2|
      · exact .inl (show y ∈ φ i ⁻¹' T.closedTube from (hpre i).symm ▸ hy2)
      · have hp : y ∈ tunnelPiece := ⟨hy, not_le.1 hy2⟩
        refine .inr (mem_iUnion.2 ⟨i, y, ⟨hy, (sq_add_sq_lt_one_of_mem_tunnelPiece hp).le,
          (not_le.1 hy2).le⟩, ?_⟩)
        exact congrArg (φ₁ i) (hβid i hp).symm
    · rintro _ ⟨y, ⟨hy, hc⟩, rfl⟩
      by_cases hy2 : 1 ≤ |y 2|
      · exact .inl ((hside i y (hcylW i hc)).2 hy2)
      · exact .inr (mem_iUnion.2 ⟨i, y, hy, congrArg (φ₁ i) (hβid i ⟨hy, not_le.1 hy2⟩)⟩)
  have hTc : IsClosed T.closedTube := T.isCompact_closedTube.isClosed
  have hφc : ∀ i, ContinuousOn (φ₁ i) (W i) := fun i y hy =>
    ((hφ₁ i).isLocalDiffeomorphAt y hy).contMDiffAt.continuousAt.continuousWithinAt
  have hcyl : ∀ i, IsCompact (φ₁ i '' tunnelCylinder) := fun i =>
    isCompact_tunnelCylinder.image_of_continuousOn ((hφc i).mono (hcylW i))
  have hmodel : IsClosed (tunnelModel : Set E3) := by
    rw [show (tunnelModel : Set E3) = {y | tunnelDefect y ≤ 0} from
      Set.ext fun y => mem_tunnelModel_iff]
    exact isClosed_le contDiff_tunnelDefect.continuous continuous_const
  have hNc : IsClosed N := by
    rw [hN]
    exact hTc.union (isClosed_iUnion_of_finite fun i => ((isCompact_tunnelCylinder.inter_left
      hmodel).image_of_continuousOn ((hφc i).mono (inter_subset_right.trans (hcylW i)))).isClosed)
  have hiff : ∀ i, ∀ y ∈ W i, φ₁ i y ∈ N ↔ tunnelDefect y ≤ 0 := by
    intro i y hy
    rw [hN, ← mem_tunnelModel_iff]
    constructor
    · rintro (h1 | h1)
      · rw [tunnelModel_eq]
        exact .inl ((hside i y hy).1 h1)
      · obtain ⟨j, z, hz, e⟩ := mem_iUnion.1 h1
        obtain rfl : j = i := by
          by_contra hji
          exact disjoint_left.1 (hOd j i hji) (hsub j (mem_image_of_mem _ (hcylW j hz.2)))
            (e ▸ hsub i (mem_image_of_mem _ hy))
        rw [← hinj j (hcylW j hz.2) hy e]
        exact hz.1
    · intro hm
      by_cases hy2 : 1 ≤ |y 2|
      · exact .inl ((hside i y hy).2 hy2)
      · exact .inr (mem_iUnion.2 ⟨i, y, ⟨hm, (sq_add_sq_lt_one_of_mem_tunnelPiece
          ⟨hm, not_le.1 hy2⟩).le, (not_le.1 hy2).le⟩, rfl⟩)
  obtain ⟨k, hk, hNk⟩ := exists_isFlowCut_eq H.isFlow hNc fun x _ => by
    by_cases hx : ∃ i, x ∈ φ₁ i '' W i
    · obtain ⟨i, hxi⟩ := hx
      have hdi : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (φ₁ i) (W i) := fun y =>
        (hφ₁ i).isLocalDiffeomorphAt y y.2
      have hopen : IsOpen (φ₁ i '' W i) := by
        refine isOpen_iff_mem_nhds.2 (forall_mem_image.2 fun y hy => ?_)
        rw [← hdi.isLocalHomeomorphOn.map_nhds_eq hy]
        exact image_mem_map ((hφ₁ i).isOpen.mem_nhds hy)
      have hu : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (tunnelDefect ∘ invFunOn (φ₁ i) (W i))
          (φ₁ i '' W i) := by
        rintro _ ⟨y, hy, rfl⟩
        exact (contDiff_tunnelDefect.contMDiff.contMDiffAt.comp _ (contMDiffAt_invFunOn_of_injOn
          (hφ₁ i).isOpen (hinj i) hy ((hφ₁ i).isLocalDiffeomorphAt y hy)).1).contMDiffWithinAt
      refine ⟨_, hopen, hxi, _, hu, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have he : ∀ z ∈ W i, (tunnelDefect ∘ invFunOn (φ₁ i) (W i)) (φ₁ i z) = tunnelDefect z :=
        fun z hz => congrArg tunnelDefect ((hinj i).leftInvOn_invFunOn hz)
      rw [he y hy]
      refine ⟨hiff i y hy, fun h0 => ?_⟩
      obtain ⟨c, hc0, hc⟩ := (hφ₁ i).exists_speed y hy
      have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) tunnelDefect y =
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ((tunnelDefect ∘ invFunOn (φ₁ i) (W i)) ∘ φ₁ i) y :=
        Filter.EventuallyEq.mfderiv_eq (eventually_of_mem ((hφ₁ i).isOpen.mem_nhds hy)
          fun z hz => (he z hz).symm)
      rw [mfderiv_eq_fderiv, mfderiv_comp y
        ((hu.contMDiffAt (hopen.mem_nhds (mem_image_of_mem _ hy))).mdifferentiableAt (by simp))
        (((hφ₁ i).isLocalDiffeomorphAt y hy).contMDiffAt.mdifferentiableAt (by simp))] at h1
      rw [← hc]
      refine lt_of_lt_of_eq ?_ (DFunLike.congr_fun h1 (c • branchField y))
      show 0 < fderiv ℝ tunnelDefect y (c • branchField y)
      rw [map_smul, smul_eq_mul]
      exact mul_pos hc0 (fderiv_tunnelDefect_pos h0)
    · refine ⟨(⋃ i, φ₁ i '' tunnelCylinder)ᶜ,
        (isClosed_iUnion_of_finite fun i => (hcyl i).isClosed).isOpen_compl, fun hmem => hx ?_, h,
        hT.cut.contMDiff.contMDiffOn, fun y hy => ⟨?_, hT.cut.pos y⟩⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
        exact ⟨i, image_mono (hcylW i) hi⟩
      · rw [hN, hT.sublevel]
        refine ⟨fun h1 => h1.resolve_right fun h2 => hy ?_, Or.inl⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 h2
        exact mem_iUnion.2 ⟨i, image_mono inter_subset_right hi⟩
  -- the division of the zeros
  have hcut : H.IsCutBy k := by
    refine ⟨hk, fun i p hp => ?_⟩
    have hkN : k p < 0 ↔ p ∈ N := by
      rw [hNk]
      exact ⟨fun h1 => h1.le, fun h1 => lt_of_le_of_ne h1
        (hk.ne_zero_of_field_eq_zero (LinearZeroFlow.field_eq_zero hp))⟩
    have hi : ∀ {j}, p ∈ H.zeros j → i = j := fun hj =>
      (H.isLinearZero i p hp).unique (H.isLinearZero _ p hj)
    rw [hkN]
    constructor
    · intro hpN
      rw [hN] at hpN
      rcases hpN with hpT | hpT
      · rw [hT.sublevel] at hpT
        rcases hT.eq_or_eq i p hp (lt_of_le_of_ne hpT (hne hp)) with rfl | rfl
        · exact (hi hT.source_mem).trans_le zero_le_one
        · exact (hi hT.saddle_mem).le
      · obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hpT
        obtain ⟨c, hc0, hc⟩ := (hφ₁ j).exists_speed y (hcylW j hy.2)
        rw [LinearZeroFlow.field_eq_zero hp] at hc
        have hz : c • branchField y = 0 :=
          (((hφ₁ j).isLocalDiffeomorphAt y (hcylW j hy.2)).mfderivToContinuousLinearEquiv
            (by simp)).injective (hc.trans (map_zero _).symm)
        obtain rfl : y = 0 := by
          ext l
          have := congrArg (fun v : E3 => v l) ((smul_eq_zero.1 hz).resolve_left hc0.ne')
          fin_cases l <;> simpa [branchField] using this
        exact (hi ((hφ₁ j).map_zero.symm ▸ hq j)).le
    · intro hi1
      interval_cases i
      · rw [Finset.card_le_one.1 hcard.le p hp _ hT.source_mem]
        exact .inl ((tubeParam_mem_closedTube_iff T).2 (by simp [radialSq, axisPoint_apply]))
      · by_cases hps : p = tubeZero T 1
        · subst hps
          exact .inl ((tubeParam_mem_closedTube_iff T).2 (by simp [radialSq, axisPoint_apply]))
        · set j := S.equivFin ⟨p, Finset.mem_erase.2 ⟨hps, hp⟩⟩
          have hj : q j = p := by simp [q, j]
          rw [← hj, ← (hφ₁ j).map_zero]
          refine (hiff j 0 (hcylW j ?_)).2 ?_
          · simp [tunnelCylinder]
          · simp [tunnelDefect, smoothTransition.zero]
  refine ⟨t, φ, fun i => ⟨fun y => (hβ i y).comp _ _ ((hφ₁ i).isLocalDiffeomorphAt _ (hβW i y)),
    fun a b e => hβi i (hinj i (hβW i a) (hβW i b) e)⟩, fun i j hij => ?_, hpre, ?_⟩
  · refine (hOd i j hij).mono ?_ ?_ <;> rintro _ ⟨y, rfl⟩
    exacts [hsub i (mem_image_of_mem _ (hβW i y)), hsub j (mem_image_of_mem _ (hβW j y))]
  · rw [← hNdef, hNk, closure_compl_sublevel hk H.isFlow]
    refine isSmoothHandlebody_compl_of_isCutBy hcut hH ?_
    have : t + 1 = (H.zeros 1).card := Finset.card_erase_add_one hT.saddle_mem
    simp only [LinearZeroFlow.genus, hcard]
    push_cast
    omega

end FurtherProofs.RationalSurgery.Bridge

end
