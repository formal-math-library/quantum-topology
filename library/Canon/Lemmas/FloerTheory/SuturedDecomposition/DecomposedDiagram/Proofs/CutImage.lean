/-
The image of the cut map, and its values on the edge of the region.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.CutMap

/-!
# The image of the cut map

The cut map is onto the cut: it takes every value of the stretch, by the intermediate value theorem
along a trajectory, and its image is closed.  On the edge of the region it takes a point to the exit
on its side of a trajectory, or, at the bottom of the corner, to the segment at the end of its line.

## Main results

* `FarFloer.Sutured.CutData.IsCutMap.image_eq`
* `FarFloer.Sutured.CutData.IsCutMap.apply_edge`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured _root_.Sutured.BalancedDiagram

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

namespace CutData

variable (K : CutData D C S) {c : ℝ}

/-- The least radius is the only one without room for the level. -/
theorem edgeLevel_pos {x : M} (hx : x ∈ K.region) (h : K.width < K.radius x) :
    0 < K.edgeLevel x := by
  rw [edgeLevel, ← K.isBandProfile.profileHeight_delta]
  exact K.isBandProfile.strictMonoOn_profileHeight
    ⟨le_rfl, by linarith [K.isCutModel.delta_mem.2]⟩ (K.radius_mem hx) h

/-- At the edge the position on the segment is that of its end. -/
theorem ownShare_of_edge {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : M} (hx : x ∈ K.region)
    (hI : x ∈ K.innerSet) (hedge : σ * K.level x = K.edgeLevel x) (h : K.width < K.radius x) :
    K.ownShare x = (1 + σ) / 2 := by
  have hlin : K.level x / K.edgeLevel x = σ := by
    rw [div_eq_iff (K.edgeLevel_pos hx h).ne', ← hedge, ← mul_assoc,
      show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
  rw [ownShare, hlin]
  rcases le_or_gt (K.radius x) (1 / 4) with h4 | h4
  · rw [K.linearWeight_eq_one h4]
    ring
  have hE := K.half_le_edgeLevel hx h4.le
  obtain ⟨e1, e0⟩ := K.height_exitTime hI
  have hpos := K.segmentLength_pos_of_pos (K.pieceParam_mem hI)
  rw [K.targetHeight_eq hσ hx h4.le (by rw [hedge]; linarith),
    K.outerShare_eq hx h4.le (by rw [hedge]; linarith), hedge,
    div_self (by linarith : K.edgeLevel x - 1 / 4 ≠ 0)]
  rcases hσ with rfl | rfl
  · rw [e1]
    field_simp
    rw [segmentLength]
    ring
  · rw [e0]
    field_simp
    ring

/-- Beyond the middle a point comes from a point at the level `1/4` without leaving the
complement. -/
theorem exists_from_quarter {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {y : M}
    (hy : y ∈ (𝓡∂ 3).interior M \ S.carrier) (hR : 1 / 4 ≤ K.radius y)
    (hl : 1 / 4 ≤ σ * K.level y) :
    ∃ q ∈ K.region, σ * K.level q = 1 / 4 ∧ K.radius q = K.radius y ∧ ∃ r, 0 ≤ σ * r ∧
      CurveReaches D.field q r y ∧
      ∀ u ∈ uIcc 0 r, ∀ p, CurveReaches D.field q u p → p ∈ (𝓡∂ 3).interior M \ S.carrier := by
  have hδ := K.isCutModel.delta_mem
  obtain ⟨γc, r, hr, hc, hc0, hU, hq⟩ : ∃ (γc : ℝ → M) (r : ℝ), σ * r ≤ 0 ∧
      IsMIntegralCurveOn γc D.field (uIcc r 0) ∧ γc 0 = y ∧
      (∀ s ∈ uIcc r 0, γc s ∈ (𝓡∂ 3).interior M \ S.carrier) ∧ σ * K.level (γc r) = 1 / 4 := by
    rcases hσ with rfl | rfl
    · obtain ⟨γc, r, hr, hc, hc0, hU, hq⟩ :=
        K.isCutModel.exists_quarter y hy (by linarith [hδ.2]) (by linarith)
      exact ⟨γc, r, by linarith, by rwa [uIcc_of_le hr], hc0, by rwa [uIcc_of_le hr], by linarith⟩
    · obtain ⟨γc, r, hr, hc, hc0, hU, hq⟩ :=
        K.isCutModel.exists_neg_quarter y hy (by linarith [hδ.2]) (by linarith)
      exact ⟨γc, r, by linarith, by rwa [uIcc_of_ge hr], hc0, by rwa [uIcc_of_ge hr],
        by linarith⟩
  have hRq : K.radius (γc r) = K.radius y := by
    rcases le_total r 0 with h | h
    · rw [uIcc_of_le h] at hc hU
      exact (K.isCutModel.apply_eq γc r 0 h hc hU).trans (by rw [hc0])
    · rw [uIcc_of_ge h] at hc hU
      exact (K.isCutModel.apply_eq γc 0 r h hc hU).symm.trans (by rw [hc0])
  have habs : |K.level (γc r)| = 1 / 4 := by
    rcases hσ with rfl | rfl
    · rw [one_mul] at hq
      rw [hq]
      norm_num
    · rw [← abs_neg, show -K.level (γc r) = 1 / 4 by linarith]
      norm_num
  refine ⟨γc r, ⟨hU r left_mem_uIcc, ?_⟩, hq, hRq, -r, by linarith,
    ?_, fun u hu p hp => ?_⟩
  · rw [K.isBandProfile.steepProfile_of_abs_le (by rw [habs]; norm_num), hRq]
    have : K.level (γc r) ^ 2 = 1 / 16 := by rw [← sq_abs, habs]; norm_num
    rw [this]
    linarith [hδ.1, hδ.2]
  · have := CurveReaches.of_curve hc ordConnected_uIcc left_mem_uIcc right_mem_uIcc
    rwa [hc0, zero_sub] at this
  · have hmem : r + u ∈ uIcc r 0 := by
      rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
      · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
    have := CurveReaches.of_curve hc ordConnected_uIcc left_mem_uIcc hmem
    rw [add_sub_cancel_left] at this
    exact hp.eq D.isGradientLike.1 this ▸ hU _ hmem

/-- **Every height beyond the middle is a target.** -/
theorem exists_targetHeight_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {q y : M} (hq : q ∈ K.region)
    (hR : 1 / 2 ≤ K.radius q) (hlq : σ * K.level q = 1 / 4) {r : ℝ} (hr : 0 ≤ σ * r)
    (hreach : CurveReaches D.field q r y)
    (hU : ∀ u ∈ uIcc 0 r, ∀ p, CurveReaches D.field q u p → p ∈ (𝓡∂ 3).interior M \ S.carrier)
    (hly : 1 / 4 < σ * K.level y) :
    ∃ x ∈ K.region, 1 / 2 ≤ K.radius x ∧ 1 / 4 < σ * K.level x ∧
      (∃ s, CurveReaches D.field x s y) ∧ D.height y = K.targetHeight x := by
  obtain ⟨t, e, hE⟩ := K.exit_of_level hσ hq hlq.ge
  have hRm := K.radius_mem hq
  have hR4 : 1 / 4 ≤ K.radius q := by linarith
  have ht0 := hE.mul_pos
  have hrt : r ∈ uIcc 0 t ∧ r ≠ t := by
    have hlt : σ * r < σ * t := by
      by_contra hge
      exact hE.notMem hσ (hU t ((mem_uIcc_zero_iff hσ hr).2 ⟨ht0.le, not_lt.1 hge⟩) e hE.reaches)
    exact ⟨(mem_uIcc_zero_iff hσ ht0.le).2 ⟨hr, hlt.le⟩, fun h => by rw [h] at hlt; exact hlt.false⟩
  obtain ⟨rp, hrp, hrpne, p, hp, hpv⟩ := K.exists_level_eq hσ hq hE (v := K.edgeLevel q)
    (by rw [hlq]; linarith [K.half_le_edgeLevel hq hR4]) le_rfl
  obtain ⟨γc, hc, hc0, hcp⟩ := id hp
  have hsub : ∀ s ∈ uIcc 0 rp, s ∈ uIcc 0 t ∧ s ≠ t :=
    fun s hs => mem_uIcc_zero_of_mem hσ ht0.le hrp hrpne hs
  have hreachs : ∀ s ∈ uIcc 0 rp, CurveReaches D.field q s (γc s) := fun s hs =>
    ⟨γc, hc.mono (uIcc_subset_uIcc_left hs), hc0, rfl⟩
  have hRs : ∀ s ∈ uIcc 0 rp, K.radius (γc s) = K.radius q := fun s hs =>
    (K.eq_on_exit hE (hsub s hs).1 (hsub s hs).2 hσ (hreachs s hs)).1
  have hEs : ∀ s ∈ uIcc 0 rp, IsExit D S σ (γc s) (t - s) e := fun s hs =>
    hE.shift hσ (hsub s hs).1 (hsub s hs).2 (hreachs s hs)
  have hlow : ∀ s ∈ uIcc 0 rp, 1 / 4 ≤ σ * K.level (γc s) ∧
      σ * K.level (γc s) ≤ K.edgeLevel q := by
    intro s hs
    constructor
    · rcases eq_or_ne s 0 with rfl | h0
      · rw [hc0, hlq]
      · linarith [(K.lt_on_exit hσ hE hRm.1 (hsub s hs).1 (hsub s hs).2 h0 (hreachs s hs)).2]
    · rcases eq_or_ne rp s with rfl | hne
      · rw [hcp, hpv]
      have hps : CurveReaches D.field (γc s) (rp - s) p := by
        have := (hreachs s hs).symm.trans D.isGradientLike.1 hp
        rwa [neg_add_eq_sub] at this
      have hmem : rp - s ∈ uIcc 0 (t - s) ∧ rp - s ≠ t - s := by
        obtain ⟨h0, h1⟩ := (mem_uIcc_zero_iff hσ ((mem_uIcc_zero_iff hσ ht0.le).1 hrp).1).1 hs
        obtain ⟨-, h3⟩ := (mem_uIcc_zero_iff hσ ht0.le).1 hrp
        exact ⟨(mem_uIcc_zero_iff hσ (hEs s hs).mul_pos.le).2
          ⟨by rw [mul_sub]; linarith, by rw [mul_sub, mul_sub]; linarith⟩,
          fun h => hrpne (by linarith)⟩
      have := (K.lt_on_exit hσ (hEs s hs) (by rw [hRs s hs]; exact hRm.1) hmem.1 hmem.2
        (sub_ne_zero.2 hne) hps).2
      linarith
  have habs : ∀ s ∈ uIcc 0 rp, |K.level (γc s)| ≤ K.edgeLevel q := fun s hs => by
    obtain ⟨h1, h2⟩ := hlow s hs
    rcases hσ with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  have hreg : ∀ s ∈ uIcc 0 rp, γc s ∈ K.region := fun s hs => by
    refine ⟨hE.inside s (hsub s hs).1 (hsub s hs).2 _ (hreachs s hs), ?_⟩
    rw [hRs s hs]
    exact (K.isBandProfile.steepProfile_le_iff hRm _).2 (habs s hs)
  set g : ℝ → ℝ := fun s =>
    D.height (γc s) + (D.height e - D.height (γc s)) * K.outerShare σ (γc s)
  have hgT : ∀ s ∈ uIcc 0 rp, g s = K.targetHeight (γc s) := fun s hs => by
    rw [K.targetHeight_eq hσ (hreg s hs) (by rw [hRs s hs]; exact hR4) (hlow s hs).1,
      (hEs s hs).exitTime_eq hσ]
  have hgc : ContinuousOn g (uIcc 0 rp) := by
    have hh : ContinuousOn (fun s => D.height (γc s)) (uIcc 0 rp) :=
      D.isGradientLike.2.1.continuous.comp_continuousOn hc.continuousOn
    exact hh.add ((continuousOn_const.sub hh).mul ((K.continuousOn_outerShare σ).comp
      hc.continuousOn fun s hs =>
        ⟨hreg s hs, by show 1 / 4 ≤ K.radius _; rw [hRs s hs]; exact hR4⟩))
  have hg0 : g 0 = D.height q := by
    show D.height (γc 0) + (D.height e - D.height (γc 0)) * K.outerShare σ (γc 0) = _
    rw [hc0, K.outerShare_eq_zero hq hR4 hlq.le, mul_zero, add_zero]
  have hg1 : g rp = D.height e := by
    have h1 : K.outerShare σ (γc rp) = 1 := by
      rw [K.outerShare_eq (hreg rp right_mem_uIcc) (by rw [hRs rp right_mem_uIcc]; exact hR4)
        (hlow rp right_mem_uIcc).1, hcp, hpv, edgeLevel, edgeLevel, ← hcp, hRs rp right_mem_uIcc]
      exact div_self (by
        have := K.half_le_edgeLevel hq hR4
        rw [edgeLevel] at this
        linarith)
    show D.height (γc rp) + (D.height e - D.height (γc rp)) * K.outerShare σ (γc rp) = _
    rw [h1]
    ring
  have hye : σ * D.height q ≤ σ * D.height y ∧ σ * D.height y ≤ σ * D.height e := by
    refine ⟨?_, ((hE.shift hσ hrt.1 hrt.2 hreach).height_lt hσ).le⟩
    rcases eq_or_ne r 0 with rfl | h0
    · obtain ⟨d, -, hd0, hd1⟩ := hreach
      rw [← hd0, ← hd1]
    · exact (K.lt_on_exit hσ hE hRm.1 hrt.1 hrt.2 h0 hreach).1.le
  obtain ⟨s, hs, hgs⟩ := intermediate_value_uIcc hgc (show D.height y ∈ uIcc (g 0) (g rp) by
    rw [hg0, hg1]
    rcases hσ with rfl | rfl
    · exact mem_uIcc.2 (Or.inl ⟨by linarith [hye.1], by linarith [hye.2]⟩)
    · exact mem_uIcc.2 (Or.inr ⟨by linarith [hye.2], by linarith [hye.1]⟩))
  have hsy : CurveReaches D.field (γc s) (-s + r) y :=
    (hreachs s hs).symm.trans D.isGradientLike.1 hreach
  have hT : D.height y = K.targetHeight (γc s) := hgs.symm.trans (hgT s hs)
  refine ⟨γc s, hreg s hs, by rw [hRs s hs]; exact hR,
    lt_of_le_of_ne (hlow s hs).1 fun he => ?_, ⟨_, hsy⟩, hT⟩
  have habs' : |K.level (γc s)| ≤ 1 / 4 := by
    rcases hσ with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [K.targetHeight_eq_height (hreg s hs) (by rw [hRs s hs]; exact hR4) habs'] at hT
  obtain ⟨-, rfl⟩ :=
    eq_of_reaches_height (hE.field_ne_zero hσ) hreach (hreachs s hs) hT
  linarith

namespace IsCutMap

variable {K} {G f : M → M} (hf : K.IsCutMap c G f)

include hf

/-- In the middle the cut map is the stretch. -/
theorem apply_kept {x : M} (hx : x ∈ K.region) (hR : 1 / 2 ≤ K.radius x)
    (hl : |K.level x| ≤ 1 / 4) : f x = G x := by
  obtain ⟨p, hp, he⟩ := hf.outer x hx hR
  rcases hp with ⟨-, rfl⟩ | ⟨σ, hσ, hlev, -⟩
  · rw [he, S.extendAcross_of_notMem hx.1.2]
  · rcases hσ with rfl | rfl <;> linarith [(abs_le.1 hl).1, (abs_le.1 hl).2]

/-- Away from the ends a landing in the complement is a value. -/
theorem apply_outer_eq {x y : M} {σ s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hx : x ∈ K.region)
    (hR : 1 / 2 ≤ K.radius x) (hl : 1 / 4 < σ * K.level x) (hy : CurveReaches D.field x s y)
    (hh : D.height y = K.targetHeight x) :
    f x = S.extendAcross G (-σ) y := by
  obtain ⟨p, hp, he⟩ := hf.outer x hx hR
  rw [he, K.outerSide_eq hσ (by linarith)]
  obtain ⟨t, e, hE⟩ := K.exit_of_level hσ hx hl.le
  rcases hp with ⟨hl', -⟩ | ⟨σ', -, -, r, -, hrp, hh'⟩
  · rcases hσ with rfl | rfl <;> linarith [(abs_le.1 hl').1, (abs_le.1 hl').2]
  · rw [(eq_of_reaches_height (hE.field_ne_zero hσ) hrp hy (hh'.trans hh.symm)).2]

/-- Near the ends a point of the segment at the position is the value. -/
theorem apply_inner_eq (hc : K.width < c) (hc4 : c ≤ 1 / 4) {x y : M} (hx : x ∈ K.region)
    (hR : K.radius x ≤ 1 / 2) {b : C.Decomposed × ℝ} {u : ℝ}
    (hb : K.innerParam c x = b) (hu : K.innerShare c x = u) (hy : K.IsSegmentPoint b u y) :
    f x = S.extendAcross G (K.side b) y := by
  obtain ⟨p, hp, he⟩ := hf.inner x hx hR
  have hbm := (K.inner_mem hc hc4 hx ⟨hx.1, hR⟩).1
  rw [hb] at hp he hbm
  rw [hu] at hp
  rw [he, hp.unique hbm hy]

/-- **The cut map is onto the cut.** -/
theorem image_eq (hc : K.width < c) (hc4 : c ≤ 1 / 4) (hG : IsCutStretch S G) :
    f '' K.region = S.cut := by
  have hc0 : 0 < c := lt_trans K.isCutModel.delta_mem.1 hc
  refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) ?_
  · rcases le_total (K.radius x) (1 / 2) with hR | hR
    · obtain ⟨p, ⟨s, -, hr, -⟩, he⟩ := hf.inner x hx hR
      rw [mem_preimage, he]
      exact hG.extendAcross_mem_cut
        (K.side_eq_of_mem (K.inner_mem hc hc4 hx ⟨hx.1, hR⟩).1 hr)
    · obtain ⟨p, -, he⟩ := hf.outer x hx hR
      rw [mem_preimage, he]
      exact hG.extendAcross_mem_cut fun _ => by rw [outerSide]; split_ifs <;> simp
  rw [← hG.closure_image,
    (K.isCompact_region.image_of_continuousOn hf.continuousOn).isClosed.closure_subset_iff]
  rintro _ ⟨y, hy, rfl⟩
  rcases le_or_gt (1 / 2) (K.radius y) with hR | hR
  · have hRm := K.isCutModel.mem_Ioc y hy
    by_cases hl : |K.level y| ≤ 1 / 4
    · have hreg : y ∈ K.region := by
        refine ⟨hy, ?_⟩
        rw [K.isBandProfile.steepProfile_of_abs_le (by linarith)]
        have h2 : K.level y ^ 2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (K.level y)]
        nlinarith [mul_le_mul_of_nonneg_left h2 K.isCutModel.delta_mem.1.le,
          K.isCutModel.delta_mem.2]
      exact ⟨y, hreg, hf.apply_kept hreg hR hl⟩
    · obtain ⟨σ, hσ, hly⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 1 / 4 < σ * K.level y := by
        rcases lt_abs.1 (not_le.1 hl) with h | h
        · exact ⟨1, Or.inl rfl, by linarith⟩
        · exact ⟨-1, Or.inr rfl, by linarith⟩
      obtain ⟨q, hq, hlq, hRq, r, hr, hreach, hU⟩ :=
        K.exists_from_quarter hσ hy (by linarith) hly.le
      obtain ⟨x, hx, hxR, hxl, ⟨s, hs⟩, hh⟩ :=
        K.exists_targetHeight_eq hσ hq (hRq ▸ hR) hlq hr hreach hU hly
      exact ⟨x, hx, by rw [hf.apply_outer_eq hσ hx hxR hxl hs hh,
        S.extendAcross_of_notMem hy.2]⟩
  have hI : y ∈ K.innerSet := ⟨hy, hR.le⟩
  obtain ⟨u, hu, huy⟩ := K.exists_isSegmentPoint_self hI
  have hfin : ∀ {x : M}, x ∈ K.region → K.radius x ≤ 1 / 2 → K.innerParam c x = K.pieceParam y →
      K.innerShare c x = u → G y ∈ f '' K.region := fun {x} hx hxR hb hxu =>
    ⟨x, hx, by rw [hf.apply_inner_eq hc hc4 hx hxR hb hxu huy, S.extendAcross_of_notMem hy.2]⟩
  have hpos : 0 < K.radius y := (K.isCutModel.mem_Ioc y hy).1
  have hline := K.rho_lineEnd hI
  rcases le_or_gt (K.radius y) c with hyc | hyc
  · -- the corner
    obtain ⟨q, X, hq, hqX, hr, hpu⟩ := exists_corner_eq hc0 (K.endLength_nonneg hI)
      (show K.radius y ∈ Icc 0 c from ⟨hpos.le, hyc⟩) hu
    have hq1 : q ≤ 1 := by linarith [abs_nonneg X]
    set R₀ := c - q * (c - K.width)
    have hR₀ : R₀ ∈ Icc K.width c :=
      ⟨by linarith [mul_le_of_le_one_left (by linarith : 0 ≤ c - K.width) hq1],
        by linarith [mul_nonneg hq (by linarith : 0 ≤ c - K.width)]⟩
    set E := profileHeight K.width K.profile R₀
    have hRI : R₀ ∈ Icc K.width 1 := ⟨hR₀.1, by linarith [hR₀.2]⟩
    have hE0 : 0 ≤ E := (K.isBandProfile.profileHeight_spec hRI).1.1
    set v := X / (1 - q) * E
    have hv : |v| ≤ E := by
      rw [abs_mul, abs_of_nonneg hE0]
      refine mul_le_of_le_one_left hE0 ?_
      rw [abs_div, abs_of_nonneg (by linarith : 0 ≤ 1 - q)]
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    obtain ⟨x, hx, hxI, hxb, hxl⟩ := K.exists_level_point (b := (K.lineEnd y, R₀))
      ⟨hline, by linarith [hR₀.1, K.isCutModel.delta_mem.1], by linarith [hR₀.2]⟩ hR₀.1 hv
    have hxR : K.radius x = R₀ := congrArg Prod.snd hxb
    have hxe : K.lineEnd x = K.lineEnd y := congrArg Prod.fst hxb
    have hlen : K.endLength x = K.endLength y := by rw [endLength, endLength, hxe]
    have hdep : K.cornerDepth c x = q := by
      rw [cornerDepth, hxR, sub_sub_cancel, mul_div_cancel_right₀ _ (by linarith)]
    have hX : K.cornerLevel c x = X := by
      rw [cornerLevel, hdep, hxl, edgeLevel, hxR]
      rcases hq1.eq_or_lt with rfl | hlt
      · rw [sub_self, zero_mul]
        exact (abs_nonpos_iff.1 (by linarith)).symm
      · have hEp : 0 < E := by
          rw [show E = _ from rfl, ← K.isBandProfile.profileHeight_delta]
          exact K.isBandProfile.strictMonoOn_profileHeight
            ⟨le_rfl, by linarith [K.isCutModel.delta_mem.2]⟩ hRI
            (by linarith [mul_lt_of_lt_one_left (by linarith : 0 < c - K.width) hlt])
        show (1 - q) * (X / (1 - q) * E / E) = X
        rw [mul_div_cancel_right₀ _ hEp.ne', mul_div_cancel₀ _ (by linarith : 1 - q ≠ 0)]
    have hxc : K.radius x ≤ c := hxR.trans_le hR₀.2
    refine hfin hx hxI.2 ?_ ?_
    · rw [innerParam, if_pos hxc, hxe, hlen, hdep, hX, hr]
      rfl
    · rw [innerShare, if_pos hxc, hlen, hdep, hX]
      exact hpu (by linarith [K.endLength_nonneg hI])
  · -- along the piece
    have hb := K.pieceParam_mem hI
    have hRI : K.radius y ∈ Icc K.width 1 := ⟨by linarith, by linarith⟩
    set E := profileHeight K.width K.profile (K.radius y)
    have hEp : 0 < E := by
      rw [show E = _ from rfl, ← K.isBandProfile.profileHeight_delta]
      exact K.isBandProfile.strictMonoOn_profileHeight
        ⟨le_rfl, by linarith [K.isCutModel.delta_mem.2]⟩ hRI (by linarith)
    obtain ⟨x₀, hx₀, hI₀, hb₀, hl₀⟩ :=
      K.exists_level_point hb hRI.1 (v := -E) (by rw [abs_neg, abs_of_pos hEp]; rfl)
    obtain ⟨x₁, hx₁, hI₁, hb₁, hl₁⟩ :=
      K.exists_level_point hb hRI.1 (v := E) (by rw [abs_of_pos hEp]; rfl)
    obtain ⟨t₀, ht₀, -, -⟩ := K.exists_base_reaches hI₀
    obtain ⟨t₁, ht₁, -, -⟩ := K.exists_base_reaches hI₁
    rw [hb₀] at ht₀
    rw [hb₁] at ht₁
    obtain ⟨γc, hc', hct₀, hct₁, hP⟩ := K.exists_piece_path hb ht₀ ht₁
    have hRs : ∀ s ∈ uIcc t₀ t₁, K.radius (γc s) = K.radius y := fun s hs =>
      (congrArg Prod.snd (hP s hs).2 :)
    have hreg : ∀ s ∈ uIcc t₀ t₁, γc s ∈ K.region := fun s hs => by
      refine ⟨(hP s hs).1.1, ?_⟩
      rw [hRs s hs, K.isBandProfile.steepProfile_le_iff hRI]
      obtain ⟨hI', hb'⟩ := hP s hs
      have hw : K.width ≤ K.radius (γc s) := (hRs s hs).ge.trans' hRI.1
      have hord : ∀ {z z' : M}, z ∈ K.innerSet → z' ∈ K.innerSet → K.width ≤ K.radius z →
          K.pieceParam z = K.pieceParam z' → D.height z ≤ D.height z' →
          K.level z ≤ K.level z' := fun {z z'} hz hz' hzw he hle => by
        rcases K.eq_or_lt_of_pieceParam_eq hz hz' hzw he with rfl | h | h
        · exact le_rfl
        · exact h.2.le
        · exact absurd h.1 (not_lt.2 hle)
      have hm := D.isGradientLike.monotoneOn_height D.tori_eq_empty ordConnected_uIcc hc'
      have hle : t₀ ≤ t₁ := by
        by_contra hlt
        have := hm right_mem_uIcc left_mem_uIcc (not_le.1 hlt).le
        simp only [Function.comp_apply, hct₀, hct₁] at this
        have := hord hI₁ hI₀ (K.radius_mem hx₁).1 (hb₁.trans hb₀.symm) this
        linarith
      rw [uIcc_of_le hle] at hs hm
      refine abs_le.2 ⟨hl₀.ge.trans (hord hI₀ hI' (K.radius_mem hx₀).1 (hb₀.trans hb'.symm) ?_),
        (hord hI' hI₁ hw (hb'.trans hb₁.symm) ?_).trans hl₁.le⟩
      · exact hct₀ ▸ hm (left_mem_Icc.2 hle) hs hs.1
      · exact hct₁ ▸ hm hs (right_mem_Icc.2 hle) hs.2
    have hcont : ContinuousOn (fun s => K.ownShare (γc s)) (uIcc t₀ t₁) :=
      (K.continuousOn_ownShare hc).comp hc'.continuousOn fun s hs =>
        ⟨⟨hreg s hs, show c ≤ K.radius (γc s) by rw [hRs s hs]; exact hyc.le⟩,
          show K.radius (γc s) ≤ 1 / 2 by rw [hRs s hs]; exact hR.le⟩
    have hR₀' : K.radius x₀ = K.radius y := congrArg Prod.snd hb₀
    have hR₁' : K.radius x₁ = K.radius y := congrArg Prod.snd hb₁
    obtain ⟨s, hs, hsu⟩ := intermediate_value_uIcc hcont (show u ∈ uIcc
        (K.ownShare (γc t₀)) (K.ownShare (γc t₁)) by
      rw [hct₀, hct₁, K.ownShare_of_edge (σ := -1) (Or.inr rfl) hx₀ hI₀
          (by rw [edgeLevel, hR₀', hl₀]
              ring)
          (by rw [hR₀']; exact hc.trans hyc),
        K.ownShare_of_edge (σ := 1) (Or.inl rfl) hx₁ hI₁
          (by rw [edgeLevel, hR₁', hl₁, one_mul])
          (by rw [hR₁']; exact hc.trans hyc)]
      rw [show ((1 : ℝ) + -1) / 2 = 0 by norm_num, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
        uIcc_of_le zero_le_one]
      exact hu)
    obtain ⟨e1, e2⟩ := K.innerParam_of_lt (c := c) (x := γc s) (by rw [hRs s hs]; exact hyc)
    exact hfin (hreg s hs) (hP s hs).1.2 (e1.trans (hP s hs).2) (e2.trans hsu)

/-- At the bottom of the corner the cut map goes to the segment at the end of the line. -/
theorem apply_bottom (hc : K.width < c) (hc4 : c ≤ 1 / 4) {x : M} (hx : x ∈ K.region)
    (hR : K.radius x ≤ c) (h0 : (K.innerParam c x).2 = 0) :
    ∃ u ∈ Icc (0 : ℝ) 1, ∃ p, K.IsSegmentPoint (K.lineEnd x, 0) u p ∧
      f x = S.extendAcross G (K.side (K.lineEnd x, 0)) p := by
  have hR2 : K.radius x ≤ 1 / 2 := by linarith
  obtain ⟨p, hp, he⟩ := hf.inner x hx hR2
  have hb : K.innerParam c x = (K.lineEnd x, 0) := Prod.ext rfl h0
  rw [hb] at hp he
  exact ⟨_, (K.inner_mem hc hc4 hx ⟨hx.1, hR2⟩).2, p, hp, he⟩

/-- **On the edge off the bottom the cut map goes to an exit on the side of the level.** -/
theorem apply_edge (hc : K.width < c) (hc4 : c ≤ 1 / 4) {x : M} (hx : x ∈ K.region)
    (hedge : |K.level x| = K.edgeLevel x) (hnb : ¬ (K.radius x ≤ c ∧ (K.innerParam c x).2 = 0)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * K.level x ∧ ∃ w t y, IsExit D S σ w t y ∧
      f x = S.extendAcross G (-σ) y := by
  have hc0 : 0 < c := lt_trans K.isCutModel.delta_mem.1 hc
  have hδ : K.width < K.radius x := by
    refine lt_of_le_of_ne (K.radius_mem hx).1 fun he => hnb ⟨he ▸ hc.le, ?_⟩
    have hI : x ∈ K.innerSet := ⟨hx.1, by linarith⟩
    rw [innerParam, if_pos (he ▸ hc.le)]
    refine (cornerRadius_eq_zero_iff hc0 (K.endLength_nonneg hI)
      (K.corner_le hc hx (he ▸ hc.le))).2 ?_
    rw [show K.cornerDepth c x = 1 by rw [cornerDepth, ← he, div_self (by linarith)]]
    exact max_le (by linarith [abs_nonneg (K.cornerLevel c x)])
      ((div_le_one (by linarith [K.endLength_nonneg hI])).2 (by linarith [K.endLength_nonneg hI]))
  have hpos := K.edgeLevel_pos hx hδ
  obtain ⟨σ, hσ, hσl⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * K.level x = K.edgeLevel x := by
    rcases le_total 0 (K.level x) with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, ← hedge, abs_of_nonneg h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, ← hedge, abs_of_nonpos h]⟩
  refine ⟨σ, hσ, hσl ▸ hpos, ?_⟩
  rcases le_or_gt (1 / 2) (K.radius x) with hR | hR
  · have hR4 : 1 / 4 ≤ K.radius x := by linarith
    have hE2 := K.half_le_edgeLevel hx hR4
    have hl : 1 / 4 < σ * K.level x := by rw [hσl]; linarith
    have hE := isExit_exitTime hσ (K.exit_of_level hσ hx hl.le)
    refine ⟨x, _, _, hE, hf.apply_outer_eq hσ hx hR hl hE.reaches ?_⟩
    rw [K.targetHeight_eq hσ hx hR4 hl.le, K.outerShare_eq hx hR4 hl.le, hσl,
      div_self (by linarith : K.edgeLevel x - 1 / 4 ≠ 0)]
    ring
  have hI : x ∈ K.innerSet := ⟨hx.1, hR.le⟩
  obtain ⟨hbm, hum⟩ := K.inner_mem hc hc4 hx hI
  have hb0 : 0 < (K.innerParam c x).2 := by
    refine lt_of_le_of_ne hbm.2.1 fun he => hnb ⟨?_, he.symm⟩
    by_contra hlt
    rw [(K.innerParam_of_lt (not_le.1 hlt)).1] at he
    linarith [show (0 : ℝ) = K.radius x from he, K.isCutModel.delta_mem.1]
  have hu : K.innerShare c x = (1 + σ) / 2 := by
    by_cases hxc : K.radius x ≤ c
    · have hq1 : K.cornerDepth c x < 1 := by
        rw [cornerDepth, div_lt_one (by linarith)]
        linarith
      have hX : K.cornerLevel c x = (1 - K.cornerDepth c x) * σ := by
        rw [cornerLevel, show K.level x = σ * K.edgeLevel x by
          rw [← hσl, ← mul_assoc, show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul],
          mul_div_cancel_right₀ _ hpos.ne']
      have hne : cornerRadius c (K.endLength x) (K.cornerDepth c x) (K.cornerLevel c x) ≠ 0 := by
        have := hb0.ne'
        rwa [innerParam, if_pos hxc] at this
      obtain ⟨h1, h2⟩ := cornerPos_of_edge hc0 (K.endLength_nonneg hI) (K.corner_le hc hx hxc)
        (by rw [hX, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - K.cornerDepth c x),
              show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num]
            ring) hne
      rw [innerShare, if_pos hxc]
      rcases hσ with rfl | rfl
      · rw [h1 (by rw [hX]; linarith)]
        norm_num
      · rw [h2 (by rw [hX]; linarith)]
        norm_num
    · rw [(K.innerParam_of_lt (not_le.1 hxc)).2]
      exact K.ownShare_of_edge hσ hx hI hσl hδ
  have hbl : K.innerParam c x ∈ K.lineParams := ⟨hbm.1, hb0, hbm.2.2⟩
  obtain ⟨t, w, hw⟩ := (K.isSegment_endTimes hbl).exists_point
  obtain ⟨hlo, hup⟩ := (K.isSegment_endTimes hbl).exit t w hw
  obtain ⟨h0, h1⟩ := K.isSegmentPoint_ends hbm
  have hlt := (K.isSegment_endTimes hbl).lt
  rcases hσ with rfl | rfl
  · refine ⟨w, _, _, hup, ?_⟩
    rw [hf.apply_inner_eq hc hc4 hx hR.le rfl (by rw [hu]; norm_num) h1]
    by_cases hS : K.upperEnd (K.innerParam c x) ∈ S.carrier
    · rw [K.side_of_upper_mem hbm hlt hS]
      rfl
    · rw [S.extendAcross_of_notMem hS]
      exact (S.extendAcross_of_notMem hS).symm
  · refine ⟨w, _, _, hlo, ?_⟩
    rw [hf.apply_inner_eq hc hc4 hx hR.le rfl (by rw [hu]; norm_num) h0, neg_neg]
    by_cases hS : K.lowerEnd (K.innerParam c x) ∈ S.carrier
    · rw [K.side_of_lower_mem hbm hlt hS]
      rfl
    · rw [S.extendAcross_of_notMem hS]
      exact (S.extendAcross_of_notMem hS).symm

end IsCutMap

end CutData

end FarFloer.Sutured

end
