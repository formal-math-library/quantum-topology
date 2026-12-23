/-
The diagram of a sided finger of a nice diagram is nice.
-/
import Canon.Lemmas.FloerAnalysis.BP.Assembly
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.SidedFingerRegions

/-!
# Sided fingers keep diagrams nice

In the diagram of a sided finger the half moon is a bigon, the tip consists of squares and a
bigon, the lens holds the new basepoint, a region with a basepoint stays one, the squares and the
last bigon that the finger crosses leave squares, and the other regions do not change.

## Main results

* `FloerAnalysis.BP.IsSidedFinger.isPolygonRegion_halfMoon`: the half moon is a bigon.
* `FloerAnalysis.BP.IsSidedFinger.isNiceForW_stabilised`: the niceness.
-/

open Set Function Metric Topology Filter Manifold3 HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP.IsSidedFinger

open _root_.FloerAnalysis _root_.FloerAnalysis.BP _root_.FloerAnalysis.BP.IsSidedFinger
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} {R : Set D.Surface} {φ : ℂ → D.Surface} {C : Finset ℝ} {j : Fin D.k}
  (h : IsSidedFinger D R φ C j)

include h in
/-- A point above the line and off the verticals is off the old circles. -/
theorem notMem_old {v : ℂ} (hre : v.re ∈ Ioo (-(11 / 5) : ℝ) 3)
    (him : v.im ∈ Ioo (-4 : ℝ) 3) (hC : v.re ∉ C) :
    φ v ∉ circleSet D.lower ∪ circleSet D.upper :=
  connectedComponentIn_subset _ _ (h.mem_cellRegion_self hre him hC)

include h in
/-- **The half moon is a bigon** of the diagram of a sided finger. -/
theorem isPolygonRegion_halfMoon :
    (∀ z ∈ halfMoon, connectedComponentIn (offFinger h) (φ z) = φ '' halfMoon) ∧
      IsPolygonRegion univ (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower)
        (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper) 2
        (φ '' halfMoon) := by
  obtain ⟨E, hEc, hEi, hop, hcl, -⟩ := exists_halfMoon_disc
  have hcb : ∀ {z : ℂ}, z ∈ closedBall (-(1 / 2) : ℂ) 1 →
      (z.re + 1 / 2) ^ 2 + z.im ^ 2 ≤ 1 := fun {z} hz => by
    rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by norm_num, mem_balls_real.2.1,
      sub_neg_eq_add] at hz
    exact hz
  have hbox : closedBall (-(1 / 2) : ℂ) 1 ⊆ sidedBox :=
    ((BP.ball_half_subset (c := -(1 / 2)) (by simp)).2.2.trans closedBall_subset_fingerBox).trans
      fingerBox_subset
  have hK : E '' closedBall 0 1 ⊆ closedBall (-(1 / 2) : ℂ) 1 := hcl ▸ sdiff_subset
  have hcirc : ∀ {z : ℂ}, z ∈ closedBall (-(1 / 2) : ℂ) 1 →
      (φ z ∈ circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower ↔
        (z.re + 1 / 2) ^ 2 + z.im ^ 2 = 1) ∧
      (φ z ∈ circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper ↔
        (z.re - 1 / 2) ^ 2 + z.im ^ 2 = 1) := fun {z} hz => by
    have := hcb hz
    rw [(h.mem_addPair_circles_iff (hbox hz)).1, (h.mem_addPair_circles_iff (hbox hz)).2]
    exact ⟨or_iff_left fun e => by nlinarith [h.lt _ e],
      or_iff_left fun e => by nlinarith [h.mem_upper z (hbox hz) e]⟩
  have hmoon : ∀ {z : ℂ}, z ∈ halfMoon ↔
      (z.re + 1 / 2) ^ 2 + z.im ^ 2 < 1 ∧ 1 < (z.re - 1 / 2) ^ 2 + z.im ^ 2 := fun {z} => by
    rw [halfMoon, Set.mem_sdiff, show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, mem_balls_real.1, mem_balls_real.2.1,
      not_le, sub_neg_eq_add]
  have hS : IsOpen halfMoon := pieces_open.1
  have hoff : ∀ z ∈ halfMoon,
      φ z ∉ circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower ∪
        circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper := fun z hz => by
    obtain ⟨h1, h2⟩ := hmoon.1 hz
    rw [mem_union, (hcirc (ball_subset_closedBall hz.1)).1,
      (hcirc (ball_subset_closedBall hz.1)).2]
    rintro (e | e) <;> linarith
  have hbd : ∀ z ∈ E '' closedBall 0 1, z ∉ halfMoon →
      φ z ∈ circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower ∪
        circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper := fun z hz hzS => by
    rw [mem_union, (hcirc (hK hz)).1, (hcirc (hK hz)).2]
    exact (IsFingerDisc.closed_pieces.2.1 ⟨hcl.le hz, hzS⟩).imp mem_spheres_iff.1.1
      mem_spheres_iff.2.1
  have hsub : E '' closedBall 0 1 ⊆ sidedBox := hK.trans hbox
  refine ⟨fun z hz => connectedComponentIn_plane
    (D := h.isStraightFinger.isFingerDisc.pairData.addPair) h.isDisc hEc hop hS hsub hoff hbd hz,
    ?_⟩
  obtain ⟨hpair, hcount⟩ := verticalPair_spec (c := 0) (by norm_num)
  rw [← hcount]
  refine isPolygonRegion_plane (D := h.isStraightFinger.isFingerDisc.pairData.addPair) h.isDisc
    hEc hop hS hsub hoff hbd hEi (hpair ▸ toFinite _) ?_ (fun z hz => ?_) ?_
  · rintro z ⟨hre, hu⟩
    rw [hcl]
    have hm := (mem_spheres_iff (z := z)).1.2 (commonPair_spec.2 ⟨hre, hu⟩).1
    exact ⟨sphere_subset_closedBall hm, fun hb => (mem_ball.1 hb).ne (mem_spheres_iff.2.2 hu)⟩
  · rw [mem_inter_iff, (hcirc (hK hz)).1, (hcirc (hK hz)).2]
    exact commonPair_spec
  intro v hv
  obtain ⟨hre, hu⟩ := hv
  obtain ⟨hva, -⟩ := commonPair_spec.2 ⟨hre, hu⟩
  have him : v.im ≠ 0 := fun e => by rw [hre, e] at hu; norm_num at hu
  refine ⟨sidedBox ∩ {u | u.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ u.im ∈ Ioi (-4 : ℝ)},
    fun u => 1 - ((u.re + 1 / 2) ^ 2 + u.im ^ 2),
    fun u => (u.re - 1 / 2) ^ 2 + u.im ^ 2 - 1,
    h.isDisc.isOpen.inter ((isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioi.preimage Complex.continuous_im)),
    ⟨hbox (sphere_subset_closedBall (mem_spheres_iff.1.2 hva)), ⟨by linarith, by linarith⟩,
      by show (-4 : ℝ) < v.im; nlinarith⟩,
    inter_subset_left, by fun_prop, by fun_prop, fun u hu' => ?_, ?_,
    fun u _ => by rw [hmoon]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩⟩
  · obtain ⟨hbu, hur, hui⟩ := hu'
    rw [(h.mem_addPair_circles_iff hbu).1, (h.mem_addPair_circles_iff hbu).2,
      or_iff_left fun e => by linarith [h.lt _ e, hur.2],
      or_iff_left fun e => by linarith [h.mem_upper u hbu e, show -4 < u.im from hui]]
    constructor <;> constructor <;> intro <;> linarith
  · refine fun i => frequently_signs (La := fun d => -(d.re + 2 * v.im * d.im))
      (Qa := fun d => -(d.re ^ 2 + d.im ^ 2)) (Lb := fun d => -d.re + 2 * v.im * d.im)
      (Qb := fun d => d.re ^ 2 + d.im ^ 2) (fun d t => ?_) (fun d t => ?_) (fun x y => ?_) i
    · simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        hre]
      rw [hre] at hva
      linear_combination (-1 : ℝ) * hva
    · simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        hre]
      rw [hre] at hu
      linear_combination hu
    · refine ⟨⟨-((x + y) / 2), (y - x) / (4 * v.im)⟩, ?_, ?_⟩ <;> field_simp <;> ring

include h in
/-- A region with a basepoint keeps it outside the two new discs. -/
theorem basepoint_mem_component {y : D.Surface} (hy : y ∈ offFinger h)
    (hK : y ∉ φ '' (closedBall (-(1 / 2) : ℂ) 1 ∪ closedBall (1 / 2) 1)) {m : Fin D.k}
    (hm : D.w m ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ y) :
    D.w m ∈ connectedComponentIn (offFinger h) y := by
  set U := connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ y with hU
  have hcore : coreBox ⊆ sidedBox := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hW := h.isPreconnected_diff_coreBox hU hm
  have hoff₀ := (h.mem_offFinger_iff.1 hy).1
  have hsub : U \ φ '' coreBox ⊆ offFinger h := fun x hx => by
    refine h.mem_offFinger_iff.2 ⟨connectedComponentIn_subset _ _ hx.1, ?_⟩
    rintro ⟨z, hz, rfl⟩
    refine hx.2 (mem_image_of_mem φ ?_)
    rcases hz with hz | hz <;>
      [have e := mem_spheres_iff.1.1 hz; have e := mem_spheres_iff.2.1 hz] <;>
      exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  have hwm : D.w m ∈ U \ φ '' coreBox := ⟨hm, fun hm' =>
    disjoint_left.1 h.avoids (image_mono hcore hm') (Or.inl ⟨m, rfl⟩)⟩
  suffices ∃ x ∈ connectedComponentIn (offFinger h) y, x ∈ U \ φ '' coreBox by
    obtain ⟨x, hx, hxW⟩ := this
    rw [connectedComponentIn_eq hx]
    exact hW.subset_connectedComponentIn hxW hsub hwm
  by_cases hcy : y ∈ φ '' coreBox
  swap
  · exact ⟨y, mem_connectedComponentIn hy, mem_connectedComponentIn hoff₀, hcy⟩
  obtain ⟨z, hz, rfl⟩ := hcy
  have hre : z.re ∈ Ioo (-(11 / 5) : ℝ) 3 := ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have hC : z.re ∉ C := fun e => hoff₀ (Or.inl ((h.mem_lower z (hcore hz)).2 e))
  obtain ⟨T, hT, hT2, hge⟩ : ∃ T : ℝ, (T = 2 ∨ T = -2) ∧
      T ∈ Ioo (-4 : ℝ) 3 ∧ ∀ s ∈ uIcc z.im T, z.im ^ 2 ≤ s ^ 2 ∧ s ∈ Ioo (-4 : ℝ) 3 := by
    rcases le_total 0 z.im with h0 | h0
    · refine ⟨2, Or.inl rfl, by norm_num, fun s hs => ?_⟩
      rw [uIcc_of_le (by linarith [hz.2.2])] at hs
      exact ⟨by nlinarith [hs.1], by linarith [hs.1], by linarith [hs.2]⟩
    · refine ⟨-2, Or.inr rfl, by norm_num, fun s hs => ?_⟩
      rw [uIcc_of_ge (by linarith [hz.2.1])] at hs
      exact ⟨by nlinarith [hs.2], by linarith [hs.1], by linarith [hs.2]⟩
  set S := (fun s : ℝ => φ ⟨z.re, s⟩) '' uIcc z.im T
  have hbox : ∀ s ∈ uIcc z.im T, (⟨z.re, s⟩ : ℂ) ∈ sidedBox := fun s hs =>
    ⟨hre, by linarith [(hge s hs).2.1], (hge s hs).2.2⟩
  have hSc : IsPreconnected S := isPreconnected_uIcc.image _
    (h.isDisc.contMDiffOn.continuousOn.comp
      ((Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn) hbox)
  have hold : S ⊆ (circleSet D.lower ∪ circleSet D.upper)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    exact h.notMem_old (v := ⟨z.re, s⟩) hre (hge s hs).2 hC
  have hnew : S ⊆ offFinger h := by
    rintro _ ⟨s, hs, rfl⟩
    refine h.mem_offFinger_iff.2 ⟨hold ⟨s, hs, rfl⟩, ?_⟩
    rintro ⟨w, hw, he⟩
    have hwbox : w ∈ sidedBox := by
      refine fingerBox_subset (closedBall_subset_fingerBox ?_)
      exact hw.elim (fun e => (BP.ball_half_subset (c := -(1 / 2)) (by simp)).2.1 e)
        fun e => (BP.ball_half_subset (c := 1 / 2) (by simp)).2.1 e
    obtain rfl := h.isDisc.injOn hwbox (hbox s hs) he
    refine hK (mem_image_of_mem φ ?_)
    have hs2 := (hge s hs).1
    simp only [mem_union, mem_spheres_iff.1, mem_spheres_iff.2] at hw
    simp only [mem_union, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_neg,
      mem_balls_real.2.1, sub_neg_eq_add]
    exact hw.imp (fun e => by linarith) fun e => by linarith
  have hzS : φ z ∈ S := ⟨z.im, left_mem_uIcc, rfl⟩
  refine ⟨φ ⟨z.re, T⟩, hSc.subset_connectedComponentIn hzS hnew ⟨T, right_mem_uIcc, rfl⟩,
    hSc.subset_connectedComponentIn hzS hold ⟨T, right_mem_uIcc, rfl⟩, ?_⟩
  rintro ⟨w, hw, he⟩
  obtain rfl := h.isDisc.injOn (hcore hw) (hbox T right_mem_uIcc) he
  rcases hT with rfl | rfl
  · linarith [show (2 : ℝ) ≤ 1 from hw.2.2]
  · linarith [show (-1 : ℝ) ≤ -2 from hw.2.1]

include h in
/-- **A sided finger keeps a diagram nice.** -/
theorem isNiceForW_stabilised (hn : IsNiceForW D) :
    IsNiceForW h.isStraightFinger.isFingerDisc.stabilised := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set P := h.isStraightFinger.isFingerDisc.pairData with hP
  intro y hy hd
  replace hy : y ∈ offFinger h := hy
  obtain ⟨hy₀, hys⟩ := h.mem_offFinger_iff.1 hy
  have hcore : closedBall (-(1 / 2) : ℂ) 1 ∪ closedBall (1 / 2) 1 ⊆ closedBall 0 2 :=
    union_subset (BP.ball_half_subset (by simp)).2.2 (BP.ball_half_subset (by simp)).2.2
  by_cases hyK : y ∈ φ '' (closedBall (-(1 / 2) : ℂ) 1 ∪ closedBall (1 / 2) 1)
  · obtain ⟨z, hz, rfl⟩ := hyK
    have hzs : z ∉ sphere (-(1 / 2) : ℂ) 1 ∧ z ∉ sphere (1 / 2 : ℂ) 1 :=
      ⟨fun e => hys (mem_image_of_mem φ (Or.inl e)), fun e => hys (mem_image_of_mem φ (Or.inr e))⟩
    by_cases ha : z ∈ closedBall (-(1 / 2) : ℂ) 1
    · have ha' : z ∈ ball (-(1 / 2) : ℂ) 1 := lt_of_le_of_ne ha hzs.1
      by_cases hb : z ∈ closedBall (1 / 2 : ℂ) 1
      · -- the lens
        have hb' : z ∈ ball (1 / 2 : ℂ) 1 := lt_of_le_of_ne hb hzs.2
        have hl : lensSet ⊆ closedBall (0 : ℂ) 2 := fun v hv =>
          hcore (Or.inl (ball_subset_closedBall hv.1))
        refine absurd ?_ (disjoint_right.1 hd (mem_range_self (0 : Fin (D.k + 1))))
        refine (((convex_ball (-(1 / 2) : ℂ) 1).inter (convex_ball _ _)).isPreconnected.image φ
          (h.isDisc.contMDiffOn.continuousOn.mono (hl.trans
            (closedBall_subset_fingerBox.trans fingerBox_subset)))).subset_connectedComponentIn
          (mem_image_of_mem φ ⟨ha', hb'⟩) ?_
          (mem_image_of_mem φ (show (0 : ℂ) ∈ _ from ⟨by simp; norm_num, by simp; norm_num⟩))
        rintro _ ⟨v, hv, rfl⟩
        have hvb := fingerBox_subset (closedBall_subset_fingerBox (hl hv))
        have h1 := hv.1
        have h2 := hv.2
        rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by norm_num, mem_balls_real.1,
          sub_neg_eq_add] at h1
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, mem_balls_real.1] at h2
        refine ⟨mem_univ _, ?_⟩
        rw [mem_union, (h.mem_addPair_circles_iff hvb).1, (h.mem_addPair_circles_iff hvb).2]
        rintro ((e | e) | (e | e))
        · linarith
        · nlinarith [h.lt _ e]
        · linarith
        · nlinarith [h.mem_upper v hvb e]
      · have hc := h.isPolygonRegion_halfMoon
        refine Or.inl ?_
        show IsPolygonRegion _ _ _ _ (connectedComponentIn (offFinger h) (φ z))
        rw [hc.1 z ⟨ha', hb⟩]
        exact hc.2
    · have htip : z ∈ fingerTip := ⟨lt_of_le_of_ne (hz.resolve_left ha) hzs.2, ha⟩
      obtain ⟨n, hn', hp⟩ := h.isPolygonRegion_of_mem_fingerTip htip fun e => hy.2 (Or.inl e)
      rcases hn' with rfl | rfl
      exacts [Or.inl hp, Or.inr hp]
  set Q := connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ y with hQdef
  have hQw : Disjoint Q (range D.w) := by
    rw [disjoint_right]
    rintro _ ⟨m, rfl⟩ hm
    refine disjoint_left.1 hd (h.basepoint_mem_component hy hyK hm) ?_
    exact ⟨m.succ, by simp [IsFingerDisc.stabilised]⟩
  have hyQ : y ∈ Q := mem_connectedComponentIn hy₀
  by_cases hmeet : ∃ z ∈ closedBall (-(1 / 2) : ℂ) 1 ∪ closedBall (1 / 2) 1, φ z ∈ Q
  · -- a cell crossed by the finger
    obtain ⟨z, hz, hzQ⟩ := hmeet
    have hz2 := hcore hz
    rw [mem_closedBall_zero_iff] at hz2
    have hzre := abs_le.1 ((Complex.abs_re_le_norm z).trans hz2)
    have hzim := abs_le.1 ((Complex.abs_im_le_norm z).trans hz2)
    have hbre : z.re ∈ Ioo (-(11 / 5) : ℝ) 3 := ⟨by linarith [hzre.1], by linarith [hzre.2]⟩
    have hbim : z.im ∈ Ioo (-4 : ℝ) 3 := ⟨by linarith [hzim.1], by linarith [hzim.2]⟩
    have hC : z.re ∉ C := fun e => connectedComponentIn_subset _ _ hzQ
      (Or.inl ((h.mem_lower z ⟨hbre, by linarith [hbim.1], hbim.2⟩).2 e))
    have hQx : cellRegion D φ z.re = Q :=
      (connectedComponentIn_eq (h.mem_cellRegion_self hbre hbim hC)).trans
        (connectedComponentIn_eq hzQ).symm
    rw [← hQx] at hyQ hQw
    by_cases hlo : ∃ c ∈ C, c < z.re
    swap
    · -- the first cell has the basepoint of the finger
      exfalso
      have hgap : ∀ c ∈ C, c ∉ uIcc (0 : ℝ) z.re := fun c hc hcI => by
        rcases (mem_uIcc.1 hcI) with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact hlo ⟨c, hc, h2.lt_of_ne fun e => hC (e ▸ hc)⟩
        · linarith [h.lt c hc]
      have hbox : uIcc (0 : ℝ) z.re ⊆ Ioo (-(11 / 5) : ℝ) 3 := by
        rintro t ht
        rcases mem_uIcc.1 ht with ⟨a, b⟩ | ⟨a, b⟩ <;>
          exact ⟨by linarith [hbre.1], by linarith [hbre.2]⟩
      have hsl : ∀ x ∈ uIcc (0 : ℝ) z.re, φ (0 : ℝ) ∈ cellRegion D φ x := fun x hx =>
        h.slab_subset (convex_uIcc _ _) hbox hgap hx
          ⟨((0 : ℝ) : ℂ), ⟨by simp, by norm_num⟩, rfl⟩
      refine disjoint_left.1 hQw ?_ (mem_range_self j)
      have : cellRegion D φ 0 = cellRegion D φ z.re :=
        (connectedComponentIn_eq (hsl 0 left_mem_uIcc)).trans
          (connectedComponentIn_eq (hsl z.re right_mem_uIcc)).symm
      exact this ▸ h.start
    obtain ⟨c₀, hc₀, hc₀x⟩ := hlo
    have hx9 : 9 / 10 < z.re := (h.lt c₀ hc₀).trans hc₀x
    have hx2 : z.re < 2 := by
      rcases hz with hz | hz
      · rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by norm_num, mem_balls_real.2.1] at hz
        nlinarith
      · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, mem_balls_real.2.1] at hz
        nlinarith
    obtain ⟨a, b, g, hab⟩ := exists_tipGap (C := C) (x := z.re) ⟨by linarith, hx2⟩ hC
    have haC : a ∈ C := g.left.resolve_left fun e =>
      g.notMem c₀ hc₀ ⟨by linarith [h.lt c₀ hc₀], hc₀x.trans hab.2⟩
    show IsPolygonRegion _ _ _ 2 (connectedComponentIn (offFinger h) y) ∨
      IsPolygonRegion _ _ _ 4 (connectedComponentIn (offFinger h) y)
    refine Or.inr ?_
    rcases g.right with rfl | hbC
    · -- the last cell
      have hmax : ∀ c ∈ C, c ≤ a := fun c hc => by
        by_contra hlt
        exact g.notMem c hc ⟨not_le.1 hlt, by linarith [h.lt_three_halves c hc]⟩
      have hx : z.re ∈ Ioo a 3 := ⟨hab.1, hbre.2⟩
      rw [(h.component_beyond haC hmax hx hQw).2 y ⟨hyQ, fun e =>
        hyK (image_mono (inter_subset_right.trans subset_union_right) e)⟩]
      exact h.isPolygonRegion_beyond haC hmax hx hQw
    · -- a middle cell
      have hgap : ∀ c ∈ C, c ∉ Ioo a b := g.notMem
      rcases region_cases_middle (c := a) (c' := b) hyQ with e | ⟨w, hw, rfl⟩ | ⟨w, rfl, hwre, hwim⟩
      · rw [(h.component_above haC hbC hab hgap).2 y e]
        exact h.isPolygonRegion_above haC hbC hab hgap
      · rw [h.component_below haC hbC hgap hw]
        exact h.isPolygonRegion_below haC hbC g.lt hgap
      · refine absurd (mem_image_of_mem φ ?_) hyK
        refine Or.inr ?_
        have h1 := h.lt a haC
        have h2 := h.lt_three_halves b hbC
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, mem_balls_real.2.1]
        have hsq : arcHeight w.re ^ 2 = 1 - (w.re - 1 / 2) ^ 2 :=
          (arcHeight_pos (by linarith [hwre.1]) (by linarith [hwre.2])).2
        nlinarith [pow_le_pow_left₀ (abs_nonneg _) hwim 2, sq_abs w.im]
  -- a region away from the finger
  push Not at hmeet
  set K := φ '' (closedBall (-(1 / 2) : ℂ) 1 ∪ closedBall (1 / 2) 1)
  have hKc : IsClosed K := ((((isCompact_closedBall _ _).union (isCompact_closedBall _ _))
    ).image_of_continuousOn (h.isDisc.contMDiffOn.continuousOn.mono
      (hcore.trans (closedBall_subset_fingerBox.trans fingerBox_subset)))).isClosed
  have hcl : closure Q ⊆ Kᶜ := by
    rintro x hx ⟨z, hz, rfl⟩
    have hz2 := hcore hz
    rw [mem_closedBall_zero_iff] at hz2
    have hzre := abs_le.1 ((Complex.abs_re_le_norm z).trans hz2)
    have hzim := abs_le.1 ((Complex.abs_im_le_norm z).trans hz2)
    by_cases hC : z.re ∈ C
    · set W := Ioo (-(3 / 2) : ℝ) (3 / 2) ×ℂ Ioo (-4 : ℝ) 3
      have hW : W ⊆ sidedBox := fun u hu =>
        ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, by linarith [hu.2.1], hu.2.2⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, huQ⟩ := mem_closure_iff.1 hx _
        (h.isDisc.isOpen_image (isOpen_Ioo.reProdIm isOpen_Ioo) hW)
        (mem_image_of_mem φ (show z ∈ W from ⟨⟨by linarith [h.lt _ hC], h.lt_three_halves _ hC⟩,
          by linarith [hzim.1], by linarith [hzim.2]⟩))
      have huC : u.re ∉ C := fun e => connectedComponentIn_subset _ _ huQ
        (Or.inl ((h.mem_lower u (hW hu)).2 e))
      have hre : u.re ∈ Ioo (-(11 / 5) : ℝ) 3 := (hW hu).1
      refine hmeet (u.re : ℂ) ?_ ?_
      · simp only [mem_union, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_neg, mem_balls_real.2.1, Complex.ofReal_re, Complex.ofReal_im]
        rcases le_total 0 u.re with e | e
        · exact Or.inr (by nlinarith [hu.1.2])
        · exact Or.inl (by nlinarith [hu.1.1])
      · rw [hQdef, connectedComponentIn_eq huQ,
          ← connectedComponentIn_eq (h.mem_cellRegion_self hre hu.2 huC)]
        exact h.slab_subset (convex_singleton u.re) (singleton_subset_iff.2 hre)
          (fun c hc e => huC (mem_singleton_iff.1 e ▸ hc)) rfl
          ⟨(u.re : ℂ), ⟨by simp, by norm_num⟩, rfl⟩
    · have hoff := h.notMem_old (v := z) ⟨by linarith [hzre.1], by linarith [hzre.2]⟩
        ⟨by linarith [hzim.1], by linarith [hzim.2]⟩ hC
      have hopen : IsOpen (circleSet D.lower ∪ circleSet D.upper)ᶜ :=
        ((isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1).union
          (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2)).isOpen_compl
      obtain ⟨v, hv, hvQ⟩ := mem_closure_iff.1 hx _ hopen.connectedComponentIn
        (mem_connectedComponentIn (show φ z ∈ (circleSet D.lower ∪ circleSet D.upper)ᶜ from hoff))
      refine hmeet z hz ?_
      rw [hQdef, connectedComponentIn_eq hvQ, ← connectedComponentIn_eq hv]
      exact mem_connectedComponentIn hoff
  have hsame : ∀ x ∉ K, (x ∈ circleSet P.addPair.lower ↔ x ∈ circleSet D.lower) ∧
      (x ∈ circleSet P.addPair.upper ↔ x ∈ circleSet D.upper) := fun x hx => by
    rw [P.circleSet_lower, P.circleSet_upper,
      show range P.a = φ '' sphere (-(1 / 2)) 1 from range_discCircle φ _,
      show range P.b = φ '' sphere (1 / 2) 1 from range_discCircle φ _]
    exact ⟨or_iff_right fun e =>
        hx (image_mono (sphere_subset_closedBall.trans subset_union_left) e),
      or_iff_right fun e =>
        hx (image_mono (sphere_subset_closedBall.trans subset_union_right) e)⟩
  have hRF : connectedComponentIn (offFinger h) y = Q := by
    refine subset_antisymm (connectedComponentIn_mono y fun x hx => (h.mem_offFinger_iff.1 hx).1)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn hyQ fun x hx => ?_)
    refine ⟨mem_univ _, fun e => connectedComponentIn_subset _ _ hx ?_⟩
    have hs := hsame x (hcl (subset_closure hx))
    exact e.imp hs.1.1 hs.2.1
  have hQ₀ : Q = connectedComponentIn (univ \ (circleSet D.lower ∪ circleSet D.upper)) y := by
    rw [hQdef, compl_eq_univ_sdiff]
  set g : (Kᶜ : Set D.Surface) → D.Surface := Subtype.val
  have hg : IsOpenEmbedding g := hKc.isOpen_compl.isOpenEmbedding_subtypeVal
  have hyK' : y ∉ K := hyK
  have hiff : ∀ n, IsPolygonRegion univ (circleSet D.lower) (circleSet D.upper) n Q →
      IsPolygonRegion univ (circleSet P.addPair.lower) (circleSet P.addPair.upper) n Q :=
    fun n hn' => by
      rw [INV.isPolygonRegion_preimage_iff hg (x := ⟨y, hyK'⟩) hRF.symm hyQ
        (by rwa [Subtype.range_coe]) (fun _ => P.addPair.exists_isCrossingChart),
        show g ⁻¹' circleSet P.addPair.lower = g ⁻¹' circleSet D.lower from
          ext fun x => (hsame x x.2).1,
        show g ⁻¹' circleSet P.addPair.upper = g ⁻¹' circleSet D.upper from
          ext fun x => (hsame x x.2).2]
      exact (INV.isPolygonRegion_preimage_iff hg (x := ⟨y, hyK'⟩) hQ₀ hyQ
        (by rwa [Subtype.range_coe]) (fun _ => D.exists_isCrossingChart)).1 hn'
  show IsPolygonRegion _ _ _ 2 (connectedComponentIn (offFinger h) y) ∨
    IsPolygonRegion _ _ _ 4 (connectedComponentIn (offFinger h) y)
  rw [hRF]
  rcases hn y ⟨mem_univ _, hy₀⟩ (hQ₀ ▸ hQw) with e | e
  exacts [Or.inl (hiff 2 (hQ₀.symm ▸ e)), Or.inr (hiff 4 (hQ₀.symm ▸ e))]

end FurtherProofs.RationalSurgery.FloerAnalysis.BP.IsSidedFinger

end
