/-
The chord of a polygon in the neck cuts it into the parts at the two sides.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.CellOfGlued.Chord
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.Subdivision

/-!
# Cutting a polygon at the neck

A polygon that reads the sectors of one chord meets the circle of radius `5/8` about the puncture
in one arc with its ends on the boundary.  This arc is a crosscut of the closed disc: the inside
of one of its two halves is the part of the inside of the polygon outside that circle.

## Main definitions

* `FloerTheory.BorderedPairing.outerClosed`, `outerOpen`: the outside of the circle.
* `FloerTheory.BorderedPairing.cutArc`: the arc in the closed disc.

## Main results

* `FloerTheory.BorderedPairing.ChordAt.exists_cut`: the cut.
-/

open scoped Manifold Topology Real
open Set Filter Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
  FloerAnalysis.Cells
open FloerAnalysis.NICE (circlePoint arc norm_circlePoint circlePoint_ne circlePoint_add_two_pi
  continuous_circlePoint exists_circlePoint_eq)

noncomputable section

namespace FloerTheory.BorderedPairing

open CutBand

/-- An arc of the circle shorter than a turn is an arc. -/
theorem isArc_arc {a b : ℝ} (hab : a < b) (hb : b < a + 2 * π) :
    Jordan.IsArc (arc a b) (circlePoint a) (circlePoint b) := by
  refine Jordan.IsArc.of_Icc hab continuous_circlePoint.continuousOn fun u hu v hv he => ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact circlePoint_ne h (by linarith [hu.1, hv.2]) he
  · exact circlePoint_ne h (by linarith [hv.1, hu.2]) he.symm

/-- Two arcs that go once round make up the circle and meet at their ends. -/
theorem arc_union_inter {a b : ℝ} (hab : a < b) (hb : b < a + 2 * π) :
    arc a b ∪ arc b (a + 2 * π) = sphere (0 : ℂ) 1 ∧
      arc a b ∩ arc b (a + 2 * π) = {circlePoint a, circlePoint b} := by
  refine ⟨Subset.antisymm ?_ fun ξ hξ => ?_, Subset.antisymm ?_ ?_⟩
  · rintro _ (⟨u, -, rfl⟩ | ⟨u, -, rfl⟩) <;> exact mem_sphere_zero_iff_norm.2 (norm_circlePoint u)
  · obtain ⟨u, hu, rfl⟩ := exists_circlePoint_eq a (mem_sphere_zero_iff_norm.1 hξ)
    rcases le_or_gt u b with h | h
    exacts [.inl ⟨u, ⟨hu.1, h⟩, rfl⟩, .inr ⟨u, ⟨h.le, hu.2.le⟩, rfl⟩]
  · rintro _ ⟨⟨u, hu, rfl⟩, v, hv, he⟩
    rcases (hu.2.trans hv.1).eq_or_lt with h | h
    · right
      rw [show u = b by linarith [hu.2, hv.1]]
      rfl
    rcases (show v ≤ u + 2 * π by linarith [hu.1, hv.2]).eq_or_lt with h' | h'
    · left
      rw [show u = a by linarith [hu.1, hv.2]]
    · exact absurd he.symm (circlePoint_ne h h')
  · rintro _ (rfl | rfl)
    · exact ⟨⟨a, left_mem_Icc.2 hab.le, rfl⟩,
        ⟨a + 2 * π, right_mem_Icc.2 hb.le, circlePoint_add_two_pi a⟩⟩
    · exact ⟨⟨b, right_mem_Icc.2 hab.le, rfl⟩, b, left_mem_Icc.2 hb.le, rfl⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The surface outside the open disc of radius `5/8` at the puncture. -/
def outerClosed : Set H.Surface := (H.endChart.symm '' ball 0 (5 / 8))ᶜ

/-- The surface outside the closed disc of that radius. -/
def outerOpen : Set H.Surface := (H.endChart.symm '' closedBall 0 (5 / 8))ᶜ

/-- The outside with the circle is compact. -/
theorem isCompact_outerClosed : IsCompact (outerClosed H) :=
  (H.endChart.isOpen_image_symm_of_subset_target isOpen_ball fun z hz =>
    mem_endChart_target H ((mem_ball_zero_iff.1 hz).trans (by norm_num))).isClosed_compl.isCompact

/-- The outside is open. -/
theorem isOpen_outerOpen : IsOpen (outerOpen H) := by
  refine (IsCompact.isClosed ?_).isOpen_compl
  refine (isCompact_closedBall _ _).image_of_continuousOn (H.endChart.continuousOn_symm.mono ?_)
  exact fun z hz => mem_endChart_target H
    ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num))

/-- The outside is in the outside with the circle. -/
theorem outerOpen_subset : outerOpen H ⊆ outerClosed H :=
  compl_subset_compl.2 (image_mono ball_subset_closedBall)

/-- A point outside is outside the disc of radius `1/2`. -/
theorem outerClosed_notMem {x : H.Surface} (hx : x ∈ outerClosed H) :
    x ∉ H.endChart.symm '' ball 0 (1 / 2) := fun h =>
  hx (image_mono (ball_subset_ball (by norm_num)) h)

/-- A point outside with the circle is outside or on the circle. -/
theorem outerClosed_cases {x : H.Surface} (hx : x ∈ outerClosed H) :
    x ∈ outerOpen H ∨ ∃ w : ℂ, ‖w‖ = 5 / 8 ∧ H.endChart.symm w = x := by
  by_contra hc
  push Not at hc
  obtain ⟨w, hw, rfl⟩ : x ∈ H.endChart.symm '' closedBall 0 (5 / 8) := not_not.1 hc.1
  exact hc.2 w (le_antisymm (mem_closedBall_zero_iff.1 hw)
    (not_lt.1 fun h => hx ⟨w, mem_ball_zero_iff.2 h, rfl⟩)) rfl

/-- A crossing is outside. -/
theorem crossing_mem_outerOpen {x : H.Surface} (hx : x ∉ H.endChart.source) : x ∈ outerOpen H :=
  notMem_disc H hx (closedBall_subset_ball (by norm_num))

variable {H} {Y : Type*} [TopologicalSpace Y]

/-- The points of the closed disc that a map sends to the circle. -/
def cutArc (ι : OpenPartialHomeomorph H.Surface Y) (d : ℂ → Y) : Set ℂ :=
  {z ∈ closedBall (0 : ℂ) 1 | ∃ w : ℂ, ‖w‖ = 5 / 8 ∧ ι (H.endChart.symm w) = d z}

variable [ChartedSpace ℂ Y] [RiemannSurface Y] {n : ℕ} {P : CurvePair Y n} {f : Y → ℤ}
  {c : Fin (4 * k) × Fin (4 * k)} {ι : OpenPartialHomeomorph H.Surface Y} {d : ℂ → Y}

/-- A point of the disc that goes inside the polygon is inside the disc. -/
theorem mem_ball_of_mem_interior (hd : P.IsPolygonDisc f d) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hi : d z ∈ interior (P.polygonSet f)) :
    z ∈ ball (0 : ℂ) 1 := by
  by_contra hb
  exact (hd.mem_frontier (closedBall_sdiff_ball (x := (0 : ℂ)) (ε := 1) ▸ ⟨hz, hb⟩)).2 hi

namespace ChordAt

variable (h : ChordAt H ι P f c)
include h

omit [RiemannSurface Y] in
/-- The outside in the surface. -/
theorem outer_sets : IsOpen (ι '' outerOpen H) ∧ IsCompact (ι '' outerClosed H) :=
  ⟨ι.isOpen_image_of_subset_source (isOpen_outerOpen H) fun x hx =>
      h.piece.mem_source x (outerClosed_notMem H (outerOpen_subset H hx)),
    (isCompact_outerClosed H).image_of_continuousOn (ι.continuousOn.mono fun x hx =>
      h.piece.mem_source x (outerClosed_notMem H hx))⟩

omit [RiemannSurface Y] in
/-- The circle is not outside. -/
theorem circle_notMem_outer {w : ℂ} (hw : ‖w‖ = 5 / 8) :
    ι (H.endChart.symm w) ∉ ι '' outerOpen H := by
  rintro ⟨x, hx, he⟩
  have hd : H.endChart.symm w ∉ H.endChart.symm '' ball 0 (1 / 2) := fun h' => by
    have := (symm_mem_ball_iff H (by rw [hw]; norm_num) (by norm_num)).1 h'
    rw [hw] at this
    norm_num at this
  rw [ι.injOn (h.piece.mem_source x (outerClosed_notMem H (outerOpen_subset H hx)))
    (h.piece.mem_source _ hd) he] at hx
  exact hx ⟨w, mem_closedBall_zero_iff.2 hw.le, rfl⟩

/-- The arc is an arc of the closed disc with its ends on the circle and the rest inside. -/
theorem exists_isArc_cutArc (hd : P.IsPolygonDisc f d) :
    ∃ p q : ℂ, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ Jordan.IsArc (cutArc ι d) p q ∧
      cutArc ι d ⊆ ball 0 1 ∪ {p, q} := by
  obtain ⟨hh, hπ, -, -⟩ := chord_bounds (H := H) h.lt
  set m := chordMid H c
  set t := chordHalf H c
  set δ : ℝ → Y := fun s => ι (H.endChart.symm (polar m (5 / 8, s)))
  have hw : ∀ s, ‖polar m (5 / 8, s)‖ = 5 / 8 := fun s => norm_polar (p := (5 / 8, s)) (by norm_num)
  have hwI : ∀ s, ‖polar m (5 / 8, s)‖ ∈ Ioo (1 / 2 : ℝ) 1 := fun s => by
    rw [hw]; norm_num
  have hoff : ∀ s ∈ Icc (-t) t, offset m (polar m (5 / 8, s)) = s := fun s hs =>
    offset_polar (p := (5 / 8, s)) (by norm_num) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsrc : ∀ s, H.endChart.symm (polar m (5 / 8, s)) ∈ ι.source := fun s =>
    h.piece.mem_source _ fun h' =>
      ((symm_mem_ball_iff H (hwI s).2 (by norm_num)).1 h').not_gt (hwI s).1
  have hδK : ∀ s ∈ Icc (-t) t, δ s ∈ d '' closedBall 0 1 := fun s hs => by
    rw [hd.image_closedBall]
    exact (h.mem_polygonSet_iff (hwI s)).2 ((hoff s hs).symm ▸ abs_le.2 hs)
  have hδc : Continuous δ := continuous_iff_continuousAt.2 fun s =>
    ContinuousAt.comp (g := ι) (ι.continuousAt (hsrc s)) (ContinuousAt.comp (g := H.endChart.symm)
      (H.endChart.continuousAt_symm (mem_endChart_target H (hwI s).2))
      (continuous_polar.comp (Continuous.prodMk_right (5 / 8 : ℝ))).continuousAt)
  have : Nonempty Y := ⟨δ 0⟩
  set γ : ℝ → ℂ := fun s => Function.invFunOn d (closedBall 0 1) (δ s)
  have hγ : ∀ s ∈ Icc (-t) t, γ s ∈ closedBall (0 : ℂ) 1 ∧ d (γ s) = δ s := fun s hs =>
    ⟨Function.invFunOn_mem (hδK s hs), Function.invFunOn_eq (hδK s hs)⟩
  have hγc : ContinuousOn γ (Icc (-t) t) :=
    (Jordan.continuousOn_invFunOn (isCompact_closedBall 0 1) hd.continuousOn hd.injOn).comp
      hδc.continuousOn hδK
  have hγi : InjOn γ (Icc (-t) t) := fun s hs s' hs' he => by
    have he' : δ s = δ s' := by rw [← (hγ s hs).2, ← (hγ s' hs').2, he]
    have := H.endChart.symm.injOn (mem_endChart_target H (hwI s).2)
      (mem_endChart_target H (hwI s').2) (ι.injOn (hsrc s) (hsrc s') he')
    rw [← hoff s hs, ← hoff s' hs', this]
  have himg : cutArc ι d = γ '' Icc (-t) t := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hz, w, hwn, he⟩
      have hK : ι (H.endChart.symm w) ∈ P.polygonSet f :=
        he ▸ hd.image_closedBall ▸ mem_image_of_mem d hz
      have ho := abs_le.1 ((h.mem_polygonSet_iff (by rw [hwn]; norm_num)).1 hK)
      refine ⟨offset m w, ho, ?_⟩
      have : δ (offset m w) = d z := by
        simp only [δ]
        rw [← hwn, polar_offset, he]
      simp only [γ, this]
      exact hd.injOn.leftInvOn_invFunOn hz
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨(hγ s hs).1, _, hw s, (hγ s hs).2.symm⟩
  have hsph : ∀ s ∈ Icc (-t) t, |s| = t → ‖γ s‖ = 1 := fun s hs he => by
    refine le_antisymm (mem_closedBall_zero_iff.1 (hγ s hs).1) (not_lt.1 fun hlt => ?_)
    have := hd.mem_interior (mem_ball_zero_iff.2 hlt)
    rw [(hγ s hs).2, h.mem_interior_iff (hwI s), hoff s hs, he] at this
    exact lt_irrefl _ this
  refine ⟨γ (-t), γ t, hsph _ (left_mem_Icc.2 (by linarith)) (by rw [abs_neg, abs_of_pos hh]),
    hsph _ (right_mem_Icc.2 (by linarith)) (abs_of_pos hh),
    himg ▸ Jordan.IsArc.of_Icc (by linarith) hγc hγi, ?_⟩
  rw [himg]
  rintro _ ⟨s, hs, rfl⟩
  rcases (abs_le.2 hs : |s| ≤ t).eq_or_lt with he | hlt
  · refine .inr ?_
    rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl
    exacts [.inr rfl, .inl rfl]
  · refine .inl (mem_ball_of_mem_interior hd (hγ s hs).1 ?_)
    rw [(hγ s hs).2, h.mem_interior_iff (hwI s), hoff s hs]
    exact hlt

/-- **The cut.** The arc cuts off the part of the inside of the polygon outside the circle. -/
theorem exists_cut (hd : P.IsPolygonDisc f d) :
    ∃ s t : ℝ, s < t ∧ t < s + 2 * π ∧
      Jordan.IsArc (cutArc ι d) (circlePoint s) (circlePoint t) ∧
      cutArc ι d ⊆ ball 0 1 ∪ {circlePoint s, circlePoint t} ∧
      Jordan.IsJordanCurve (arc s t ∪ cutArc ι d) ∧
      d '' Jordan.inside (arc s t ∪ cutArc ι d) = interior (P.polygonSet f) ∩ ι '' outerOpen H ∧
      (∀ u ∈ Icc s t, d (circlePoint u) ∈ ι '' outerClosed H) ∧
      ∀ u ∈ Icc t (s + 2 * π), d (circlePoint u) ∉ ι '' outerOpen H := by
  obtain ⟨p, q, hp, hq, hL, hLU⟩ := h.exists_isArc_cutArc hd
  set L := cutArc ι d
  obtain ⟨a, -, rfl⟩ := exists_circlePoint_eq 0 hp
  obtain ⟨b, hb, rfl⟩ := exists_circlePoint_eq a hq
  have hab : a < b := lt_of_le_of_ne hb.1 fun he => hL.ne (by rw [he])
  obtain ⟨hun, hint⟩ := arc_union_inter hab hb.2
  have hins : Jordan.inside (sphere (0 : ℂ) 1) = ball 0 1 := Jordan.inside_sphere one_pos
  have hJ : Jordan.IsJordanCurve (sphere (0 : ℂ) 1) :=
    ⟨fun u => (u : ℂ), continuous_subtype_val, Subtype.val_injective, Subtype.range_coe⟩
  have hcut : Jordan.IsCut (sphere (0 : ℂ) 1) (arc a b) (arc b (a + 2 * π)) L (circlePoint a)
      (circlePoint b) := by
    refine ⟨hJ, isArc_arc hab hb.2, ?_, hun, hint, hL, hins.symm ▸ hLU⟩
    simpa only [circlePoint_add_two_pi] using
      (isArc_arc hb.2 (by linarith : a + 2 * π < b + 2 * π)).symm
  set U := ι '' outerOpen H
  set A := ι '' outerClosed H
  obtain ⟨hU, hA⟩ := h.outer_sets
  have hdc : ContinuousOn d (closedBall 0 1) := hd.continuousOn
  -- a point inside off the arc is outside the circle or beyond it
  have hside : ∀ z ∈ ball (0 : ℂ) 1, z ∉ L → d z ∈ U ∨ d z ∉ A := fun z hz hzL => by
    by_contra hc
    push Not at hc
    obtain ⟨x, hx, he⟩ := hc.2
    rcases outerClosed_cases H hx with hx' | ⟨w, hw, rfl⟩
    exacts [hc.1 ⟨x, hx', he⟩, hzL ⟨ball_subset_closedBall hz, w, hw, he⟩]
  have hmem : ∀ V : Set ℂ, V ⊆ ball (0 : ℂ) 1 → Disjoint V L → IsPreconnected V →
      d '' V ⊆ U ∨ d '' V ⊆ Aᶜ := fun V hV hVL hVc => by
    refine IsPreconnected.subset_or_subset hU hA.isClosed.isOpen_compl ?_ ?_
      (hVc.image d (hdc.mono (hV.trans ball_subset_closedBall)))
    · exact disjoint_left.2 fun y hy hy' => hy' (image_mono (outerOpen_subset H) hy)
    · rintro _ ⟨z, hz, rfl⟩
      exact (hside z (hV hz) fun hzL => disjoint_left.1 hVL hz hzL).imp id id
  set V₁ := Jordan.inside (arc a b ∪ L)
  set V₂ := Jordan.inside (arc b (a + 2 * π) ∪ L)
  have hVs : ball (0 : ℂ) 1 = V₁ ∪ V₂ ∪ (L \ {circlePoint a, circlePoint b}) :=
    hins ▸ hcut.inside_eq
  have hV₁ : V₁ ⊆ ball 0 1 := hins ▸ hcut.inside_left_subset
  have hV₂ : V₂ ⊆ ball 0 1 := hins ▸ hcut.inside_right_subset
  have hD : ∀ {J : Set ℂ}, Disjoint (Jordan.inside (J ∪ L)) L := fun {J} =>
    disjoint_left.2 fun z hz hzL => hz.1 (.inr hzL)
  have h₁ := hmem V₁ hV₁ hD hcut.isJordanCurve_left.isConnected_inside.isPreconnected
  have h₂ := hmem V₂ hV₂ hD hcut.isJordanCurve_right.isConnected_inside.isPreconnected
  -- both sides are reached near the middle of the arc
  obtain ⟨hh, hπ, -, -⟩ := chord_bounds (H := H) h.lt
  have hreach : ∀ r ∈ Ioo (1 / 2 : ℝ) 1, ∃ z ∈ ball (0 : ℂ) 1,
      d z = ι (H.endChart.symm (polar (chordMid H c) (r, 0))) := fun r hr => by
    have hn : ‖polar (chordMid H c) (r, 0)‖ = r := norm_polar (p := (r, 0)) (by linarith [hr.1])
    have hi := (h.mem_interior_iff (hn.symm ▸ hr)).2 (by
      rw [offset_polar (p := (r, 0)) (by linarith [hr.1]) ⟨by linarith [Real.pi_pos],
        Real.pi_pos.le⟩, abs_zero]
      exact hh)
    obtain ⟨z, hz, he⟩ := hd.image_closedBall.symm ▸ interior_subset hi
    exact ⟨z, mem_ball_of_mem_interior hd hz (he ▸ hi), he⟩
  have hnotin : ∀ z ∈ L, d z ∉ U ∧ d z ∈ A := by
    rintro z ⟨-, w, hw, he⟩
    refine ⟨he ▸ h.circle_notMem_outer hw, he ▸ mem_image_of_mem ι ?_⟩
    intro h'
    have := (symm_mem_ball_iff H (by rw [hw]; norm_num) (by norm_num)).1 h'
    rw [hw] at this
    exact lt_irrefl _ this
  have hnotU : ¬ (d '' V₁ ⊆ Aᶜ ∧ d '' V₂ ⊆ Aᶜ) := by
    rintro ⟨e₁, e₂⟩
    obtain ⟨z, hz, he⟩ := hreach (3 / 4) ⟨by norm_num, by norm_num⟩
    have hn : ‖polar (chordMid H c) (3 / 4, 0)‖ = 3 / 4 :=
      norm_polar (p := (3 / 4, 0)) (by norm_num)
    have hzU : d z ∈ U := he ▸ mem_image_of_mem ι (by
      rintro ⟨w, hw, he'⟩
      rw [mem_closedBall_zero_iff] at hw
      rw [← H.endChart.symm.injOn (mem_endChart_target H (hw.trans_lt (by norm_num)))
        (mem_endChart_target H (by rw [hn]; norm_num)) he'] at hn
      linarith)
    have hzA : d z ∈ A := image_mono (outerOpen_subset H) hzU
    rcases hVs ▸ hz with (hz' | hz') | hz'
    exacts [e₁ ⟨z, hz', rfl⟩ hzA, e₂ ⟨z, hz', rfl⟩ hzA, (hnotin z hz'.1).1 hzU]
  have hnotA : ¬ (d '' V₁ ⊆ U ∧ d '' V₂ ⊆ U) := by
    rintro ⟨e₁, e₂⟩
    obtain ⟨z, hz, he⟩ := hreach (9 / 16) ⟨by norm_num, by norm_num⟩
    have hn : ‖polar (chordMid H c) (9 / 16, 0)‖ = 9 / 16 :=
      norm_polar (p := (9 / 16, 0)) (by norm_num)
    have hzA : d z ∉ A := by
      rintro ⟨x, hx, hxe⟩
      rw [he] at hxe
      rw [ι.injOn (h.piece.mem_source x (outerClosed_notMem H hx))
        (h.piece.mem_source _ fun h' => by
        have := (symm_mem_ball_iff H (by rw [hn]; norm_num) (by norm_num)).1 h'
        rw [hn] at this
        norm_num at this) hxe] at hx
      exact hx ⟨_, mem_ball_zero_iff.2 (by rw [hn]; norm_num), rfl⟩
    rcases hVs ▸ hz with (hz' | hz') | hz'
    exacts [hzA (image_mono (outerOpen_subset H) (e₁ ⟨z, hz', rfl⟩)),
      hzA (image_mono (outerOpen_subset H) (e₂ ⟨z, hz', rfl⟩)), hzA (hnotin z hz'.1).2]
  -- name the half outside
  have main : ∀ s t, s < t → t < s + 2 * π →
      Jordan.IsCut (sphere (0 : ℂ) 1) (arc s t) (arc t (s + 2 * π)) L (circlePoint s)
        (circlePoint t) →
      d '' Jordan.inside (arc s t ∪ L) ⊆ U →
      d '' Jordan.inside (arc t (s + 2 * π) ∪ L) ⊆ Aᶜ →
      ∃ s t : ℝ, s < t ∧ t < s + 2 * π ∧
      Jordan.IsArc L (circlePoint s) (circlePoint t) ∧
      L ⊆ ball 0 1 ∪ {circlePoint s, circlePoint t} ∧
      Jordan.IsJordanCurve (arc s t ∪ L) ∧
      d '' Jordan.inside (arc s t ∪ L) = interior (P.polygonSet f) ∩ U ∧
      (∀ u ∈ Icc s t, d (circlePoint u) ∈ A) ∧
      ∀ u ∈ Icc t (s + 2 * π), d (circlePoint u) ∉ U := by
    intro s t hst hts hc e₁ e₂
    refine ⟨s, t, hst, hts, hc.arc, hins ▸ hc.subset, hc.isJordanCurve_left,
      Subset.antisymm ?_ ?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨hd.mem_interior (hins ▸ hc.inside_left_subset hz), e₁ ⟨z, hz, rfl⟩⟩
    · rintro y ⟨hyI, hyU⟩
      obtain ⟨z, hz, rfl⟩ := hd.image_closedBall.symm ▸ interior_subset hyI
      have hzb := mem_ball_of_mem_interior hd hz hyI
      rw [← hins, hc.inside_eq] at hzb
      rcases hzb with (hz' | hz') | hz'
      exacts [⟨z, hz', rfl⟩, absurd (image_mono (outerOpen_subset H) hyU) (e₂ ⟨z, hz', rfl⟩),
        absurd hyU (hnotin z hz'.1).1]
    · intro u hu
      refine hA.isClosed.closure_subset_iff.2 (e₁.trans (image_mono (outerOpen_subset H))) ?_
      have hcl : circlePoint u ∈ closure (Jordan.inside (arc s t ∪ L)) := by
        rw [hc.isJordanCurve_left.closure_inside]
        exact .inr (.inl ⟨u, hu, rfl⟩)
      exact ((hdc _ (mem_closedBall_zero_iff.2 (norm_circlePoint u).le)).mono
        ((hins ▸ hc.inside_left_subset).trans ball_subset_closedBall)).mem_closure_image hcl
    · intro u hu hyU
      have hcl : circlePoint u ∈ closure (Jordan.inside (arc t (s + 2 * π) ∪ L)) := by
        rw [hc.isJordanCurve_right.closure_inside]
        exact .inr (.inl ⟨u, hu, rfl⟩)
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1
        (((hdc _ (mem_closedBall_zero_iff.2 (norm_circlePoint u).le)).mono
          ((hins ▸ hc.inside_right_subset).trans ball_subset_closedBall)).mem_closure_image hcl)
        U hU hyU
      exact e₂ hy' (image_mono (outerOpen_subset H) hy)
  rcases h₁ with e₁ | e₁ <;> rcases h₂ with e₂ | e₂
  · exact absurd ⟨e₁, e₂⟩ hnotA
  · exact main a b hab hb.2 hcut e₁ e₂
  · refine main b (a + 2 * π) hb.2 (by linarith) ?_ e₂ ?_
    · have hc := hcut.symm
      have he : arc (a + 2 * π) (b + 2 * π) = arc a b := NICE.Corners.arc_add_two_pi a b
      simp only [he, circlePoint_add_two_pi]
      exact ⟨hc.isJordanCurve, hc.left.symm, hc.right.symm, hc.union_eq,
        by rw [hc.inter_eq]; exact pair_comm _ _, hc.arc.symm,
        hc.subset.trans (by rw [pair_comm])⟩
    · have he : arc (a + 2 * π) (b + 2 * π) = arc a b := NICE.Corners.arc_add_two_pi a b
      rw [he]
      exact e₁
  · exact absurd ⟨e₁, e₂⟩ hnotU

end ChordAt

end FloerTheory.BorderedPairing
