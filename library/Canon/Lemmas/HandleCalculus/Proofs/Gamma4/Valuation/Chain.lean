/-
Two cuts of one ball at different circles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.CutSides
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneDiscs

/-!
# The chain of two cuts

Two cuts of a ball at different circles have disjoint boxes, once these are thin, and each wall
lies on one side of the other cut. If the wall of `c'` is above `c` and that of `c` below `c'`,
then cutting the upper ball of `c` at `c'` and the lower ball of `c'` at `c` gives one and the
same middle ball.

## Main results

* `HandleCalculus.Gamma4.Cut.exists_disjoint_boxes`
* `HandleCalculus.Gamma4.Cut.exists_chain`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4.Cut

open Canon.Alexander (cylinder capAbove capBelow cutBox)

variable {A : Finset ℝ} {c c' : Cut} {B B₁ B₂ B₁' B₂' : Set (ℂ × ℝ)} {κ κ' : ℝ}
  {P Q P' Q' : Set (ℂ × ℝ)}

/-- The circle of a cut, as a set of the plane. -/
def circle (c : Cut) : Set ℂ :=
  c.chart '' sphere 0 1

/-- The boundary in the box of a cut at a point of its height is on the circle. -/
theorem mem_circle_of_mem_box (h : c.Sides B B₁ B₂ κ P Q) {x : ℂ}
    (hx : x ∈ c.chart '' closedBall 0 (1 + κ)) (hB : ((x, c.height) : ℂ × ℝ) ∈ frontier B) :
    x ∈ c.circle := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hb : ((c.chart y, c.height) : ℂ × ℝ) ∈ c.box κ :=
    ⟨(y, 0), ⟨hy, by norm_num⟩, by simp⟩
  obtain ⟨p, hp, e⟩ : ((c.chart y, c.height) : ℂ × ℝ) ∈ c.wall (Icc (-5) 5) :=
    h.frontier_inter_box ▸ ⟨hB, hb⟩
  simp only [map_apply, Prod.mk.injEq] at e
  exact ⟨p.1, mem_sphere_zero_iff_norm.2 hp.1, e.1⟩

/-- The circle of a cut is on the boundary. -/
theorem circle_subset_frontier (h : c.Sides B B₁ B₂ κ P Q) {x : ℂ} (hx : x ∈ c.circle) :
    ((x, c.height) : ℂ × ℝ) ∈ frontier B := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine (h.frontier_inter_box.symm.subset ⟨(y, 0), ⟨mem_sphere_zero_iff_norm.1 hy, by norm_num⟩,
    ?_⟩).1
  simp

/-- A circle of another cut at the same height which touches the circle of a cut lies in it. -/
theorem circle_subset_of_meet (h : c.Sides B B₁ B₂ κ P Q) (h' : c'.Sides B B₁' B₂' κ' P' Q')
    (heq : c'.height = c.height) (hmeet : (c'.circle ∩ c.circle).Nonempty) :
    c'.circle ⊆ c.circle := by
  have hopen : IsOpen (c.chart '' ball 0 (1 + κ)) :=
    c.chart.toHomeomorph.isOpenMap _ isOpen_ball
  have hcl : IsClosed c.circle := ((isCompact_sphere _ _).image c.chart.continuous).isClosed
  have hcon : IsPreconnected c'.circle :=
    ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one).image _
      c'.chart.continuous.continuousOn).isPreconnected
  intro x hx
  by_contra hxc
  obtain ⟨y, hy', hy⟩ := hmeet
  obtain ⟨z, hz', hz, hzc⟩ := hcon (c.chart '' ball 0 (1 + κ)) c.circleᶜ hopen hcl.isOpen_compl
    (fun w _ => (em (w ∈ c.circle)).imp (fun hw => by
      obtain ⟨v, hv, rfl⟩ := hw
      exact ⟨v, mem_ball_zero_iff.2 (by linarith [h.pos, mem_sphere_zero_iff_norm.1 hv]), rfl⟩) id)
    ⟨y, hy', by
      obtain ⟨v, hv, rfl⟩ := hy
      exact ⟨v, mem_ball_zero_iff.2 (by linarith [h.pos, mem_sphere_zero_iff_norm.1 hv]), rfl⟩⟩
    ⟨x, hx, hxc⟩
  exact hzc (mem_circle_of_mem_box h (image_mono ball_subset_closedBall hz)
    (heq ▸ circle_subset_frontier h' hz'))

/-- Discs of cuts at one height with different circles are disjoint. -/
theorem disjoint_discs (h : c.Sides B B₁ B₂ κ P Q) (h' : c'.Sides B B₁' B₂' κ' P' Q')
    (heq : c'.height = c.height) (hne : c'.circle ≠ c.circle) :
    Disjoint (c.chart '' closedBall 0 1) (c'.chart '' closedBall 0 1) := by
  have hd : Disjoint (c.chart '' sphere 0 1) (c'.chart '' sphere 0 1) := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    exact fun hmeet => hne (Subset.antisymm
      (circle_subset_of_meet h h' heq (inter_comm c.circle c'.circle ▸ hmeet))
      (circle_subset_of_meet h' h heq.symm hmeet))
  have key : ∀ {c c' : Cut} {B₁ B₂ B₁' B₂' : Set (ℂ × ℝ)} {κ κ' : ℝ} {P Q P' Q' : Set (ℂ × ℝ)},
      c.Sides B B₁ B₂ κ P Q → c'.Sides B B₁' B₂' κ' P' Q' → c'.height = c.height →
      ¬ c'.chart '' sphere 0 1 ⊆ c.chart '' ball 0 1 :=
    fun {c c' _ _ _ _ κ κ' _ _ _ _} h h' heq hsub => by
      obtain ⟨v, hv, e⟩ := hsub ⟨1, by simp, rfl⟩
      have hcirc : c'.chart 1 ∈ c'.circle := ⟨1, by simp, rfl⟩
      have := mem_circle_of_mem_box h
        ⟨v, mem_closedBall_zero_iff.2 (by linarith [h.pos, mem_ball_zero_iff.1 hv]), e⟩
        (heq ▸ circle_subset_frontier h' hcirc)
      obtain ⟨w, hw, ew⟩ := this
      rw [c.chart.injective (ew.trans e.symm)] at hw
      linarith [mem_ball_zero_iff.1 hv, mem_sphere_zero_iff_norm.1 hw]
  exact Canon.Alexander.disjoint_closedDisc hd (key h h' heq) (key h' h heq.symm)

/-- **Thin boxes of different cuts are disjoint.** -/
theorem exists_disjoint_boxes (hc : c.IsAt A) (hc' : c'.IsAt A) (h : c.Sides B B₁ B₂ κ P Q)
    (h' : c'.Sides B B₁' B₂' κ' P' Q') (hne : c'.height = c.height → c'.circle ≠ c.circle) :
    ∃ ε, 0 < ε ∧ ε ≤ κ ∧ ε ≤ κ' ∧ Disjoint (c.box ε) (c'.box ε) := by
  by_cases heq : c'.height = c.height
  · have hd := disjoint_discs h h' heq (hne heq)
    set f : ℂ → ℂ := fun y => c'.chart.symm (c.chart y)
    -- the disc of `c` stays off a thickened disc of `c'`
    have hK : IsCompact (f '' closedBall 0 1) :=
      (isCompact_closedBall _ _).image (c'.chart.symm.continuous.comp c.chart.continuous)
    have hK1 : ∀ w ∈ f '' closedBall 0 1, 1 < ‖w‖ := by
      rintro _ ⟨y, hy, rfl⟩
      by_contra hle
      exact disjoint_left.1 hd ⟨y, hy, rfl⟩ ⟨f y, mem_closedBall_zero_iff.2 (not_lt.1 hle),
        c'.chart.apply_symm_apply _⟩
    obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn ⟨_, 0, by simp, rfl⟩ continuous_norm.continuousOn
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ y : ℂ, ‖y‖ ≤ 1 + δ → (1 + ‖w‖) / 2 < ‖f y‖ := by
      have hU : IsOpen {y : ℂ | (1 + ‖w‖) / 2 < ‖f y‖} := isOpen_lt continuous_const
        ((c'.chart.symm.continuous.comp c.chart.continuous).norm)
      obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hU
        fun y hy => show (1 + ‖w‖) / 2 < ‖f y‖ by
          have h1 : ‖w‖ ≤ ‖f y‖ := hmin (mem_image_of_mem f hy)
          linarith [hK1 w hw]
      refine ⟨δ, hδ, fun y hy => hsub ?_⟩
      rw [cthickening_closedBall hδ.le zero_le_one, mem_closedBall_zero_iff]
      linarith
    refine ⟨min (min κ κ') (min δ ((‖w‖ - 1) / 2)), lt_min (lt_min h.pos h'.pos)
      (lt_min hδ (by linarith [hK1 w hw])), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), disjoint_left.2 ?_⟩
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    simp only [map_apply, Prod.mk.injEq] at e
    have hq1 : f p.1 = q.1 := by
      show c'.chart.symm (c.chart p.1) = q.1
      rw [← e.1, c'.chart.symm_apply_apply]
    have h1 := hδ' p.1 ((mem_closedBall_zero_iff.1 hp.1).trans (by
      linarith [(min_le_right (min κ κ') (min δ ((‖w‖ - 1) / 2))).trans (min_le_left _ _)]))
    rw [hq1] at h1
    linarith [mem_closedBall_zero_iff.1 hq.1,
      (min_le_right (min κ κ') (min δ ((‖w‖ - 1) / 2))).trans (min_le_right _ _)]
  · refine ⟨min κ κ', lt_min h.pos h'.pos, min_le_left _ _, min_le_right _ _,
      disjoint_left.2 ?_⟩
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    simp only [map_apply, Prod.mk.injEq] at e
    have e2 : c'.height - c.height = c.scale * p.2 - c'.scale * q.2 := by linarith [e.2]
    have h1 : |c.scale * p.2| ≤ 5 * |c.scale| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 hp.2) (abs_nonneg _)
    have h2 : |c'.scale * q.2| ≤ 5 * |c'.scale| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 hq.2) (abs_nonneg _)
    have h3 := hc.2 _ hc'.1 heq
    have h4 := hc'.2 _ hc.1 (Ne.symm heq)
    rw [abs_sub_comm, e2] at h4
    rw [e2] at h3
    linarith [abs_sub (c.scale * p.2) (c'.scale * q.2)]

/-- The wall of the other cut is on one side. -/
theorem Sides.wall_subset_side (h : c.Sides B B₁ B₂ κ P Q) (h' : c'.Sides B B₁' B₂' κ' P' Q')
    (hd : Disjoint (c.box κ) (c'.box κ')) :
    c'.wall (Icc (-5) 5) ⊆ P ∨ c'.wall (Icc (-5) 5) ⊆ Q := by
  have hsub : c'.wall (Icc (-5) 5) ⊆ P ∪ Q := fun p hp => by
    obtain ⟨hpB, hpb⟩ := h'.frontier_inter_box.symm.subset hp
    rcases (h.frontier_eq ▸ hpB : p ∈ P ∪ c.wall (Icc (-2) 2) ∪ Q) with (h1 | h1) | h1
    · exact Or.inl h1
    · exact absurd hpb (disjoint_left.1 hd (wall_subset_box h.pos.le
        (Icc_subset_Icc (by norm_num) (by norm_num)) h1))
    · exact Or.inr h1
  have hpre : IsPreconnected (c'.wall (Icc (-5) 5)) :=
    ((isConnected_cylinder (convex_Icc _ _) (nonempty_Icc.2 (by norm_num))).image _
      c'.map.continuous.continuousOn).isPreconnected
  exact subset_or_subset_of_isClosed hpre h.isCompact_upper.isClosed h.isCompact_lower.isClosed
    h.disjoint hsub

/-- The side of the other cut beyond its wall lies on the side of that wall. -/
theorem Sides.upper_subset (h : c.Sides B B₁ B₂ κ P Q) (h' : c'.Sides B B₁' B₂' κ' P' Q')
    (hP : c'.wall (Icc (-5) 5) ⊆ P) (hQ' : c.wall (Icc (-5) 5) ⊆ Q') : P' ⊆ P := by
  have hsub : P' ⊆ P ∪ Q := fun p hp => by
    have hpB : p ∈ frontier B := h'.frontier_eq.symm.subset (Or.inl (Or.inl hp))
    rcases h.frontier_eq.subset hpB with (h1 | h1) | h1
    · exact Or.inl h1
    · exact absurd (hQ' (wall_mono (Icc_subset_Icc (by norm_num) (by norm_num)) h1))
        (disjoint_left.1 h'.disjoint hp)
    · exact Or.inr h1
  intro p hp
  refine (hsub hp).resolve_right fun hq => ?_
  have hrP' : c'.map (1, 2) ∈ c'.wall (Icc 2 5) := ⟨(1, 2), ⟨by simp, by norm_num⟩, rfl⟩
  obtain ⟨q, -, hqP, hqQ⟩ := isPreconnected_closed_iff.1 h'.isPreconnected_upper P Q
    h.isCompact_upper.isClosed h.isCompact_lower.isClosed hsub
    ⟨_, (h'.upper_inter_box.symm.subset hrP').1,
      hP (wall_mono (Icc_subset_Icc (by norm_num) le_rfl) hrP')⟩ ⟨p, hp, hq⟩
  exact disjoint_left.1 h.disjoint hqP hqQ

/-- Cutting the upper ball at the other cut gives the boundary of the middle. -/
theorem Sides.exists_middle (h : c.Sides B B₁ B₂ κ P Q) (h' : c'.Sides B B₁' B₂' κ' P' Q')
    (hd : Disjoint (c.box κ) (c'.box κ')) (hP : c'.wall (Icc (-5) 5) ⊆ P)
    (hQ' : c.wall (Icc (-5) 5) ⊆ Q') :
    ∃ M, c'.Divides B₂ M B₂' ∧
      frontier M = P ∩ Q' ∪ c.map '' capBelow 2 ∪ c'.map '' capAbove (-2) := by
  have hPP : P' ⊆ P := h.upper_subset h' hP hQ'
  set R : Set (ℂ × ℝ) := P ∩ Q' ∪ c.map '' capBelow 2
  have hRc : IsCompact R := (h.isCompact_upper.inter_right h'.isCompact_lower.isClosed).union
    ((Canon.Alexander.Slicing.isCompact_capBelow 2).image c.map.continuous)
  have hcapd : ∀ p ∈ c.map '' capBelow 2, p ∉ c'.box κ' := fun p hp =>
    disjoint_left.1 hd (capBelow_subset_box h.pos.le hp)
  have hmid : c'.wall (Icc (-2) 2) ⊆ P :=
    (wall_mono (Icc_subset_Icc (by norm_num) (by norm_num))).trans hP
  have hfr : frontier B₂ = P' ∪ c'.wall (Icc (-2) 2) ∪ R := by
    rw [h.frontier_eq₂]
    refine Subset.antisymm (fun p hp => ?_) (union_subset (union_subset
      (fun p hp => Or.inl (hPP hp)) fun p hp => Or.inl (hmid hp)) ?_)
    · rcases hp with hp | hp
      · rcases h'.frontier_eq.subset (h.frontier_eq.symm.subset (Or.inl (Or.inl hp))) with
          (h1 | h1) | h1
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inl ⟨hp, h1⟩)
      · exact Or.inr (Or.inr hp)
    · exact union_subset (fun p hp => Or.inl hp.1) fun p hp => Or.inr hp
  have hRb : R ∩ c'.box κ' = c'.wall (Icc (-5) (-2)) := by
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro p ⟨hp | hp, hb⟩
      · exact h'.lower_inter_box ▸ ⟨hp.2, hb⟩
      · exact absurd hb (hcapd p hp)
    · obtain ⟨h1, h2⟩ := h'.lower_inter_box.symm.subset hp
      exact ⟨Or.inl ⟨hP (wall_mono (Icc_subset_Icc le_rfl (by norm_num)) hp), h1⟩, h2⟩
  have hdisj : Disjoint P' R := disjoint_left.2 fun p hp hr => hr.elim
    (fun hr => disjoint_left.1 h'.disjoint hp hr.2) fun hr => by
      obtain ⟨q, hq, rfl⟩ := hr
      rcases le_or_gt q.2 5 with h5 | h5
      · have hb := capBelow_subset_box (c := c) h.pos.le ⟨q, hq, rfl⟩
        have hw : c.map q ∈ c.wall (Icc (-5) 5) := h.frontier_inter_box ▸
          ⟨h'.frontier_eq.symm.subset (Or.inl (Or.inl hp)), hb⟩
        exact disjoint_left.1 h'.disjoint hp (hQ' hw)
      · linarith [(Canon.Alexander.mem_capBelow_bounds hq).1.2]
  have hbox : c'.map ⁻¹' frontier B₂ ∩ cutBox κ' = cylinder (Icc (-5) 5) := by
    have hinj : Injective ⇑c'.map := c'.map.injective
    have e : frontier B₂ ∩ c'.box κ' = c'.wall (Icc (-5) 5) := by
      rw [hfr, union_inter_distrib_right, union_inter_distrib_right, h'.upper_inter_box, hRb,
        inter_eq_left.2 (wall_subset_box h'.pos.le (Icc_subset_Icc (by norm_num) (by norm_num)))]
      refine Subset.antisymm (union_subset (union_subset ?_ ?_) ?_) ?_
      · exact wall_mono (Icc_subset_Icc (by norm_num) le_rfl)
      · exact wall_mono (Icc_subset_Icc (by norm_num) (by norm_num))
      · exact wall_mono (Icc_subset_Icc le_rfl (by norm_num))
      · rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩
        rcases le_total q.2 (-2) with h3 | h3
        · exact Or.inr ⟨q, ⟨h1, h2.1, h3⟩, rfl⟩
        rcases le_total q.2 2 with h4 | h4
        · exact Or.inl (Or.inr ⟨q, ⟨h1, h3, h4⟩, rfl⟩)
        · exact Or.inl (Or.inl ⟨q, ⟨h1, h4, h2.2⟩, rfl⟩)
    have e' := congrArg (c'.map ⁻¹' ·) e
    simpa only [preimage_inter, box, wall, hinj.preimage_image] using e'
  obtain ⟨M, C, hMC⟩ := exists_divides h.isBall₂ h'.pos hbox
  obtain ⟨κ'', P'', Q'', h''⟩ := hMC.exists_sides
  have hboxm : ∀ {p}, p ∈ c'.wall (Icc (-2) 2) → p ∈ c'.box κ'' := fun hp =>
    wall_subset_box h''.pos.le (Icc_subset_Icc (by norm_num) (by norm_num)) hp
  have hboxm' : ∀ {p}, p ∈ c'.wall (Icc (-2) 2) → p ∈ c'.box κ' := fun hp =>
    wall_subset_box h'.pos.le (Icc_subset_Icc (by norm_num) (by norm_num)) hp
  have hsub : P'' ∪ Q'' ⊆ P' ∪ R := fun p hp => by
    rcases hfr.subset (h''.frontier_eq.symm.subset (hp.elim (fun h => Or.inl (Or.inl h)) Or.inr))
      with (h1 | h1) | h1
    · exact Or.inl h1
    · rcases hp with hp | hp
      · exact Or.inl (h'.upper_inter_box.symm.subset
          (h''.upper_inter_box ▸ ⟨hp, hboxm h1⟩)).1
      · exact Or.inr (hRb.symm.subset (h''.lower_inter_box ▸ ⟨hp, hboxm h1⟩)).1
    · exact Or.inr h1
  have hsplit : ∀ K : Set (ℂ × ℝ), IsPreconnected K → K ⊆ P' ∪ R → K ⊆ P' ∨ K ⊆ R :=
    fun K hK => subset_or_subset_of_isClosed hK h'.isCompact_upper.isClosed hRc.isClosed hdisj
  have htop : c'.map (1, 2) ∈ c'.wall (Icc 2 5) := ⟨(1, 2), ⟨by simp, by norm_num⟩, rfl⟩
  have hbot : c'.map (1, -2) ∈ c'.wall (Icc (-5) (-2)) := ⟨(1, -2), ⟨by simp, by norm_num⟩, rfl⟩
  have hP'' : P'' ⊆ P' :=
    (hsplit P'' h''.isPreconnected_upper (subset_union_left.trans hsub)).resolve_right fun hr =>
      disjoint_left.1 hdisj (h'.upper_inter_box.symm.subset htop).1
        (hr (h''.upper_inter_box.symm.subset htop).1)
  have hQ'' : Q'' ⊆ R :=
    (hsplit Q'' h''.isPreconnected_lower (subset_union_right.trans hsub)).resolve_left fun hr =>
      disjoint_left.1 hdisj (hr (h''.lower_inter_box.symm.subset hbot).1)
        (hRb.symm.subset hbot).1
  have hPeq : P' = P'' := by
    refine Subset.antisymm (fun p hp => ?_) hP''
    rcases h''.frontier_eq.subset (hfr.symm.subset (Or.inl (Or.inl hp))) with (h1 | h1) | h1
    · exact h1
    · exact (h''.upper_inter_box.symm.subset (h'.upper_inter_box ▸ ⟨hp, hboxm' h1⟩)).1
    · exact absurd (hQ'' h1) (disjoint_left.1 hdisj hp)
  have hQeq : R = Q'' := by
    refine Subset.antisymm (fun p hp => ?_) hQ''
    rcases h''.frontier_eq.subset (hfr.symm.subset (Or.inr hp)) with (h1 | h1) | h1
    · exact absurd hp (disjoint_left.1 hdisj (hP'' h1))
    · exact (h''.lower_inter_box.symm.subset (hRb ▸ ⟨hp, hboxm' h1⟩)).1
    · exact h1
  have hC : C = B₂' := h''.isBall₂.eq_of_frontier_eq h'.isBall₂
    (by rw [h''.frontier_eq₂, h'.frontier_eq₂, hPeq])
  exact ⟨M, hC ▸ hMC, by rw [h''.frontier_eq₁, ← hQeq]⟩

/-- **The chain of two cuts.** -/
theorem exists_chain (h : c.Sides B B₁ B₂ κ P Q) (h' : c'.Sides B B₁' B₂' κ' P' Q')
    (hd : Disjoint (c.box κ) (c'.box κ')) (hP : c'.wall (Icc (-5) 5) ⊆ P)
    (hQ' : c.wall (Icc (-5) 5) ⊆ Q') :
    ∃ M, c'.Divides B₂ M B₂' ∧ c.Divides B₁' B₁ M := by
  obtain ⟨M, hM, hfr⟩ := h.exists_middle h' hd hP hQ'
  have hneg : Neg.neg ⁻¹' Icc (-5 : ℝ) 5 = Icc (-5) 5 := by
    ext z; simp [and_comm, neg_le]
  obtain ⟨M', hM', hfr'⟩ := h'.flip.exists_middle h.flip
    (by rw [box_flip, box_flip]; exact hd.symm) (by rwa [wall_flip, hneg]) (by rwa [wall_flip,
        hneg])
  have hMM : M' = M := hM'.2.1.eq_of_frontier_eq hM.2.1 (by
    rw [hfr, hfr', capBelow_flip, capAbove_flip, inter_comm P Q', union_right_comm])
  refine ⟨M, hM, ?_⟩
  rw [hMM] at hM'
  obtain ⟨κ'', P'', Q'', h''⟩ := hM'.exists_sides
  have h3 := h''.flip
  have hflip : ∀ p, c.flip.flip.map p = c.map p := fun p => by
    rw [map_flip, map_flip, flipPoint_flipPoint]
  have e : ⇑c.flip.flip.map = ⇑c.map := funext hflip
  have h4 := h3.divides
  unfold Divides at h4 ⊢
  rwa [e] at h4

end HandleCalculus.Gamma4.Cut

end
