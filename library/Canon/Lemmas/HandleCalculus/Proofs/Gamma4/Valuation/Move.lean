/-
Cuts carried along by diffeomorphisms of space.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.CutSides

/-!
# Moving cuts

A diffeomorphism which near the core of a box is the change from one cut to another carries the
sides of the one to those of the other, and glued markings to glued markings. The sides of a
straight ball are straight in a width which depends only on that of the ball and on the cut.

## Main definitions and results

* `HandleCalculus.Gamma4.Cut.core`
* `HandleCalculus.Gamma4.Cut.Sides.map`, `HandleCalculus.Gamma4.IsGlue.map`
* `HandleCalculus.Gamma4.Cut.Sides.straight_width`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder capAbove capBelow cutBox)

namespace Cut

/-- The middle of the box, which holds the caps and the neck. -/
def core (κ : ℝ) : Set (ℂ × ℝ) := closedBall (0 : ℂ) (1 + κ) ×ˢ Icc (-4) 4

/-- The flip keeps the core. -/
theorem flipPoint_mem_core {κ : ℝ} {p : ℂ × ℝ} (hp : p ∈ core κ) : flipPoint p ∈ core κ := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨?_, show -4 ≤ -p.2 by linarith, show -p.2 ≤ 4 by linarith⟩
  rw [mem_closedBall_zero_iff] at h1 ⊢
  exact (Complex.norm_conj p.1).trans_le h1

/-- Images of balls are balls. -/
theorem isBall_image_of_isBall {B : Set (ℂ × ℝ)} (hB : IsBall B)
    (K : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : IsBall (K '' B) := by
  obtain ⟨φ, -, rfl⟩ := hB
  rw [← image_trans]
  exact isBall_image _

variable {A : Finset ℝ} {c c' : Cut} {B B₁ B₂ : Set (ℂ × ℝ)} {κ κ' : ℝ} {P Q : Set (ℂ × ℝ)}

/-- **Sides carried along.** -/
theorem Sides.map (h : c.Sides B B₁ B₂ κ P Q) (K : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (hκ' : 0 < κ')
    (hK : ∀ p ∈ core κ', K (c.map p) = c'.map p)
    (hbox : frontier (K '' B) ∩ c'.box κ' = c'.wall (Icc (-5) 5)) :
    c'.Sides (K '' B) (K '' B₁) (K '' B₂) κ' (K '' P) (K '' Q) := by
  have hfi : ∀ S : Set (ℂ × ℝ), K '' frontier S = frontier (K '' S) := fun S =>
    K.toHomeomorph.image_frontier S
  have himg : ∀ S ⊆ core κ', K '' (c.map '' S) = c'.map '' S := fun S hS => by
    rw [image_image]
    exact image_congr fun p hp => hK p (hS hp)
  have hcyl : ∀ I ⊆ Icc (-4 : ℝ) 4, cylinder I ⊆ core κ' := fun I hI p hp =>
    ⟨mem_closedBall_zero_iff.2 (by linarith [hp.1]), hI hp.2⟩
  have hmid : K '' c.wall (Icc (-2) 2) = c'.wall (Icc (-2) 2) :=
    himg _ (hcyl _ (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hfr : frontier (K '' B) = K '' P ∪ c'.wall (Icc (-2) 2) ∪ K '' Q := by
    rw [← hfi, h.frontier_eq, image_union, image_union, hmid]
  have hd : Disjoint (K '' P) (K '' Q) := (disjoint_image_iff K.injective).2 h.disjoint
  -- a point of the moved wall lies on one of the moved parts only
  have hwallPQ : ∀ I ⊆ Icc (-5 : ℝ) 5, Disjoint I (Icc (-2) 2) →
      c'.wall I ⊆ K '' P ∪ K '' Q := fun I hI hI2 p hp => by
    rcases hfr.subset ((hbox.symm.subset (wall_mono hI hp)).1) with (h1 | h1) | h1
    · exact Or.inl h1
    · obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨q', hq', e⟩ := h1
      exact absurd (c'.map.injective e ▸ hq'.2) (disjoint_left.1 hI2 hq.2)
    · exact Or.inr h1
  have htop : c'.map ((1 : ℂ), 2) ∈ K '' P := by
    rw [← hK ((1 : ℂ), 2) (hcyl {2} (by norm_num) ⟨by simp, by simp⟩)]
    exact mem_image_of_mem _ (h.upper_inter_box.symm.subset ⟨_, ⟨by simp, by norm_num⟩, rfl⟩).1
  have hbot : c'.map ((1 : ℂ), -2) ∈ K '' Q := by
    rw [← hK ((1 : ℂ), -2) (hcyl {-2} (by norm_num) ⟨by simp, by simp⟩)]
    exact mem_image_of_mem _ (h.lower_inter_box.symm.subset ⟨_, ⟨by simp, by norm_num⟩, rfl⟩).1
  have hrimP : ∀ q : ℂ × ℝ, ‖q.1‖ = 1 → q.2 = 2 → c'.map q ∈ K '' P := fun q h1 h2 => by
    rw [← hK q (hcyl {2} (by norm_num) ⟨h1, h2⟩)]
    exact mem_image_of_mem _ (h.upper_inter_box.symm.subset ⟨q, ⟨h1, by norm_num [h2]⟩, rfl⟩).1
  have hrimQ : ∀ q : ℂ × ℝ, ‖q.1‖ = 1 → q.2 = -2 → c'.map q ∈ K '' Q := fun q h1 h2 => by
    rw [← hK q (hcyl {-2} (by norm_num) ⟨h1, h2⟩)]
    exact mem_image_of_mem _ (h.lower_inter_box.symm.subset ⟨q, ⟨h1, by norm_num [h2]⟩, rfl⟩).1
  have hcc := h.isCompact_upper.image K.continuous
  have hcc' := h.isCompact_lower.image K.continuous
  have hopen : ∀ I : Set ℝ, Convex ℝ I → I.Nonempty → IsPreconnected (c'.wall I) := fun I hI hne =>
    ((isConnected_cylinder hI hne).image _ c'.map.continuous.continuousOn).isPreconnected
  have hsub2 : c'.wall (Icc 2 5) ⊆ K '' P ∪ K '' Q := by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    rcases hq2.1.eq_or_lt with h2 | h2
    · exact Or.inl (hrimP q hq1 h2.symm)
    · exact hwallPQ (Ioc 2 5) (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl))
        (disjoint_left.2 fun z hz hz' => by linarith [hz.1, hz'.2]) ⟨q, ⟨hq1, h2, hq2.2⟩, rfl⟩
  have hsub5 : c'.wall (Icc (-5) (-2)) ⊆ K '' P ∪ K '' Q := by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    rcases hq2.2.eq_or_lt with h2 | h2
    · exact Or.inr (hrimQ q hq1 h2)
    · exact hwallPQ (Ico (-5) (-2))
        (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num)))
        (disjoint_left.2 fun z hz hz' => by linarith [hz.2, hz'.1]) ⟨q, ⟨hq1, hq2.1, h2⟩, rfl⟩
  have hup : c'.wall (Icc 2 5) ⊆ K '' P :=
    (subset_or_subset_of_isClosed (hopen _ (convex_Icc _ _) (nonempty_Icc.2 (by norm_num)))
      hcc.isClosed hcc'.isClosed hd hsub2).resolve_right fun h1 =>
        disjoint_left.1 hd htop (h1 ⟨((1 : ℂ), 2), ⟨by simp, by norm_num⟩, rfl⟩)
  have hlo : c'.wall (Icc (-5) (-2)) ⊆ K '' Q :=
    (subset_or_subset_of_isClosed (hopen _ (convex_Icc _ _) (nonempty_Icc.2 (by norm_num)))
      hcc.isClosed hcc'.isClosed hd hsub5).resolve_left fun h1 =>
        disjoint_left.1 hd (h1 ⟨((1 : ℂ), -2), ⟨by simp, by norm_num⟩, rfl⟩) hbot
  have hsplit : ∀ p ∈ c'.box κ', p ∈ frontier (K '' B) →
      p ∈ c'.wall (Icc (-5) (-2)) ∨ p ∈ c'.wall (Ioo (-2) 2) ∨ p ∈ c'.wall (Icc 2 5) := by
    intro p hp hpB
    obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hbox.subset ⟨hpB, hp⟩
    rcases le_or_gt q.2 (-2) with h2 | h2
    · exact Or.inl ⟨q, ⟨hq1, hq2.1, h2⟩, rfl⟩
    rcases lt_or_ge q.2 2 with h3 | h3
    · exact Or.inr (Or.inl ⟨q, ⟨hq1, h2, h3⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨q, ⟨hq1, h3, hq2.2⟩, rfl⟩)
  -- the open middle meets neither part
  have hmidd : ∀ {S : Set (ℂ × ℝ)} {I : Set ℝ}, S ∩ c.box κ = c.wall I → Disjoint I (Ioo (-2) 2) →
      Disjoint (K '' S) (c'.wall (Ioo (-2) 2)) := fun {S I} hS hI => disjoint_left.2 fun p hp hw =>
    by
    obtain ⟨s, hs, rfl⟩ := hp
    obtain ⟨q, hq, e⟩ := hw
    rw [← hK q (hcyl (Ioo (-2) 2) (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩) hq)] at e
    rw [← K.injective e] at hs
    obtain ⟨q', hq', e'⟩ := hS.subset ⟨hs, wall_subset_box h.pos.le
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))) ⟨q, hq, rfl⟩⟩
    exact disjoint_left.1 hI (c.map.injective e' ▸ hq'.2) hq.2
  refine ⟨isBall_image_of_isBall h.isBall K, isBall_image_of_isBall h.isBall₁ K,
    isBall_image_of_isBall h.isBall₂ K, hκ', hcc, hcc', hd,
    h.isPreconnected_upper.image _ K.continuous.continuousOn,
    h.isPreconnected_lower.image _ K.continuous.continuousOn, ?_, ?_, hfr, ?_, ?_⟩
  · refine Subset.antisymm (fun p hp => ?_) fun p hp =>
      ⟨hup hp, wall_subset_box hκ'.le (Icc_subset_Icc (by norm_num) le_rfl) hp⟩
    rcases hsplit p hp.2 (hfr.symm.subset (Or.inl (Or.inl hp.1))) with h1 | h1 | h1
    · exact absurd (hlo h1) (disjoint_left.1 hd hp.1)
    · exact absurd h1 (disjoint_left.1 (hmidd h.upper_inter_box
        (disjoint_left.2 fun z hz hz' => by linarith [hz.1, hz'.2])) hp.1)
    · exact h1
  · refine Subset.antisymm (fun p hp => ?_) fun p hp =>
      ⟨hlo hp, wall_subset_box hκ'.le (Icc_subset_Icc le_rfl (by norm_num)) hp⟩
    rcases hsplit p hp.2 (hfr.symm.subset (Or.inr hp.1)) with h1 | h1 | h1
    · exact h1
    · exact absurd h1 (disjoint_left.1 (hmidd h.lower_inter_box
        (disjoint_left.2 fun z hz hz' => by linarith [hz.2, hz'.1])) hp.1)
    · exact absurd hp.1 (disjoint_left.1 hd (hup h1))
  · rw [← hfi, h.frontier_eq₁, image_union, himg]
    intro p hp
    obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capAbove_bounds hp
    exact ⟨mem_closedBall_zero_iff.2 (by linarith), by linarith [h1.1], by linarith [h1.2]⟩
  · rw [← hfi, h.frontier_eq₂, image_union, himg]
    intro p hp
    obtain ⟨h1, h2⟩ := Canon.Alexander.mem_capBelow_bounds hp
    exact ⟨mem_closedBall_zero_iff.2 (by linarith), by linarith [h1.1], by linarith [h1.2]⟩

/-- **A width for the sides.** Near the levels a side of a straight ball is vertical in a width
which depends only on the width of the ball and the unit of the cut. -/
theorem Sides.straight_width (hc : c.IsAt A) (h : c.Sides B B₁ B₂ κ P Q) {w : ℝ}
    (hB : ∀ a ∈ A, ∀ (x : ℂ) (z : ℝ), |z - a| ≤ w → ((x, z) ∈ frontier B ↔ (x, a) ∈ frontier B))
    {a : ℝ} (ha : a ∈ A) {x : ℂ} {z : ℝ} (hz : |z - a| ≤ min w (|c.scale| / 2)) :
    (x, z) ∈ frontier B₂ ↔ (x, a) ∈ frontier B₂ := by
  have hs : 0 < |c.scale| := abs_pos.2 c.scale_ne_zero
  set d := min w (|c.scale| / 2)
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hz
  set S : Set (ℂ × ℝ) := {x} ×ˢ Icc (a - d) (a + d)
  have hmemS : ∀ z, |z - a| ≤ d → ((x, z) : ℂ × ℝ) ∈ S := fun z hz =>
    ⟨rfl, by linarith [(abs_le.1 hz).1], by linarith [(abs_le.1 hz).2]⟩
  -- within the band the height seen in the cut is small or large
  have hoff : ∀ q : ℂ × ℝ, |(c.map q).2 - a| ≤ d → q.2 ∈ Icc (-5 : ℝ) 5 →
      |q.2| ≤ 1 / 2 ∧ c.height = a := fun q hq hq5 => by
    simp only [map_apply] at hq
    have h5 : |c.scale * q.2| ≤ 5 * |c.scale| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 hq5) (abs_nonneg _)
    have e : c.height = a := by
      by_contra hne
      have h10 := hc.2 a ha (Ne.symm hne)
      have : |a - c.height| ≤ |c.scale * q.2| + |c.height + c.scale * q.2 - a| := by
        rw [show a - c.height = c.scale * q.2 - (c.height + c.scale * q.2 - a) by ring]
        exact abs_sub _ _
      linarith [hq.trans (min_le_right _ _)]
    refine ⟨?_, e⟩
    rw [e, add_sub_cancel_left, abs_mul] at hq
    have := hq.trans (min_le_right _ _)
    nlinarith
  have hcap : ∀ y ∈ S, y ∉ c.map '' capBelow 2 := by
    rintro ⟨x', z'⟩ ⟨-, hz'⟩ ⟨q, hq, e⟩
    obtain ⟨h1, -⟩ := Canon.Alexander.mem_capBelow_bounds hq
    obtain ⟨h2, -⟩ := hoff q (by rw [e]; exact abs_le.2 ⟨by linarith [hz'.1], by linarith [hz'.2]⟩)
      ⟨by linarith [h1.1], by linarith [h1.2]⟩
    linarith [(abs_le.1 h2).2, h1.1]
  have hiff : ∀ {z}, |z - a| ≤ d → ((x, z) ∈ frontier B₂ ↔ (x, z) ∈ P) := fun {z} hz => by
    rw [h.frontier_eq₂]
    exact or_iff_left (hcap _ (hmemS z hz))
  have key : ∀ {z z'}, |z - a| ≤ d → |z' - a| ≤ d → (x, z) ∈ P → (x, z') ∈ P := by
    intro z z' hz hz' hP
    have hSB : S ⊆ frontier B := by
      rintro ⟨x', u⟩ ⟨hx', hu⟩
      obtain rfl : x' = x := hx'
      have hu' : |u - a| ≤ w :=
        (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩ : |u - a| ≤ d).trans (min_le_left _ _)
      refine (hB a ha x' u hu').2 ((hB a ha x' z (hz.trans (min_le_left _ _))).1 ?_)
      exact h.frontier_eq.symm.subset (Or.inl (Or.inl hP))
    by_cases hw : ∃ y ∈ S, y ∈ c.wall (Icc (-2) 2)
    · exfalso
      obtain ⟨⟨x', u⟩, ⟨hx', hu⟩, q, hq, e⟩ := hw
      obtain ⟨-, hh⟩ := hoff q
        (by rw [e]; exact abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      simp only [map_apply, Prod.mk.injEq] at e
      obtain rfl : x' = x := hx'
      have hq' : (x', z) = c.map (q.1, (z - c.height) / c.scale) := by
        simp [e.1, mul_div_cancel₀ _ c.scale_ne_zero]
      have hsmall : |(z - c.height) / c.scale| ≤ 1 / 2 := by
        rw [abs_div, div_le_iff₀ hs, hh]
        linarith [hz.trans (min_le_right _ _)]
      obtain ⟨q', hq'2, e'⟩ : (x', z) ∈ c.wall (Icc 2 5) := h.upper_inter_box.subset ⟨hP,
        wall_subset_box h.pos.le Subset.rfl ⟨(q.1, (z - c.height) / c.scale),
          ⟨hq.1, by linarith [(abs_le.1 hsmall).1], by linarith [(abs_le.1 hsmall).2]⟩, hq'.symm⟩⟩
      rw [hq'] at e'
      have := c.map.injective e'
      rw [this] at hq'2
      linarith [hq'2.2.1, (abs_le.1 hsmall).2]
    · push Not at hw
      have hsub : S ⊆ P ∪ Q := fun y hy => by
        rcases h.frontier_eq.subset (hSB hy) with (h1 | h1) | h1
        · exact Or.inl h1
        · exact absurd h1 (hw y hy)
        · exact Or.inr h1
      have hpre : IsPreconnected S := isPreconnected_singleton.prod isPreconnected_Icc
      rcases subset_or_subset_of_isClosed hpre h.isCompact_upper.isClosed h.isCompact_lower.isClosed
        h.disjoint hsub with h1 | h1
      · exact h1 (hmemS z' hz')
      · exact absurd (h1 (hmemS z hz)) (disjoint_left.1 h.disjoint hP)
  have haa : |a - a| ≤ d := by rwa [sub_self, abs_zero]
  rw [hiff hz, hiff haa]
  exact ⟨key hz haa, key haa hz⟩

end Cut

open Cut in
/-- **Glued markings carried along.** -/
theorem IsGlue.map {c c' : Cut} {B B₁ B₂ : Set (ℂ × ℝ)} {φ₁ φ₂ φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (h : IsGlue c B B₁ B₂ φ₁ φ₂ φ) (K : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) {κ : ℝ} (hκ : 0 < κ)
    (hK : ∀ p ∈ core κ, K (c.map p) = c'.map p) :
    IsGlue c' (K '' B) (K '' B₁) (K '' B₂) (φ₁.trans K) (φ₂.trans K) (φ.trans K) := by
  have hev : ∀ {c c' : Cut}, (∀ p ∈ core κ, K (c.map p) = c'.map p) →
      ∀ᶠ p in 𝓝ˢ pushNeck, K (c.map p) = c'.map p := fun {c c'} hK => by
    have hsub : pushNeck ⊆ interior (core κ) := by
      rw [core, interior_prod_eq, interior_closedBall _ (by linarith : (1 + κ) ≠ 0), interior_Icc]
      exact prod_mono (closedBall_subset_ball (by linarith))
        (Icc_subset_Ioo (by norm_num) (by norm_num))
    filter_upwards [Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hsub) interior_subset]
      with p hp
    exact hK p hp
  have hflip : ∀ p ∈ core κ, K (c.flip.map p) = c'.flip.map p := fun p hp => by
    rw [map_flip, map_flip]
    exact hK _ (flipPoint_mem_core hp)
  have h0 : K (c.map 0) = c'.map 0 :=
    hK 0 ⟨mem_closedBall_zero_iff.2 (by simp; linarith), by norm_num⟩
  have hnot : ∀ {S : Set (ℂ × ℝ)}, c.map 0 ∉ S → c'.map 0 ∉ K '' S := fun hS => by
    rw [← h0]
    exact fun hm => hS (K.injective.mem_set_image.1 hm)
  have hconj : ∀ {ψ R : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}, MarkingEquiv (ψ.trans R) φ →
      MarkingEquiv ((ψ.trans K).trans ((K.symm.trans R).trans K)) (φ.trans K) := fun {ψ R} he =>
    (MarkingEquiv.of_eqOn fun p _ => by simp).trans (he.comp_left K)
  obtain ⟨himg, ⟨hn, R, hR, he⟩ | ⟨hn, R, hR, he⟩⟩ := h
  · exact ⟨by rw [image_trans, himg], .inl ⟨hnot hn, _, hR.map K (hev hK), hconj he⟩⟩
  · exact ⟨by rw [image_trans, himg], .inr ⟨hnot hn, _, hR.map K (hev hflip), hconj he⟩⟩

end HandleCalculus.Gamma4

end
