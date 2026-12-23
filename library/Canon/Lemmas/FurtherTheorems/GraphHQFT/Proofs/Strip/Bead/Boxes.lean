/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Halves
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.GivenEnds
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Narrowing

/-!
# Boxes for an inserted coupon

A coupon is inserted in an arc of a ribbon graph.  If the arcs of the new graph are made narrower
near their free ends, then the arcs of the old graph can be made narrower too, such that they have
the same ends.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.exists_rebox`: these boxes.
-/

open Set Filter Topology RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph.Insertion

open FurtherTheorems.GraphHQFT (RunsAlong)
open FurtherTheorems.GraphHQFT.Thickening
open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W} (J : Γ.Insertion Γ')

theorem _root_.FurtherTheory.GraphHQFT.RibbonGraph.Leg.tip_mem (l : Γ.Leg) :
    l.tip ∈ Γ.legs l.1 l.2.1 :=
  List.get_mem _ _

/-- A half of an arc is attached to a coupon of the new graph exactly if it is to one of the old
graph. -/
theorem exists_half_mem_iff (a : Fin Γ.arcs × Bool) :
    (∃ c top, J.half a ∈ Γ'.legs c top) ↔ ∃ c top, a ∈ Γ.legs c top := by
  constructor
  · rintro ⟨c, top, h⟩
    obtain ⟨i, hi⟩ := List.get_of_mem h
    rcases J.leg_cases ⟨c, top, i⟩ with ⟨l, hl⟩ | ⟨e, he⟩
    · obtain rfl : l.tip = a :=
        J.half_injective ((J.tip_leg l).symm.trans ((congrArg Leg.tip hl).trans hi))
      exact ⟨_, _, l.tip_mem⟩
    · exact absurd (((J.tip_inner e).symm.trans (congrArg Leg.tip he)).trans hi).symm
        (J.half_ne_piece a e)
  · rintro ⟨c, top, h⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem h
    have h' := (J.leg ⟨c, top, i⟩).tip_mem
    rw [J.tip_leg] at h'
    exact ⟨_, _, h'⟩

/-- The ends of a piece on the new coupon. -/
theorem eq_of_piece_mem {e e' top : Bool} (h : (J.piece e, e') ∈ Γ'.legs (J.coupon none) top) :
    e' = e := by
  obtain ⟨i, hi⟩ := List.get_of_mem h
  rcases J.leg_cases ⟨_, top, i⟩ with ⟨l, hl⟩ | ⟨e₁, he⟩
  · have := J.coupon.injective (congrArg Sigma.fst hl)
    simp at this
  · have h₁ := ((J.tip_inner e₁).symm.trans (congrArg Leg.tip he)).trans hi
    rw [← J.piece_injective (congrArg Prod.fst h₁)]
    exact (congrArg Prod.snd h₁).symm

theorem exists_piece_mem (e : Bool) : ∃ top, (J.piece e, e) ∈ Γ'.legs (J.coupon none) top := by
  have h := (J.inner e).tip_mem
  rw [J.tip_inner] at h
  exact ⟨_, h⟩

/-- The pieces run along the arcs. -/
theorem exists_runsAlong (r : Fin Γ'.arcs) :
    ∃ h, RunsAlong (Γ.arc (J.arc r)) (Γ'.arc r) h 1 := by
  obtain ⟨h, hm, H⟩ := J.arc_eq r
  refine ⟨h, hm, fun t ht => (H (1 / 2, t, 0) ⟨by norm_num, ht, by norm_num⟩).1, fun p hp => ?_⟩
  obtain ⟨-, w, hw, e⟩ := H p hp
  exact ⟨w, hw, by rw [e, Pi.one_apply, one_mul]⟩

/-- **The heights of the pieces** on the divided arc: the coupon is between them. -/
theorem exists_heights : ∃ h : Bool → ℝ → ℝ,
    (∀ e, RunsAlong (Γ.arc J.whole) (Γ'.arc (J.piece e)) (h e) 1) ∧ h true 0 = 0 ∧ h false 1 = 1 ∧
      h true 1 ≤ h false 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
        ∃ y ∈ Icc (h true 1) (h false 0),
          Γ'.coupon (J.coupon none) (1 / 2, t, z) = Γ.arc J.whole (1 / 2, y, z) := by
  have h₀ (e : Bool) : ∃ h, RunsAlong (Γ.arc J.whole) (Γ'.arc (J.piece e)) h 1 :=
    J.arc_piece e ▸ J.exists_runsAlong (J.piece e)
  choose h H using h₀
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ((1 / 2, t, z) : ℝ × ℝ × ℝ) ∈ box :=
    fun t ht z hz => ⟨by norm_num, ht, hz⟩
  have hm : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      Γ'.arc (J.piece e) (1 / 2, t, z) = Γ.arc J.whole (1 / 2, h e t, z) := fun e t ht z hz => by
    obtain ⟨w, -, h'⟩ := (H e).exists_width _ (hb t ht z hz)
    simpa using h'
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hl : ∀ e, h e (level !e) = level !e := fun e => by
    have h₁ : (J.piece e, !e) ∉ Γ'.legs (J.coupon none) false ∧
        (J.piece e, !e) ∉ Γ'.legs (J.coupon none) true :=
      ⟨fun h => by simpa using J.eq_of_piece_mem h, fun h => by simpa using J.eq_of_piece_mem h⟩
    rw [J.legs_false, J.legs_true, List.mem_singleton, List.mem_singleton] at h₁
    have h₂ := J.arc_level_eq h₁.1 h₁.2
    rw [J.arc_piece, hm e _ (level_mem _) 0 hz] at h₂
    exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (Γ.injOn_thick (.inl J.whole)
      (hb _ ((H e).mapsTo (level_mem _)) 0 hz) (hb _ (level_mem _) 0 hz) h₂)
  have hc : ∀ e, ContinuousOn (h e) (Icc 0 1) := fun e => (H e).continuousOn (Γ.isThick_arc _)
    (Γ'.isThick_arc _) contDiff_const fun _ => by simp
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have ht₀ : h true 0 = 0 := hl true
  have hf₁ : h false 1 = 1 := hl false
  have hle : h true 1 ≤ h false 0 := by
    by_contra! h'
    obtain ⟨t, ht, h₁⟩ := intermediate_value_Icc zero_le_one (hc true)
      (show h false 0 ∈ Icc (h true 0) (h true 1) from
        ⟨ht₀.symm ▸ ((H false).mapsTo h01.1).1, h'.le⟩)
    have h₂ := J.piece_injective.ne (show true ≠ false by simp)
    exact (Γ'.arc_disjoint _ _ h₂).ne_of_mem (mem_image_of_mem _ (hb t ht 0 hz))
      (mem_image_of_mem _ (hb 0 h01.1 0 hz))
      ((hm _ t ht 0 hz).trans (h₁ ▸ (hm _ 0 h01.1 0 hz).symm))
  refine ⟨h, H, ht₀, hf₁, hle, fun t ht z hz => ?_⟩
  obtain ⟨y, hy, h₁⟩ := J.inserted t ht z hz
  refine ⟨y, ?_, h₁⟩
  have key : ∀ e, ∀ t' ∈ Icc (0 : ℝ) 1, h e t' = y → t' = level e := fun e t' ht' h' => by
    obtain ⟨e', top, h₂, h₃⟩ := Γ'.arc_coupon (J.piece e) (J.coupon none) _ (hb t' ht' z hz) _
      (hb t ht z hz) ((hm e t' ht' z hz).trans (h' ▸ h₁.symm))
    rw [← J.eq_of_piece_mem h₂]
    exact h₃
  constructor
  · by_contra! h'
    obtain ⟨t', ht', h₂⟩ := intermediate_value_Icc zero_le_one (hc true)
      (show y ∈ Icc (h true 0) (h true 1) from ⟨ht₀.symm ▸ hy.1, h'.le⟩)
    have h₃ := key true t' ht' h₂
    simp only [level, if_true] at h₃
    rw [← h₂, h₃] at h'
    exact h'.false
  · by_contra! h'
    obtain ⟨t', ht', h₂⟩ := intermediate_value_Icc zero_le_one (hc false)
      (show y ∈ Icc (h false 0) (h false 1) from ⟨h'.le, hf₁.symm ▸ hy.2⟩)
    have h₃ := key false t' ht' h₂
    simp only [level, Bool.false_eq_true, if_false] at h₃
    rw [← h₂, h₃] at h'
    exact h'.false

variable (N : Narrowing Γ')

/-- **The box of an arc** of the old graph along which those of the new graph run. -/
theorem exists_box (hN : ∀ c top, ∀ a ∈ Γ'.legs c top, N.size a = 1) (r : Fin Γ.arcs) :
    ∃ (f : ℝ × ℝ × ℝ → W.W) (ρ v : ℝ → ℝ), IsThick W {e | ∀ c top, (r, e) ∉ Γ.legs c top} f ∧
      RunsAlong (Γ.arc r) f ρ v ∧ SurjOn ρ (Icc 0 1) (Icc 0 1) ∧ (∀ t, v t ∈ Ioc (0 : ℝ) 1) ∧
      (∀ r', J.arc r' = r → ∃ h, RunsAlong f (N.rebox.arc r') h 1) ∧
      (∃ b > 0, ∀ e p, |p.2.1 - level e| < b → f p = N.rebox.arc (J.half (r, e)).1 p) ∧
      (r ≠ J.whole → ∀ r', J.arc r' = r → f = N.rebox.arc r') ∧
      (r = J.whole → (∀ z ∈ Icc (-1 : ℝ) 1,
        N.rebox.arc (J.piece true) (1 / 2, 1 / 2, z) = f (1 / 2, 1 / 2, z)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
          Γ'.coupon (J.coupon none) (1 / 2, t, z) = f (1 / 2, t', z)) := by
  have hF : ∀ r e, (e ∈ {e | ∀ c top, (r, e) ∉ Γ.legs c top} ↔
      e ∈ {e' | ∀ c top, ((J.half (r, e)).1, e') ∉ Γ'.legs c top}) := fun r e => by
    have h := (J.exists_half_mem_iff (r, e)).not
    push Not at h
    exact h.symm
  by_cases hr : r = J.whole
  · subst hr
    obtain ⟨h, H, h₀, h₁, h₂, h₃⟩ := J.exists_heights
    have H' : ∀ e, RunsAlong (Γ.arc J.whole) (N.rebox.arc (J.piece e)) (h e)
        (N.width (J.piece e)) := fun e => by
      have := (H e).trans (N.rebox.runsAlong (J.piece e))
        fun t _ => Ioc_subset_Icc_self (N.width_mem _ t)
      simpa [Narrowing.rebox] using this
    have hs : ∀ e, N.size (J.piece e, e) = 1 := fun e => by
      obtain ⟨top, h⟩ := J.exists_piece_mem e
      exact hN _ _ _ h
    have hw₀ : ∀ t ≥ 1 / 2, N.width (J.piece true) t = 1 := fun t ht => by
      rw [Narrowing.width, hs, Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    have hw₁ : ∀ t ≤ 1 / 2, N.width (J.piece false) t = 1 := fun t ht => by
      rw [Narrowing.width, hs, Real.smoothTransition.zero_of_nonpos (x := 4 * t - 2) (by linarith)]
      ring
    have hF₀ := hF J.whole false
    have hF₁ := hF J.whole true
    rw [J.half_whole] at hF₀ hF₁
    obtain ⟨f, ρ, v, θ, hf, hρ, hv, hρs, hg₀, hg₁, ⟨b, hb, hl⟩, hm, hθ⟩ :=
      (H' true).exists_ends (H' false) (Γ.isThick_arc _) (N.rebox.isThick_arc _)
        (N.rebox.isThick_arc _) (N.contDiff_width _) (N.contDiff_width _) (N.width_mem _)
        (N.width_mem _) hw₀ hw₁ h₀ h₁ h₂ hF₀ hF₁
    refine ⟨f, ρ, v, hf, hρ, hρs, hv, fun r' hr' => ?_, ⟨b, hb, fun e p hp => ?_⟩,
      fun h => absurd rfl h, fun _ => ⟨hm, fun t ht z hz => ?_⟩⟩
    · obtain ⟨_ | _, rfl⟩ := J.eq_piece hr'
      exacts [⟨_, hg₁⟩, ⟨_, hg₀⟩]
    · rw [J.half_whole]
      rw [abs_lt] at hp
      cases e
      · exact (hl p).1 (by simpa [level] using hp.2)
      · exact (hl p).2 (by have := hp.1; simp only [level, if_true] at this; linarith)
    · obtain ⟨y, hy, e⟩ := h₃ t ht z hz
      exact ⟨_, (hθ y hy).1, e.trans ((hθ y hy).2 _ _).symm⟩
  · obtain ⟨r', rfl⟩ := J.arc_surjective r
    have hu : ∀ r'', J.arc r'' = J.arc r' → r'' = r' := fun r'' h => by
      rcases J.arc_eq_arc_iff.1 h with h | ⟨-, h⟩ | ⟨-, h⟩
      · exact h
      · exact absurd (h ▸ J.arc_above) hr
      · exact absurd (h ▸ rfl) hr
    have hh : ∀ e, J.half (J.arc r', e) = (r', e) := fun e =>
      Prod.ext (hu _ (J.arc_half _)) rfl
    have H₁ : RunsAlong (Γ.arc (J.arc r')) (Γ'.arc r') id 1 :=
      ⟨strictMonoOn_id, mapsTo_id _, fun p hp => ⟨1, by norm_num, by
        simpa using J.arc_eq_of_ne r' hr hp⟩⟩
    have H₂ := H₁.trans (N.rebox.runsAlong r') fun t _ => Ioc_subset_Icc_self (N.width_mem _ t)
    refine ⟨N.rebox.arc r', _, _, ?_, H₂, by simpa using N.rebox.surjOn_height r',
      fun t => by simpa using N.rebox.depth_mem r' t, fun r'' h => ?_,
      ⟨1, one_pos, fun e p _ => ?_⟩, fun _ r'' h => ?_, fun h => absurd h hr⟩
    · have h := N.rebox.isThick_arc r'
      have h' : {e | ∀ c top, (J.arc r', e) ∉ Γ.legs c top} =
          {e | ∀ c top, (r', e) ∉ Γ'.legs c top} := Set.ext fun e => by
        have := hF (J.arc r') e
        rwa [hh] at this
      rwa [h']
    · obtain rfl := hu _ h
      exact ⟨id, strictMonoOn_id, mapsTo_id _, fun p _ => ⟨1, by norm_num, by simp⟩⟩
    · rw [hh]
    · rw [hu _ h]

/-- **Boxes with the same ends**: the arcs of the old graph are made narrower, such that the coupon
is inserted in the new boxes. -/
theorem exists_rebox (hN : N.coupon = Γ'.coupon) (hs : ∀ c top, ∀ a ∈ Γ'.legs c top, N.size a = 1) :
    ∃ (R : Rebox Γ) (J' : R.graph.Insertion N.rebox.graph), J'.arc = J.arc ∧
      J'.coupon = J.coupon ∧ J'.below = J.below ∧ J'.above = J.above ∧
      (∀ a : Fin Γ.arcs × Bool, ∃ b > 0, ∀ p, |p.2.1 - level a.2| < b →
        R.graph.arc a.1 p = N.rebox.graph.arc (J.half a).1 p) ∧
      ∀ z ∈ Icc (-1 : ℝ) 1, N.rebox.graph.arc (J.piece true) (1 / 2, 1 / 2, z) =
        R.graph.arc J.whole (1 / 2, 1 / 2, z) := by
  choose f ρ v H using J.exists_box N hs
  have hc : ∀ c, EqOn (N.coupon (J.coupon (some c))) (Γ.coupon c) box := fun c =>
    hN ▸ J.coupon_eq c
  have hj : ∀ c top (i : Fin (Γ.legs c top).length), ∃ δ > 0,
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
      f ((Γ.legs c top).get i).1 (s, level ((Γ.legs c top).get i).2 + t, z) =
        N.coupon (J.coupon (some c))
          (joint (Γ.legs c top).length i ((Γ.legs c top).get i).2 top s t z) := fun c top i => by
    obtain ⟨b, hb, hl⟩ := (H ((Γ.legs c top).get i).1).2.2.2.2.2.1
    obtain ⟨δ, hδ, h⟩ := N.rebox.arc_joint (J.coupon (some c)) top (J.leg ⟨c, top, i⟩).2.2
    have h₁ : (Γ'.legs (J.coupon (some c)) top).get (J.leg ⟨c, top, i⟩).2.2 =
      J.half ((Γ.legs c top).get i) := J.tip_leg ⟨c, top, i⟩
    have h₂ : (Γ'.legs (J.coupon (some c)) top).length = (Γ.legs c top).length := by
      rw [J.legs_eq, List.length_map]
    rw [h₁] at h
    refine ⟨min b δ, lt_min hb hδ, fun s hs z hz t ht => ?_⟩
    obtain ⟨ht₁, ht₂⟩ := lt_min_iff.1 ht
    exact (hl _ _ (by rwa [add_sub_cancel_left])).trans ((h s hs z hz t ht₂).trans (congrArg
      (fun n => N.coupon (J.coupon (some c)) (joint n i ((Γ.legs c top).get i).2 top s t z)) h₂))
  have hm : midline = {1 / 2} ×ˢ Icc 0 1 ×ˢ {0} := by
    ext ⟨s, t, z⟩
    simp [midline, mid, eq_comm, and_left_comm]
  let R : Rebox Γ := {
    coupon := fun c => N.coupon (J.coupon (some c))
    isThick_coupon := fun c => N.isThick_coupon _
    image_coupon_subset := fun c => (hc c).image_eq.subset
    place := fun _ => id
    bijOn_place := fun _ => bijOn_id _
    coupon_square := fun c s hs t ht => by
      have h : ∀ z ∈ Icc (-1 : ℝ) 1,
          N.coupon (J.coupon (some c)) (s, t, z) = Γ.coupon c (s, t, z) := fun z hz =>
        hc c ⟨hs, ht, hz⟩
      refine ⟨h 0 (by norm_num), ?_⟩
      rw [speed_eq_of_eqOn h]
      exact .refl _
    arc := f
    isThick_arc := fun r => (H r).1
    height := ρ
    depth := v
    runsAlong := fun r => (H r).2.1
    surjOn_height := fun r => (H r).2.2.1
    depth_mem := fun r => (H r).2.2.2.1
    arc_joint := hj }
  let J' : R.graph.Insertion N.rebox.graph := {
    arc := J.arc
    coupon := J.coupon
    below := J.below
    above := J.above
    arc_eq_of_ne := fun r h p _ => (congrFun ((H _).2.2.2.2.2.2.1 h r rfl) p).symm
    arc_eq := fun r => by
      obtain ⟨h, h'⟩ := (H _).2.2.2.2.1 r rfl
      refine ⟨h, h'.strictMonoOn, fun p hp => ⟨h'.mapsTo hp.2.1, ?_⟩⟩
      obtain ⟨w, hw, e⟩ := h'.exists_width p hp
      exact ⟨w, hw, e.trans (by rw [Pi.one_apply, one_mul]; rfl)⟩
    coupon_eq := fun c _ _ => rfl
    legs_eq := J.legs_eq
    legs_false := J.legs_false
    legs_true := J.legs_true
    arc_above := J.arc_above
    inserted := fun t ht z hz => by
      obtain ⟨t', ht', e⟩ := ((H J.whole).2.2.2.2.2.2.2 rfl).2 t ht z hz
      exact ⟨t', ht', (congrFun (congrFun hN _) _).trans e⟩
    arc_subset := fun r => by
      have h := J.arc_subset r
      rw [← hN] at h
      simp only [← hm] at h ⊢
      exact (R.sameStrata.image_arc r).superset.trans (h.trans (union_subset_union_left _
        (iUnion_mono fun r' => (N.rebox.sameStrata.image_arc r').subset))) }
  refine ⟨R, J', rfl, rfl, rfl, rfl, fun a => ?_, ((H _).2.2.2.2.2.2.2 rfl).1⟩
  obtain ⟨b, hb, hl⟩ := (H a.1).2.2.2.2.2.1
  exact ⟨b, hb, hl a.2⟩

end FurtherTheory.GraphHQFT.RibbonGraph.Insertion

end
