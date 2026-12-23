/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Halves
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Coordinates

/-!
# The strips of a graph with an inserted coupon

A coupon inserted in an arc does not change the strips of the graph.  The strip of every half of an
arc is stretched along the arc.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.exists_stretch`: the coordinates on the strips.
* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.core_eq`: both graphs have the same strips.
-/

open Set RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box portPlace)

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W}

theorem middle_mem_box {t ζ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1) :
    ((1 / 2, t, ζ) : ℝ × ℝ × ℝ) ∈ box :=
  ⟨by norm_num, ht, hζ⟩

theorem height_injective {r : Fin Γ.arcs} {t t' ζ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1)
    (h : Γ.arc r (1 / 2, t, ζ) = Γ.arc r (1 / 2, t', ζ)) : t = t' :=
  congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
    (Γ.injOn_thick (.inl r) (middle_mem_box ht hζ) (middle_mem_box ht' hζ) h)

/-- The height of a line on the strip of an arc is continuous. -/
theorem continuousOn_height {r : Fin Γ.arcs} {h : ℝ → ℝ} {ζ : ℝ} (hζ : ζ ∈ Icc (-1 : ℝ) 1)
    (hh : MapsTo h (Icc 0 1) (Icc 0 1)) {f : ℝ → W.W} (hf : ContinuousOn f (Icc 0 1))
    (H : ∀ t ∈ Icc (0 : ℝ) 1, f t = Γ.arc r (1 / 2, h t, ζ)) : ContinuousOn h (Icc 0 1) := by
  have hl : Topology.IsClosedEmbedding fun t : Icc (0 : ℝ) 1 => Γ.arc r (1 / 2, t, ζ) :=
    ((Γ.continuousOn_thick (.inl r)).comp_continuous (by fun_prop)
      fun t => middle_mem_box t.2 hζ).isClosedEmbedding
        fun t t' h => Subtype.ext (height_injective t.2 t'.2 hζ h)
  rw [continuousOn_iff_continuous_domRestrict] at hf ⊢
  exact continuous_subtype_val.comp ((hl.continuous_iff (f := fun t : Icc (0 : ℝ) 1 =>
    (⟨h t, hh t.2⟩ : Icc (0 : ℝ) 1))).2 (hf.congr fun t => H t t.2))

theorem arc_mem_core (r : Fin Γ.arcs) {t ζ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hζ : ζ ∈ Icc (-1 : ℝ) 1) : Γ.arc r (1 / 2, t, ζ) ∈ Γ.core := by
  obtain ⟨e, o, ⟨s, y, z⟩, hq, h⟩ := Γ.exists_armBlock_eq r (middle_mem_box ht hζ)
  obtain ⟨h₁, -, h₂⟩ := (Prod.ext_iff.1 (Γ.injOn_thick (.inl r) (arm_mem_box ((r, e), o) hq)
    (middle_mem_box ht hζ) h)).imp_right Prod.ext_iff.1
  obtain rfl : z = ζ := h₂
  obtain rfl : y = 0 := by
    simp only at h₁
    revert h₁
    cases (o == e) <;> simp [outward]
  obtain ⟨s', hs', h'⟩ := exists_block_eq_armBlock ((r, e), o) hq.1
  exact mem_iUnion.2 ⟨_, (s', 0, z), ⟨hs', rfl, hq.2.2⟩, (h' _).trans h⟩

/-- The points of the strips are on arcs or on coupons. -/
theorem mem_core_cases {w : W.W} (h : w ∈ Γ.core) :
    (∃ r, ∃ t ∈ Icc (0 : ℝ) 1, ∃ ζ ∈ Icc (-1 : ℝ) 1, Γ.arc r (1 / 2, t, ζ) = w) ∨
      ∃ l : Γ.Leg, ∃ o, ∃ s ∈ Icc (1 / 2 : ℝ) 1, ∃ ζ ∈ Icc (-1 : ℝ) 1,
        block (l.tip, o) (s, 0, ζ) = w := by
  obtain ⟨a, p, ⟨hs, h₀, hζ⟩, rfl⟩ := mem_iUnion.1 h
  obtain ⟨s, y, ζ⟩ := p
  obtain rfl : y = 0 := h₀
  rcases block_cases a (p := (s, 0, ζ)) ⟨hs, by norm_num, hζ⟩ with
    ⟨s', hs', -, e⟩ | ⟨l, hl, s', hs', e, -⟩
  · refine .inl ⟨a.1.1, AffineMap.lineMap (1 / 2) (level a.1.2) s',
      (convex_Icc (0 : ℝ) 1).lineMap_mem (by norm_num) (level_mem _) hs', ζ, hζ, ?_⟩
    rw [e, armBlock]
    simp
  · obtain ⟨a, o⟩ := a
    obtain rfl : l.tip = a := hl
    have e : s' = 2 * s - 1 := e
    exact .inr ⟨l, o, s, ⟨by linarith [hs'.1], hs.2⟩, ζ, hζ, rfl⟩

namespace Insertion

variable (J : Γ.Insertion Γ')

/-- **The heights of a piece** on its arc. -/
theorem exists_height (r : Fin Γ'.arcs) : ∃ h : ℝ → ℝ, ContinuousOn h (Icc 0 1) ∧
    StrictMonoOn h (Icc 0 1) ∧ MapsTo h (Icc 0 1) (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ Icc (-1 : ℝ) 1,
      Γ'.arc r (1 / 2, t, ζ) = Γ.arc (J.arc r) (1 / 2, h t, ζ)) ∧
    ∀ e, r ≠ J.piece e → h (level e) = level e := by
  obtain ⟨h, hs, H⟩ := J.arc_eq r
  have h₀ : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hm : MapsTo h (Icc 0 1) (Icc 0 1) := fun t ht => (H _ (middle_mem_box ht h₀)).1
  have H' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ Icc (-1 : ℝ) 1,
      Γ'.arc r (1 / 2, t, ζ) = Γ.arc (J.arc r) (1 / 2, h t, ζ) := fun t ht ζ hζ => by
    obtain ⟨-, w, -, e⟩ := H _ (middle_mem_box ht hζ)
    simpa using e
  refine ⟨h, continuousOn_height h₀ hm ((Γ'.continuousOn_thick (.inl r)).comp (by fun_prop)
    fun t ht => middle_mem_box ht h₀) fun t ht => H' t ht 0 h₀, hs, hm, H', fun e he => ?_⟩
  refine height_injective (hm (level_mem e)) (level_mem e) h₀ ((H' _ (level_mem e) 0 h₀).symm.trans
    (J.arc_level_eq (a := (r, e)) (fun h => he ?_) fun h => he ?_))
  · rw [piece, ← h]
    simp
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    simp [piece]

/-- The strip in an old coupon. -/
theorem block_leg (l : Γ.Leg) (o : Bool) {s : ℝ} (hs : s ∈ Icc (1 / 2 : ℝ) 1) {ζ : ℝ}
    (hζ : ζ ∈ Icc (-1 : ℝ) 1) :
    block ((J.leg l).tip, o) (s, 0, ζ) = block (l.tip, o) (s, 0, ζ) := by
  obtain ⟨q, hq, e⟩ := block_zero_seat (J.leg l) o hs.1 hs.2 hζ
  obtain ⟨q', hq', e'⟩ := block_zero_seat l o hs.1 hs.2 hζ
  have hp : ∀ {n n' : ℕ} (h : n = n') (i : Fin n) (top : Bool),
      legPlace (i.cast h) top = legPlace i top := by rintro n _ rfl i top; rfl
  have hn : (Γ.legs l.1 l.2.1).length = (Γ'.legs (J.leg l).1 (J.leg l).2.1).length := by
    rw [J.legs_eq, List.length_map]
    rfl
  rw [show legPlace (J.leg l).2.2 (J.leg l).2.1 = legPlace l.2.2 l.2.1 from hp hn _ _] at hq
  obtain rfl : q = q' := hq.trans hq'.symm
  have hu : 2 - 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine e.trans ((J.coupon_eq l.1 ⟨?_, ?_, hζ⟩).trans e'.symm) <;> rw [hq]
  · exact (convex_Icc (0 : ℝ) 1).lineMap_mem (by norm_num) (legPlace l.2.2 l.2.1).2.1
      ⟨mul_nonneg hu.1 (by linarith [hu.2]), by nlinarith [hu.1, hu.2]⟩
  · exact (convex_Icc (0 : ℝ) 1).lineMap_mem (by norm_num) (level_mem _) hu

/-- The strip in the new coupon is its middle line. -/
theorem block_inner (e o : Bool) {s : ℝ} (hs : s ∈ Icc (1 / 2 : ℝ) 1) {ζ : ℝ}
    (hζ : ζ ∈ Icc (-1 : ℝ) 1) :
    block ((J.piece e, e), o) (s, 0, ζ) = Γ'.coupon (J.coupon none)
      (1 / 2, AffineMap.lineMap (1 / 2) (level (J.below.2 != e)) (2 - 2 * s), ζ) := by
  obtain ⟨q, hq, h⟩ := block_zero_seat (J.inner e) o hs.1 hs.2 hζ
  have hp : ∀ {n : ℕ} (h : n = 1) (i : Fin n) (top : Bool), (legPlace i top).1.1 = 1 / 2 := by
    rintro _ rfl i top
    rw [Subsingleton.elim i 0]
    norm_num [legPlace, portPlace]
  rw [show (legPlace (J.inner e).2.2 (J.inner e).2.1).1.1 = 1 / 2 from hp (J.length_inner _) _ _,
    AffineMap.lineMap_same_apply] at hq
  rw [J.tip_inner] at h
  rw [h, hq]
  rfl

theorem inner_mem_core {t ζ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1) :
    Γ'.coupon (J.coupon none) (1 / 2, t, ζ) ∈ Γ'.core := by
  obtain ⟨b, s, hs, rfl⟩ : ∃ b : Bool, ∃ s ∈ Icc (1 / 2 : ℝ) 1,
      (AffineMap.lineMap (1 / 2) (level b) (2 - 2 * s) : ℝ) = t := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    rcases le_total t (1 / 2) with h | h
    · exact ⟨false, 1 / 2 + t, ⟨by linarith [ht.1], by linarith⟩, by norm_num [level]; ring⟩
    · exact ⟨true, 3 / 2 - t, ⟨by linarith [ht.2], by linarith⟩, by norm_num [level]; ring⟩
  have hb : (J.below.2 != (J.below.2 != b)) = b := by cases J.below.2 <;> cases b <;> rfl
  have h := J.block_inner (J.below.2 != b) true hs hζ
  rw [hb] at h
  exact mem_iUnion.2 ⟨_, (s, 0, ζ), ⟨⟨by linarith [hs.1], hs.2⟩, rfl, hζ⟩, h⟩

/-- The strip of the divided arc is made up of those of both pieces and of the new coupon. -/
theorem whole_mem_core {t ζ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1) :
    Γ.arc J.whole (1 / 2, t, ζ) ∈ Γ'.core := by
  choose h hc _ hm H hl using fun e => J.exists_height (J.piece e)
  have hr : ∀ e, ∀ t' ∈ Icc (0 : ℝ) 1, Γ.arc J.whole (1 / 2, h e t', ζ) ∈ Γ'.core :=
    fun e t' ht' => by
      rw [← J.arc_piece e, ← H e t' ht' ζ hζ]
      exact arc_mem_core _ ht' hζ
  have h₀ : h true 0 = 0 := by
    simpa [level] using hl true false fun h => by simpa using J.piece_injective h
  have h₁ : h false 1 = 1 := by
    simpa [level] using hl false true fun h => by simpa using J.piece_injective h
  rcases le_or_gt t (h true 1) with h₂ | h₂
  · obtain ⟨t', ht', rfl⟩ := intermediate_value_Icc zero_le_one (hc true) ⟨h₀.trans_le ht.1, h₂⟩
    exact hr _ _ ht'
  rcases le_or_gt (h false 0) t with h₃ | h₃
  · obtain ⟨t', ht', rfl⟩ := intermediate_value_Icc zero_le_one (hc false) ⟨h₃, ht.2.trans h₁.ge⟩
    exact hr _ _ ht'
  choose! c hcm hc' using fun t' ht' => J.inserted t' ht' ζ hζ
  have hcc := continuousOn_height hζ (fun t' => hcm t')
    ((Γ'.continuousOn_thick (.inr (J.coupon none))).comp (f := fun t' : ℝ => (1 / 2, t', ζ))
      (by fun_prop) fun t' ht' => middle_mem_box ht' hζ) hc'
  -- the ends of the coupon
  have he : ∀ e, c (level (J.below.2 != e)) = h e (level e) := fun e => by
    have h₄ := J.block_inner e true (s := 1 / 2) (by norm_num) hζ
    have h₅ := block_zero_arm (J.inner e) true (s := 1 / 2) le_rfl ζ
    rw [J.tip_inner, h₄] at h₅
    norm_num at h₅
    rw [hc' _ (level_mem _), H e _ (level_mem _) ζ hζ, J.arc_piece] at h₅
    exact height_injective (hcm _ (level_mem _)) (hm e (level_mem _)) hζ h₅
  have hu : t ∈ uIcc (c 0) (c 1) := by
    have h₄ := he true
    have h₅ := he false
    revert h₄ h₅
    cases J.below.2 <;> simp only [level] <;> norm_num <;> intro h₄ h₅ <;> rw [h₄, h₅]
    · exact Icc_subset_uIcc' ⟨h₂.le, h₃.le⟩
    · exact Icc_subset_uIcc ⟨h₂.le, h₃.le⟩
  obtain ⟨t', ht', rfl⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le zero_le_one]) hu
  rw [uIcc_of_le zero_le_one] at ht'
  exact (hc' t' ht').symm ▸ J.inner_mem_core ht' hζ

include J in
/-- **The inserted coupon does not change the strips.** -/
theorem core_eq : Γ'.core = Γ.core := by
  refine subset_antisymm (fun w hw => ?_) fun w hw => ?_
  · rcases mem_core_cases hw with ⟨r, t, ht, ζ, hζ, rfl⟩ | ⟨l, o, s, hs, ζ, hζ, rfl⟩
    · obtain ⟨t', ht', e⟩ := J.exists_arc_mid r ht hζ
      exact e ▸ arc_mem_core _ ht' hζ
    · rcases J.leg_cases l with ⟨l, rfl⟩ | ⟨e, rfl⟩
      · rw [J.block_leg l o hs hζ]
        exact mem_iUnion.2 ⟨_, (s, 0, ζ), ⟨⟨by linarith [hs.1], hs.2⟩, rfl, hζ⟩, rfl⟩
      · rw [J.tip_inner, J.block_inner e o hs hζ]
        have hu : 2 - 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        obtain ⟨t', ht', e⟩ := J.inserted _ ((convex_Icc (0 : ℝ) 1).lineMap_mem (x := 1 / 2)
          (by norm_num) (level_mem (J.below.2 != e)) hu) ζ hζ
        exact e ▸ arc_mem_core _ ht' hζ
  · rcases mem_core_cases hw with ⟨r, t, ht, ζ, hζ, rfl⟩ | ⟨l, o, s, hs, ζ, hζ, rfl⟩
    · obtain ⟨r, rfl⟩ := J.arc_surjective r
      by_cases hr : J.arc r = J.whole
      · exact hr ▸ J.whole_mem_core ht hζ
      · exact J.arc_eq_of_ne r hr (middle_mem_box ht hζ) ▸ arc_mem_core _ ht hζ
    · rw [← J.block_leg l o hs hζ]
      exact mem_iUnion.2 ⟨_, (s, 0, ζ), ⟨⟨by linarith [hs.1], hs.2⟩, rfl, hζ⟩, rfl⟩

/-- The middle of the first piece is that of the arc.  Then this is the only half of an arc that
becomes shorter. -/
theorem exists_armStretch
    (hm : Γ'.arc (J.piece true) (1 / 2, 1 / 2, 0) = Γ.arc J.whole (1 / 2, 1 / 2, 0))
    (a : Fin Γ.arcs × Bool) : ∃ k : ℝ → ℝ, ContinuousOn k (Icc 0 1) ∧ StrictMonoOn k (Icc 0 1) ∧
      0 ≤ k 0 ∧ k 1 = 1 ∧ (a ≠ (J.whole, true) → k 0 = 0) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ Icc (-1 : ℝ) 1,
        Γ'.arc (J.half a).1 (1 / 2, AffineMap.lineMap (1 / 2) (level a.2) s, ζ) =
          Γ.arc a.1 (1 / 2, AffineMap.lineMap (1 / 2) (level a.2) (k s), ζ) := by
  obtain ⟨h, hc, hs, hM, H, hl⟩ := J.exists_height (J.half a).1
  have h₁ : h (level a.2) = level a.2 := hl _ fun e => J.half_ne_piece a a.2 (Prod.ext e rfl)
  have h₀ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  rw [J.arc_half] at H
  have hmid : a ≠ (J.whole, true) → h (1 / 2) = 1 / 2 := fun ha => by
    refine height_injective (hM h₀.1) h₀.1 h₀.2 ((H _ h₀.1 0 h₀.2).symm.trans ?_)
    by_cases hw : a.1 = J.whole
    · obtain ⟨r, _ | _⟩ := a <;> obtain rfl : r = J.whole := hw
      · rw [J.half_whole]
        exact hm
      · exact (ha rfl).elim
    · exact (J.arc_eq_of_ne _ (by rwa [J.arc_half]) (middle_mem_box h₀.1 h₀.2)).trans
        (by rw [J.arc_half])
  have hmid' : a = (J.whole, true) → 1 / 2 ≤ h (1 / 2) := by
    rintro rfl
    by_contra! h₂
    obtain ⟨t, ht, h₃⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (hc.mono (Icc_subset_Icc_left (by norm_num))) ⟨h₂.le, show 1 / 2 ≤ h 1 from by
        rw [show h 1 = 1 from h₁]; norm_num⟩
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have h₄ := H t ht 0 h₀.2
    rw [h₃, ← hm, J.half_whole] at h₄
    exact (Γ'.arc_disjoint _ _ fun h => by simpa using J.piece_injective h).ne_of_mem
      (mem_image_of_mem _ (middle_mem_box ht h₀.2))
        (mem_image_of_mem _ (middle_mem_box h₀.1 h₀.2)) h₄
  have hL : ∀ s, (AffineMap.lineMap (1 / 2) (level a.2) s : ℝ) = 1 / 2 + outward a.2 * (s / 2) :=
    fun s => by cases a.2 <;> norm_num [AffineMap.lineMap_apply, level, outward] <;> ring
  have ho : outward a.2 * outward a.2 = 1 := by cases a.2 <;> norm_num [outward]
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 + outward a.2 * (s / 2) ∈ Icc (0 : ℝ) 1 :=
    fun s hs => hL s ▸ (convex_Icc (0 : ℝ) 1).lineMap_mem h₀.1 (level_mem _) hs
  simp only [hL]
  refine ⟨fun s => outward a.2 * (2 * h (1 / 2 + outward a.2 * (s / 2)) - 1),
    continuousOn_const.mul ((continuousOn_const.mul (hc.comp (by fun_prop) hmem)).sub
      continuousOn_const), fun s hs₁ t ht hst => ?_, ?_, ?_, fun ha => ?_, fun s hs₁ ζ hζ => ?_⟩
  · have h₂ := hs.lt_iff_lt (hmem s hs₁) (hmem t ht)
    have h₃ := hs.lt_iff_lt (hmem t ht) (hmem s hs₁)
    revert h₂ h₃
    cases a.2 <;> simp only [outward] <;> norm_num <;> intro h₂ h₃ <;> grind
  · show 0 ≤ outward a.2 * (2 * h (1 / 2 + outward a.2 * (0 / 2)) - 1)
    rw [zero_div, mul_zero, add_zero]
    by_cases ha : a = (J.whole, true)
    · rw [ha, outward, if_pos rfl]
      linarith [hmid' ha]
    · rw [hmid ha]
      norm_num
  · show outward a.2 * (2 * h (1 / 2 + outward a.2 * (1 / 2)) - 1) = 1
    rw [← hL, AffineMap.lineMap_apply_one, h₁]
    cases a.2 <;> norm_num [level, outward]
  · show outward a.2 * (2 * h (1 / 2 + outward a.2 * (0 / 2)) - 1) = 0
    rw [zero_div, mul_zero, add_zero, hmid ha]
    norm_num
  · rw [H _ (hmem s hs₁) ζ hζ]
    congr 3
    linear_combination (1 / 2 - h (1 / 2 + outward a.2 * (s / 2))) * ho

/-- **The strip of a half of an arc is stretched** along the arc. -/
theorem exists_stretch
    (hm : Γ'.arc (J.piece true) (1 / 2, 1 / 2, 0) = Γ.arc J.whole (1 / 2, 1 / 2, 0))
    (a : Fin Γ.arcs × Bool) : ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) ∧ StrictMonoOn g (Icc 0 1) ∧
      0 ≤ g 0 ∧ g 1 = 1 ∧ (a ≠ (J.whole, true) → g 0 = 0) ∧ ∀ o, ∀ p ∈ stripBox,
        block (J.half a, o) (p.1, 0, p.2) = block (a, o) (g p.1, 0, p.2) := by
  obtain ⟨k, hc, hs, h₀, h₁, hk, H⟩ := J.exists_armStretch hm a
  by_cases hl : ∃ l : Γ.Leg, l.tip = a
  · obtain ⟨l, rfl⟩ := hl
    have hM : ∀ s ∈ Icc (0 : ℝ) 1, min (2 * s) 1 ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨le_min (by linarith [hs.1]) zero_le_one, min_le_right _ _⟩
    refine ⟨fun s => k (min (2 * s) 1) / 2 + max (s - 1 / 2) 0,
      ((hc.comp (by fun_prop) hM).div_const 2).add (by fun_prop), fun s hs₁ t ht hst => ?_, ?_, ?_,
      fun ha => ?_, fun o p hp => ?_⟩
    · rcases lt_or_ge s (1 / 2) with h | h
      · have h₂ : k (min (2 * s) 1) < k (min (2 * t) 1) := hs (hM s hs₁) (hM t ht) (by
          rw [min_eq_left (by linarith)]
          exact lt_min (by linarith) (by linarith))
        have h₃ : max (s - 1 / 2) 0 ≤ max (t - 1 / 2) 0 := max_le_max_right _ (by linarith)
        simp only
        linarith
      · simp only
        rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
          max_eq_left (by linarith)]
        linarith
    · norm_num
      linarith
    · norm_num [h₁]
    · norm_num [hk ha]
    · have hk₁ : ∀ s ∈ Icc (0 : ℝ) 1, k s ≤ 1 := fun s hs' =>
        h₁ ▸ hs.monotoneOn hs' ⟨zero_le_one, le_rfl⟩ hs'.2
      beta_reduce
      rcases le_total p.1 (1 / 2) with h | h
      · have hm' : 2 * p.1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp.1.1], by linarith⟩
        have e := block_zero_arm (J.leg l) o h p.2
        rw [J.tip_leg] at e
        rw [min_eq_left hm'.2, max_eq_right (by linarith), add_zero,
          block_zero_arm l o (by linarith [hk₁ _ hm']), mul_div_cancel₀ _ two_ne_zero]
        exact e.trans (H _ hm' _ hp.2)
      · have e := J.block_leg l o ⟨h, hp.1.2⟩ hp.2
        rw [J.tip_leg] at e
        rw [min_eq_right (by linarith), max_eq_left (by linarith), h₁, add_sub_cancel]
        exact e
  · have hl' : ¬ ∃ l : Γ'.Leg, l.tip = J.half a := by
      rintro ⟨l, h⟩
      rcases J.leg_cases l with ⟨l, rfl⟩ | ⟨e, rfl⟩
      · exact hl ⟨l, J.half_injective ((J.tip_leg l).symm.trans h)⟩
      · exact J.half_ne_piece a e (h.symm.trans (J.tip_inner e))
    refine ⟨k, hc, hs, h₀, h₁, hk, fun o p hp => ?_⟩
    rw [block_free hl', block_free hl]
    simpa [armBlock, J.half_snd] using H _ hp.1 _ hp.2

end Insertion

end FurtherTheory.GraphHQFT.RibbonGraph

end
