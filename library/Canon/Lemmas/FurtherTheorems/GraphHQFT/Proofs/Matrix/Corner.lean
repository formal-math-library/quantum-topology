/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Points
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Colouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Meet

/-!
# The corners of the sheets of a cut graph

The corners of the triangles on the sheets are the middles of the front and of the back of the boxes
of coupons and the two ends of the slits of strands.  They are off the graph.  From each of them a
curve in the boxes leads off the graph to the base point of a track of a colouring, and the track
leads on to the base point.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.Corner`, `corner`: the corners and their places.
* `FurtherTheorems.GraphHQFT.CutGraph.cornerCurve`: the curves.
* `FurtherTheorems.GraphHQFT.CutGraph.Colouring.cornerPath`: the paths to the base point.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.cellFace_vertex`: the corners of the triangles.
* `FurtherTheorems.GraphHQFT.CutGraph.corner_injective`: different corners are different points.
-/

open Set Complex RibbonGraphB FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior
open FurtherProofs.HQFTComparison
open DefectTQFT.SurgeryHQFT.OpenBook (endOffset norm_endOffset)
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

/-- A corner: the bottom (`false`) or the top of a coupon, or an end of the slit of a strand. -/
abbrev Corner : Type :=
  (Fin Γ.coupons × Bool) ⊕ (Γ.Strand × Bool)

open scoped Classical in
/-- The level of the slit in the box of a strand: the middle of an arc. -/
def slitLevel (r : Γ.Strand) : ℝ :=
  if r.1.1 ∈ Γ.cut then level r.1.2 else 1 / 2

/-- The place of an end of the slit in the box of a strand. -/
def endPlace (r : Γ.Strand) (b : Bool) : ℝ × ℝ × ℝ :=
  ((endBox b).1, Γ.slitLevel r, (endBox b).2.2)

/-- The place of a corner. -/
def corner : Γ.Corner → W.W :=
  Sum.elim (fun p => Γ.coupon p.1 (poleBox p.2)) fun p => Γ.thick p.1 (Γ.endPlace p.1 p.2)

theorem slitLevel_mem (r : Γ.Strand) : Γ.slitLevel r ∈ Icc (0 : ℝ) 1 := by
  rw [slitLevel]
  split_ifs
  · cases r.1.2 <;> norm_num [level]
  · norm_num

theorem endPlace_mem (r : Γ.Strand) (b : Bool) : Γ.endPlace r b ∈ box :=
  ⟨(endBox_mem b).1, Γ.slitLevel_mem r, (endBox_mem b).2.2⟩

/-- The middle of an arc, in its halves and in its strands. -/
theorem half_endBox (a : Γ.Arc) (e b : Bool) :
    Γ.half a e (endBox b) = Γ.corner (.inr (Γ.strand a e, b)) := by
  show _ = Γ.thick (Γ.strand a e) _
  rw [Γ.thick_strand, endPlace, slitLevel]
  by_cases h : a ∈ Γ.cut
  · rw [Γ.half_of_mem h, strand, dif_pos h, if_pos h]
    refine congrArg (Γ.arc a e) (Prod.ext rfl (Prod.ext ?_ rfl))
    cases e <;> norm_num [endBox, level]
  · rw [Γ.half_of_notMem h, strand, dif_neg h, if_neg h]
    rfl

/-- The corners of a triangle. -/
def cellVertex (x : Γ.Cell) (l : Fin 3) : Γ.Corner :=
  ![.inl (x.1, false), .inr (Γ.strand (Γ.sideArc x.1 x.2.1 x.2.2.1) x.2.1, false),
    .inr (Γ.strand (Γ.sideArc x.1 x.2.1 x.2.2.1) x.2.1, true), .inl (x.1, true)]
    (cellCorner x.2.2.2 l)

/-- A point of a long side of the rectangle of a coupon is in a face of its box. -/
theorem sheet_edge (c : Fin Γ.coupons) (b : Bool) {z : couponPage (Γ.size c)}
    (h : |(z : ℂ).im| = 1 / 8) : Γ.sheet c b z =
      Γ.coupon c (((z : ℂ).re + 3 / 8) / ((Γ.size c : ℝ) - 1 / 4), 1 / 2, -8 * (z : ℂ).im) := by
  have hfar : ∀ j : Fin (Γ.size c), 1 / 8 ≤ ‖(z : ℂ) - (j : ℕ)‖ := fun j => by
    simpa [h] using abs_im_le_norm ((z : ℂ) - (j : ℕ))
  have hR : couponRamp (Γ.size c) z = 0 := by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ((min_le_right _ _).trans ?_)
    rcases (abs_eq (by norm_num)).1 h with e | e <;> simp [e]
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  rw [Γ.sheet_of_forall_le c b fun j => le_trans (by rw [hw]; norm_num) (hfar j),
    narrowed_of_far fun j => lt_of_lt_of_le (by norm_num) (hfar j), hR, zero_div, mul_zero,
    pushBox_apply]
  have := localPush_edge (r := Γ.size c) z.2.1.1 z.2.1.2 h
  rw [show (⟨(z : ℂ).re, (z : ℂ).im⟩ : ℂ) = z from rfl] at this
  rw [this]
  simp [couponBox]

/-- **The corners of the triangles on the sheets.** -/
theorem cellFace_vertex (x : Γ.Cell) (l : Fin 3) :
    Γ.cellFace x (stdSimplex.vertex l) = Γ.corner (Γ.cellVertex x l) := by
  obtain ⟨c, b, j, m⟩ := x
  have hr : (1 : ℝ) ≤ Γ.size c := Nat.one_le_cast.2 (Γ.size_pos c)
  set z := stdFace (Γ.size_pos c) (cellTriangle j m) (stdSimplex.vertex l) with hz
  have hc : (z : ℂ) = cornerPlace (Γ.size c) j (cellCorner m l) := coe_stdFace_vertex _ j m l
  have pole : ∀ d, (z : ℂ) = ⟨((Γ.size c : ℝ) - 1) / 2, cond d (1 / 8) (-(1 / 8))⟩ →
      Γ.sheet c b z = Γ.coupon c (poleBox d) := fun d hd => by
    rw [Γ.sheet_edge c b (by rw [hd]; cases d <;> norm_num), hd]
    refine congrArg _ (Prod.ext ?_ (Prod.ext rfl (by cases d <;> norm_num [poleBox])))
    simp only [poleBox]
    rw [div_eq_iff (by linarith)]
    ring
  have slot : ∀ d, (z : ℂ) = (j : ℕ) + endOffset d →
      Γ.sheet c b z = Γ.corner (.inr (Γ.strand (Γ.sideArc c b j) b, d)) := fun d hd => by
    have hn : ‖(z : ℂ) - (j : ℕ)‖ = 1 / 20 := by rw [hd, add_sub_cancel_left, norm_endOffset]
    rw [Γ.sheet_of_le c b (j := j) (by rw [hn]; norm_num [stripWidth]), tubeBox, hn, hd,
      add_sub_cancel_left, squared_endOffset, ← Γ.half_endBox]
    refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> cases d <;> norm_num [endBox]
  show Γ.sheet c b z = _
  unfold cellVertex
  rcases (show cellCorner m l = 0 ∨ cellCorner m l = 1 ∨ cellCorner m l = 2 ∨
      cellCorner m l = 3 by omega) with h | h | h | h <;> rw [h] at hc ⊢
  exacts [pole false hc, slot false hc, slot true hc, pole true hc]

/-! ### The corners are off the graph -/

theorem strand_val (r : Γ.Strand) : Γ.strand r.1.1 r.1.2 = r := by
  rw [strand]
  split_ifs with h
  · rfl
  · refine Subtype.ext (Prod.ext rfl ?_)
    rcases he : r.1.2 with _ | _
    exacts [rfl, absurd (r.2 he) h]

/-- An end of the slit of a strand in a half of its arc. -/
theorem corner_inr (r : Γ.Strand) (b : Bool) :
    Γ.corner (.inr (r, b)) = Γ.half r.1.1 r.1.2 (endBox b) := by
  rw [Γ.half_endBox, Γ.strand_val]

theorem endBox_mem_halfBox (e b : Bool) : endBox b ∈ halfBox e :=
  ⟨endBox_mem b, by cases e <;> exact le_rfl⟩

/-- The corners are off the graph. -/
theorem corner_mem (v : Γ.Corner) : Γ.corner v ∈ Γ.supportᶜ := by
  rcases v with ⟨c, b⟩ | ⟨r, b⟩
  · exact Γ.coupon_notMem c (poleBox_mem b) (by cases b <;> norm_num [poleBox])
  · exact Γ.arc_notMem _ _ (Γ.endPlace_mem r b) (by cases b <;> norm_num [endPlace, endBox])

/-- **Different corners are different points.** -/
theorem corner_injective : Function.Injective Γ.corner := by
  have cross : ∀ r b c d, Γ.corner (.inr (r, b)) ≠ Γ.corner (.inl (c, d)) := fun r b c d h => by
    rw [Γ.corner_inr] at h
    have := Γ.eq_of_half_eq_coupon (endBox_mem_halfBox r.1.2 b) (poleBox_mem d) h
    revert this
    cases r.1.2 <;> norm_num [endBox]
  rintro (⟨c, b⟩ | ⟨r, b⟩) (⟨c', b'⟩ | ⟨r', b'⟩) h
  · change Γ.coupon c (poleBox b) = Γ.coupon c' (poleBox b') at h
    obtain rfl : c = c' := by_contra fun hc => (Γ.coupon_disjoint c c' hc).ne_of_mem
      (mem_image_of_mem _ (poleBox_mem b)) (mem_image_of_mem _ (poleBox_mem b')) h
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2)
      (Γ.injOn_coupon c (poleBox_mem b) (poleBox_mem b') h)
    cases b <;> cases b' <;> norm_num [poleBox] at this <;> rfl
  · exact absurd h.symm (cross r' b' c b)
  · exact absurd h (cross r b c' b')
  · rw [Γ.corner_inr, Γ.corner_inr,
      Γ.half_eq_half_iff (endBox_mem_halfBox _ b) (endBox_mem_halfBox _ b')] at h
    obtain ⟨ha, hp, he⟩ := h
    have hb := congrArg Prod.fst hp
    obtain rfl : b = b' := by cases b <;> cases b' <;> norm_num [endBox] at hb <;> rfl
    refine congrArg (fun r => Sum.inr (r, b)) ?_
    rw [← Γ.strand_val r, ← Γ.strand_val r', ← ha]
    rcases he with he | he
    · rw [he]
    · rw [strand, strand, dif_neg he, dif_neg he]

/-! ### The curves to the base points of tracks -/

/-- A point of a thickened arc beside its middle, away from the coupons, is off the graph. -/
theorem arc_notMem_beside (a : Γ.Arc) (e : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (hs : p.1 ≠ 1 / 2)
    (h₀ : p.2.1 = 0 → a ∈ Γ.cut ∧ e = false) (h₁ : p.2.1 = 1 → a ∈ Γ.cut ∧ e = true) :
    Γ.arc a e p ∈ Γ.supportᶜ := by
  rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨c, q, ⟨hq₁, hq₂, hq₃ : q.2.2 = 0⟩, h⟩ := h
    rcases Γ.arc_coupon a e c p hp q ⟨hq₁, hq₂, by rw [hq₃]; norm_num⟩ h.symm with
      ⟨h, -, h'⟩ | ⟨h, -, h'⟩
    · exact Bool.false_ne_true ((h' (h₁ h).1).symm.trans (h₁ h).2)
    · exact Bool.false_ne_true ((h₀ h).2.symm.trans (h' (h₀ h).1))
  · obtain ⟨a', e', q, ⟨hq₁ : q.1 = 1 / 2, hq₂, hq₃ : q.2.2 = 0⟩, h⟩ := h
    have hq := mem_image_of_mem (Γ.arc a' e')
      (show q ∈ box from ⟨by rw [hq₁]; norm_num, hq₂, by rw [hq₃]; norm_num⟩)
    obtain rfl : a' = a := by_contra fun ha =>
      (Γ.arc_disjoint a' a e' e ha).ne_of_mem hq (mem_image_of_mem _ hp) h
    have he : Γ.arc a' e' = Γ.arc a' e := by
      by_cases ha : a' ∈ Γ.cut
      · have := Γ.cut_disjoint a' ha
        cases e <;> cases e'
        exacts [rfl, absurd h.symm (this.ne_of_mem (mem_image_of_mem _ hp) hq),
          absurd h (this.ne_of_mem hq (mem_image_of_mem _ hp)), rfl]
      · cases e <;> cases e' <;> simp [Γ.arc_eq a' ha]
    rw [he] at h
    refine hs ((congrArg Prod.fst (Γ.injOn_arc a' e ?_ hp h)).symm.trans hq₁)
    exact ⟨by rw [hq₁]; norm_num, hq₂, by rw [hq₃]; norm_num⟩

/-- The curve along a segment in a box. -/
def boxSegment {f : ℝ × ℝ × ℝ → W.W} (hf : ContinuousOn f box) {p q : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hq : q ∈ box) (h : ∀ s : I, f (boxMix p q s) ∈ Γ.supportᶜ) :
    Path (⟨f p, by simpa [boxMix] using h 0⟩ : ↥Γ.supportᶜ) ⟨f q, by simpa [boxMix] using h 1⟩ where
  toFun s := ⟨f (boxMix p q s), h s⟩
  continuous_toFun := (hf.comp_continuous (by unfold boxMix; fun_prop)
    (boxMix_mem hp hq)).subtype_mk _
  source' := Subtype.ext (congrArg f (by simp [boxMix]))
  target' := Subtype.ext (congrArg f (by simp [boxMix]))

theorem continuousOn_arc (a : Γ.Arc) (e : Bool) : ContinuousOn (Γ.arc a e) box := by
  obtain ⟨D⟩ := nonempty_thickChart (Γ.isThick_arc a e)
  exact D.continuousOn.mono fun p hp => ⟨D.box_subset hp, box_subset_within _ hp⟩

/-- A segment of a coupon above or below the graph. -/
theorem couponMix_notMem (c : Fin Γ.coupons) {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : p.2.2 = q.2.2) (hz : p.2.2 ≠ 0) (s : I) : Γ.coupon c (boxMix p q s) ∈ Γ.supportᶜ := by
  refine Γ.coupon_notMem c (boxMix_mem hp hq s) ?_
  simp only [boxMix, Prod.smul_snd, Prod.snd_add, smul_eq_mul, ← h]
  rwa [← add_mul, sub_add_cancel, one_mul]

/-- A segment of an arc on one side of its middle in height. -/
theorem arcMix_notMem (a : Γ.Arc) (e : Bool) {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : 0 < p.2.2 * q.2.2) (s : I) : Γ.arc a e (boxMix p q s) ∈ Γ.supportᶜ := by
  refine Γ.arc_notMem a e (boxMix_mem hp hq s) fun h₀ => ?_
  simp only [boxMix, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at h₀
  have h₁ := s.2.1
  have h₂ := s.2.2
  have h₃ : (1 - s : ℝ) * p.2.2 ^ 2 + s * (p.2.2 * q.2.2) = 0 := by
    linear_combination p.2.2 * h₀
  have h₄ : (0 : ℝ) < p.2.2 ^ 2 := by
    refine lt_of_le_of_ne (sq_nonneg _) fun e => ?_
    rw [pow_eq_zero_iff two_ne_zero |>.1 e.symm] at h
    simp at h
  rcases h₁.eq_or_lt with e | e
  · rw [← e] at h₃
    linarith
  · nlinarith

/-- A segment beside the middle of an arc. -/
theorem arcSide_notMem (a : Γ.Arc) (e : Bool) {u t z z' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : u ≠ 1 / 2) (ht : t ∈ Icc (0 : ℝ) 1) (h₀ : t = 0 → a ∈ Γ.cut ∧ e = false)
    (h₁ : t = 1 → a ∈ Γ.cut ∧ e = true) (hz : z ∈ Icc (-1 : ℝ) 1) (hz' : z' ∈ Icc (-1 : ℝ) 1)
    (s : I) : Γ.arc a e (boxMix (u, t, z) (u, t, z') s) ∈ Γ.supportᶜ := by
  have h₂ : (boxMix (u, t, z) (u, t, z') s).1 = u := by simp [boxMix, ← add_mul]
  have h₃ : (boxMix (u, t, z) (u, t, z') s).2.1 = t := by simp [boxMix, ← add_mul]
  exact Γ.arc_notMem_beside a e (boxMix_mem ⟨hu, ht, hz⟩ ⟨hu, ht, hz'⟩ s) (by rwa [h₂])
    (by rwa [h₃]) (by rwa [h₃])

/-- The slit of a strand is away from the coupons. -/
theorem slitLevel_eq (r : Γ.Strand) : (Γ.slitLevel r = 0 → r.1.1 ∈ Γ.cut ∧ r.1.2 = false) ∧
    (Γ.slitLevel r = 1 → r.1.1 ∈ Γ.cut ∧ r.1.2 = true) := by
  rw [slitLevel]
  split_ifs with h
  · cases r.1.2 <;> simp [level, h]
  · norm_num

/-- The first input of a coupon. -/
def firstArc (c : Fin Γ.coupons) : Γ.Arc :=
  ⟨c, ⟨0, Γ.size_pos c⟩⟩

theorem firstPort_mem (c : Fin Γ.coupons) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    (portPlace (Γ.size c) 0 0, (0 : ℝ), z) ∈ box :=
  ⟨Ioo_subset_Icc_self (HQFTExterior.portPlace_mem_Ioo (⟨0, Γ.size_pos c⟩ : Fin (Γ.size c))
    ⟨le_rfl, zero_le_one⟩), by norm_num, hz⟩

theorem arc_firstPort (c : Fin Γ.coupons) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    Γ.arc (Γ.firstArc c) false (0, 1, z) = Γ.coupon c (portPlace (Γ.size c) 0 0, 0, z) := by
  obtain ⟨δ, hδ, h⟩ := Γ.arc_start (Γ.firstArc c)
  simpa [firstArc] using h 0 ⟨le_rfl, zero_le_one⟩ z hz 0 (by simpa using hδ)

/-- **The curve from the top of a coupon round the first arc on the left to its base point.** -/
def topCurve (c : Fin Γ.coupons) :
    Path (⟨Γ.corner (.inl (c, true)), Γ.corner_mem _⟩ : ↥Γ.supportᶜ) (Γ.couponBase c) :=
  have hA := Γ.continuousOn_arc (Γ.firstArc c) false
  have hC := Γ.continuousOn_coupon c
  have m₁ : ((0 : ℝ), (1 : ℝ), (-1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have m₂ : ((0 : ℝ), (1 / 2 : ℝ), (-1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have m₃ : ((0 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have m₄ : ((0 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have hb : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ box := poleBox_mem false
  ((Γ.boxSegment hC (poleBox_mem true) (Γ.firstPort_mem c ⟨le_rfl, by norm_num⟩)
      (Γ.couponMix_notMem c (poleBox_mem true) (Γ.firstPort_mem c ⟨le_rfl, by norm_num⟩)
        (by norm_num [poleBox]) (by norm_num [poleBox]))).cast
      (Subtype.ext rfl) (Subtype.ext (Γ.arc_firstPort c ⟨le_rfl, by norm_num⟩))).trans
    (((Γ.boxSegment hA m₁ m₂ (Γ.arcMix_notMem _ _ m₁ m₂ (by norm_num))).trans
      ((Γ.boxSegment hA m₂ m₃ (Γ.arcSide_notMem _ _ ⟨le_rfl, zero_le_one⟩ (by norm_num)
          ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) ⟨le_rfl, by norm_num⟩
          ⟨by norm_num, le_rfl⟩)).trans
        (Γ.boxSegment hA m₃ m₄ (Γ.arcMix_notMem _ _ m₃ m₄ (by norm_num))))).trans
      ((Γ.boxSegment hC (Γ.firstPort_mem c ⟨by norm_num, le_rfl⟩) hb
          (Γ.couponMix_notMem c (Γ.firstPort_mem c ⟨by norm_num, le_rfl⟩) hb rfl
            one_ne_zero)).cast
        (Subtype.ext (Γ.arc_firstPort c ⟨by norm_num, le_rfl⟩)) (Subtype.ext rfl)))

/-- The curve from the right end of a slit to the base point of its strand. -/
def rightCurve (r : Γ.Strand) :
    Path (⟨Γ.corner (.inr (r, true)), Γ.corner_mem _⟩ : ↥Γ.supportᶜ) (Γ.strandBase r) :=
  have hA := Γ.continuousOn_arc r.1.1 r.1.2
  have m₁ : ((1 : ℝ), Γ.slitLevel r, (1 : ℝ)) ∈ box :=
    ⟨by norm_num, Γ.slitLevel_mem r, by norm_num⟩
  have m₂ : ((1 / 2 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  ((Γ.boxSegment hA (Γ.endPlace_mem r true) m₁ (Γ.arcSide_notMem _ _ ⟨zero_le_one, le_rfl⟩
      (by norm_num [endBox]) (Γ.slitLevel_mem r) (Γ.slitLevel_eq r).1 (Γ.slitLevel_eq r).2
      (endBox_mem true).2.2 ⟨by norm_num, le_rfl⟩)).cast
      (Subtype.ext rfl) (Subtype.ext rfl)).trans
    ((Γ.boxSegment hA m₁ m₂ (Γ.arcMix_notMem _ _ m₁ m₂ (by norm_num))).cast
      (Subtype.ext rfl) (Subtype.ext rfl))

/-- The curve from the left end of a slit to the base point of its strand. -/
def leftCurve (r : Γ.Strand) :
    Path (⟨Γ.corner (.inr (r, false)), Γ.corner_mem _⟩ : ↥Γ.supportᶜ) (Γ.strandBase r) :=
  have m₂ : ((1 / 2 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  (Γ.boxSegment (Γ.continuousOn_arc r.1.1 r.1.2) (Γ.endPlace_mem r false) m₂
    (Γ.arcMix_notMem _ _ (Γ.endPlace_mem r false) m₂ (by norm_num [endPlace, endBox]))).cast
    (Subtype.ext rfl) (Subtype.ext rfl)

/-- The base point to which the curve from a corner leads. -/
def cornerBase : Γ.Corner → ↥Γ.supportᶜ :=
  Sum.elim (fun p => Γ.couponBase p.1) fun p => Γ.strandBase p.1

/-- **The curves from the corners to the base points of tracks.** -/
def cornerCurve : ∀ v, Path (⟨Γ.corner v, Γ.corner_mem v⟩ : ↥Γ.supportᶜ) (Γ.cornerBase v)
  | .inl (c, false) => (Path.refl (Γ.couponBase c)).cast (Subtype.ext rfl) rfl
  | .inl (c, true) => Γ.topCurve c
  | .inr (r, false) => Γ.leftCurve r
  | .inr (r, true) => Γ.rightCurve r

/-! ### The paths to the base point -/

namespace Colouring

open CategoryTheory TensorCat

variable {Γ} {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'}
  [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {g : C(↥Γ.supportᶜ, X)}
  (u : Γ.Colouring S φ g)

/-- The track backwards from the base point to which the curve from a corner leads. -/
def cornerTrack : ∀ v, Path (g (Γ.cornerBase v)) x
  | .inl p => (u.couponTrack p.1).symm
  | .inr p => (u.strandTrack p.1).symm

/-- **The path to the base point at a corner.** -/
def cornerPath (v : Γ.Corner) : Path (g ⟨Γ.corner v, Γ.corner_mem v⟩) x :=
  ((Γ.cornerCurve v).map g.continuous).trans (u.cornerTrack v)

open scoped Classical in
/-- Paths to the base point with those along the tracks at the corners. -/
def adapted (η : ∀ q, Path (g q) x) (q : ↥Γ.supportᶜ) : Path (g q) x :=
  if h : ∃ v, Γ.corner v = q then
    (u.cornerPath h.choose).cast (congrArg g (Subtype.ext h.choose_spec.symm)) rfl
  else η q

theorem adapted_corner (η : ∀ q, Path (g q) x) (v : Γ.Corner) (h : Γ.corner v ∈ Γ.supportᶜ) :
    u.adapted η ⟨Γ.corner v, h⟩ = u.cornerPath v := by
  have hex : ∃ v', Γ.corner v' = Γ.corner v := ⟨v, rfl⟩
  rw [adapted, dif_pos hex]
  have key : ∀ v' (e : v' = v) (p : g ⟨Γ.corner v, h⟩ = g ⟨Γ.corner v', Γ.corner_mem v'⟩),
      (u.cornerPath v').cast p rfl = u.cornerPath v := by
    rintro _ rfl p
    rfl
  exact key _ (Γ.corner_injective hex.choose_spec) _

theorem adapted_of_notMem (η : ∀ q, Path (g q) x) {q : ↥Γ.supportᶜ} (h : ∀ v, Γ.corner v ≠ q) :
    u.adapted η q = η q :=
  dif_neg fun ⟨v, hv⟩ => h v hv

end Colouring

end FurtherTheorems.GraphHQFT.CutGraph

end
