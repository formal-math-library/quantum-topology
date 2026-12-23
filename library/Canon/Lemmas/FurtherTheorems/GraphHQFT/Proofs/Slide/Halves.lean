/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.Corner
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Slide.Heights
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Slide.Piece

/-!
# Other halves of the arcs of a cut graph

The arcs of a cut graph are run through in another way: on the same lines, with the same ends.  So
the middles of uncut arcs may be at other places.  The tubes round the arcs move from the old halves
to the new ones, and everything else on the boundary of the exterior stays where it is.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.Halves`: other halves of the arcs.
* `FurtherTheorems.GraphHQFT.CutGraph.Halves.motion`: the motion of the boundary of the exterior.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.Halves.motion_half`: it ends in the new halves.
-/

open Function Set
open HQFTExterior (arcOuter)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

/-- **Other halves of the arcs** of a cut graph, on the same lines.  They start at the same places
of coupons and, if the arc is cut, end in the same tiles. -/
structure Halves where
  /-- The half of an arc next to its start, `t ≥ 1 / 2`, or next to its end, `t ≤ 1 / 2`. -/
  half : Γ.Arc → Bool → ℝ × ℝ × ℝ → W.W
  continuousOn : ∀ a e, ContinuousOn (half a e) (halfBox e)
  exists_eq : ∀ a e, ∀ p ∈ halfBox e, ∃ t ∈ Icc (0 : ℝ) 1, half a e p = Γ.arc a e (p.1, t, p.2.2)
  foot_eq : ∀ a e, ∀ p ∈ halfBox e, p.2.1 = cond e 0 1 → half a e p = Γ.arc a e p
  tile_eq : ∀ a ∈ Γ.cut, ∀ e, ∀ p ∈ halfBox e, p.2.1 = 1 / 2 →
    half a e p = Γ.tile a e (p.1, p.2.2)
  half_eq_iff : ∀ a {e e' p p'}, p ∈ halfBox e → p' ∈ halfBox e' →
    (half a e p = half a e' p' ↔ p = p' ∧ (e = e' ∨ a ∉ Γ.cut))

/-- The points of the long sides of the arcs. -/
abbrev Tube : Type :=
  Γ.Strand × arcOuter

namespace Halves

variable {Γ} (H : Γ.Halves)

open scoped Classical in
/-- The box of a strand, put together of the new halves. -/
def thick (r : Γ.Strand) (p : ℝ × ℝ × ℝ) : W.W :=
  if r.1.1 ∈ Γ.cut then H.half r.1.1 r.1.2 (p.1, cond r.1.2 (p.2.1 / 2) ((p.2.1 + 1) / 2), p.2.2)
  else if p.2.1 ≤ 1 / 2 then H.half r.1.1 true p else H.half r.1.1 false p

theorem thick_of_mem {r : Γ.Strand} (h : r.1.1 ∈ Γ.cut) (p : ℝ × ℝ × ℝ) : H.thick r p =
    H.half r.1.1 r.1.2 (p.1, cond r.1.2 (p.2.1 / 2) ((p.2.1 + 1) / 2), p.2.2) :=
  if_pos h

theorem halfBox_union : halfBox true ∪ halfBox false = box := by
  ext p
  constructor
  · rintro (h | h) <;> exact h.1
  · exact fun h => (le_total p.2.1 (1 / 2)).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩

theorem isClosed_halfBox (e : Bool) : IsClosed (halfBox e) := by
  refine (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc) : IsClosed box).inter ?_
  cases e
  · exact isClosed_le (f := fun _ : ℝ × ℝ × ℝ => (1 / 2 : ℝ)) continuous_const (by fun_prop)
  · exact isClosed_le (f := fun p : ℝ × ℝ × ℝ => p.2.1) (by fun_prop) continuous_const

/-- On an uncut arc the box consists of the new halves. -/
theorem thick_of_notMem {r : Γ.Strand} (h : r.1.1 ∉ Γ.cut) {e : Bool} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ halfBox e) : H.thick r p = H.half r.1.1 e p := by
  rw [thick, if_neg h]
  split_ifs with hp'
  · exact (H.half_eq_iff _ (e := true) ⟨hp.1, hp'⟩ hp).2 ⟨rfl, .inr h⟩
  · exact (H.half_eq_iff _ (e := false) ⟨hp.1, (not_le.1 hp').le⟩ hp).2 ⟨rfl, .inr h⟩

/-- The place in a half of a point of a box of a cut arc. -/
theorem mem_halfBox (e : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    (p.1, cond e (p.2.1 / 2) ((p.2.1 + 1) / 2), p.2.2) ∈ halfBox e := by
  obtain ⟨h₁, ⟨h₂, h₃⟩, h₄⟩ := hp
  cases e
  · exact ⟨⟨h₁, ⟨show 0 ≤ (p.2.1 + 1) / 2 by linarith, show (p.2.1 + 1) / 2 ≤ 1 by linarith⟩, h₄⟩,
      show 1 / 2 ≤ (p.2.1 + 1) / 2 by linarith⟩
  · exact ⟨⟨h₁, ⟨show 0 ≤ p.2.1 / 2 by linarith, show p.2.1 / 2 ≤ 1 by linarith⟩, h₄⟩,
      show p.2.1 / 2 ≤ 1 / 2 by linarith⟩

theorem continuousOn_thick (r : Γ.Strand) : ContinuousOn (H.thick r) box := by
  by_cases h : r.1.1 ∈ Γ.cut
  · refine ContinuousOn.congr (f := fun p : ℝ × ℝ × ℝ => H.half r.1.1 r.1.2
      (p.1, cond r.1.2 (p.2.1 / 2) ((p.2.1 + 1) / 2), p.2.2)) ?_ fun p _ => H.thick_of_mem h p
    refine (H.continuousOn _ _).comp (Continuous.continuousOn ?_) fun p hp => mem_halfBox _ hp
    cases r.1.2 <;> simp only [cond] <;> fun_prop
  · rw [← halfBox_union]
    exact ((H.continuousOn r.1.1 true).congr fun p hp => H.thick_of_notMem h hp).union_of_isClosed
      ((H.continuousOn r.1.1 false).congr fun p hp => H.thick_of_notMem h hp)
      (isClosed_halfBox _) (isClosed_halfBox _)

theorem injOn_thick (r : Γ.Strand) : InjOn (H.thick r) box := by
  intro p hp p' hp' e
  by_cases h : r.1.1 ∈ Γ.cut
  · rw [H.thick_of_mem h, H.thick_of_mem h,
      H.half_eq_iff _ (mem_halfBox _ hp) (mem_halfBox _ hp')] at e
    have e := e.1
    simp only [Prod.mk.injEq] at e
    refine Prod.ext e.1 (Prod.ext ?_ e.2.2)
    have := e.2.1
    revert this
    cases r.1.2 <;> intro this <;> simp only [cond_true, cond_false] at this <;> linarith
  · rw [← halfBox_union] at hp hp'
    rcases hp with hp | hp <;> rcases hp' with hp' | hp' <;>
      rw [H.thick_of_notMem h hp, H.thick_of_notMem h hp', H.half_eq_iff _ hp hp'] at e <;>
      exact e.1

theorem arc_eq_thick {r : Γ.Strand} (h : r.1.1 ∉ Γ.cut) (e : Bool) :
    Γ.arc r.1.1 e = Γ.thick r := by
  have := Γ.arc_eq r.1.1 h
  unfold CutGraph.thick
  cases e <;> cases r.1.2 <;> simp [this]

theorem exists_thick_eq (r : Γ.Strand) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    ∃ t ∈ Icc (0 : ℝ) 1, H.thick r p = Γ.thick r (p.1, t, p.2.2) := by
  by_cases h : r.1.1 ∈ Γ.cut
  · rw [H.thick_of_mem h]
    exact H.exists_eq _ _ _ (mem_halfBox _ hp)
  · rw [← halfBox_union] at hp
    rcases hp with hp | hp <;> rw [H.thick_of_notMem h hp] <;>
      simpa only [arc_eq_thick h] using H.exists_eq r.1.1 _ p hp

/-- The box of a strand has the same ends. -/
theorem thick_eq_of_end (r : Γ.Strand) {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h : p.2.1 = 0 ∨ p.2.1 = 1) : H.thick r p = Γ.thick r p := by
  obtain ⟨s, t, z⟩ := p
  by_cases hr : r.1.1 ∈ Γ.cut
  · have hm := mem_halfBox r.1.2 hp
    rw [H.thick_of_mem hr]
    have key : ∀ e, (s, cond e (t / 2) ((t + 1) / 2), z) ∈ halfBox e →
        H.half r.1.1 e (s, cond e (t / 2) ((t + 1) / 2), z) = Γ.arc r.1.1 e (s, t, z) := by
      have h₁ : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
      have h₂ : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
      have h₃ : (0 : ℝ) / 2 = 0 := zero_div 2
      rintro (_ | _) hm <;> rcases h with rfl | rfl <;>
        simp only [cond_true, cond_false, h₁, h₂, h₃] at hm ⊢
      exacts [H.tile_eq _ hr false _ hm rfl, H.foot_eq _ false _ hm rfl, H.foot_eq _ true _ hm rfl,
        H.tile_eq _ hr true _ hm rfl]
    exact key _ hm
  · rcases h with rfl | rfl
    · have hm : (s, (0 : ℝ), z) ∈ halfBox true := ⟨hp, by norm_num⟩
      rw [H.thick_of_notMem hr hm, H.foot_eq _ _ _ hm rfl, arc_eq_thick hr]
    · have hm : (s, (1 : ℝ), z) ∈ halfBox false := ⟨hp, by norm_num⟩
      rw [H.thick_of_notMem hr hm, H.foot_eq _ _ _ hm rfl, arc_eq_thick hr]

theorem exists_height (r : Γ.Strand) : ∃ θ : C(arcOuter, I),
    (∀ p : arcOuter, H.thick r p = Γ.thick r (atHeight p (θ p))) ∧ (∀ p, θ (atHeight p 0) = 0) ∧
      (∀ p, θ (atHeight p 1) = 1) ∧ ∀ p, StrictMono fun t => θ (atHeight p t) :=
  exists_heights (Γ.continuousOn_arc r.1.1 r.1.2) (Γ.injOn_arc r.1.1 r.1.2) (H.continuousOn_thick r)
    (H.injOn_thick r) (fun _ => H.exists_thick_eq r) fun _ => H.thick_eq_of_end r

/-- The heights of the new halves in the box of a strand. -/
def height (r : Γ.Strand) : C(arcOuter, I) :=
  (H.exists_height r).choose

theorem thick_eq (r : Γ.Strand) (p : arcOuter) :
    H.thick r p = Γ.thick r (atHeight p (H.height r p)) :=
  (H.exists_height r).choose_spec.1 p

theorem height_eq_of_end (r : Γ.Strand) {p : arcOuter} (h : p.1.2.1 = 0 ∨ p.1.2.1 = 1) :
    H.height r p = outerHeight p := by
  obtain ⟨-, h₀, h₁, -⟩ := (H.exists_height r).choose_spec
  rcases h with h | h
  · have h : outerHeight p = 0 := Subtype.ext h
    rw [h, ← atHeight_outerHeight p, h]
    exact h₀ p
  · have h : outerHeight p = 1 := Subtype.ext h
    rw [h, ← atHeight_outerHeight p, h]
    exact h₁ p

/-- The motion of the long sides of the strands. -/
def tubeMotion : C(I × Γ.Tube, Γ.Tube) where
  toFun z := (z.2.1, lineMotion (H.height z.2.1) (z.1, z.2.2))
  continuous_toFun := by
    have : Continuous fun z : Γ.Strand × (I × arcOuter) => (z.1, lineMotion (H.height z.1) z.2) :=
      continuous_prod_of_discrete_left.2 fun r =>
        continuous_const.prodMk (lineMotion (H.height r)).continuous
    exact this.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

theorem bijective_tubeMotion (l : I) : Bijective fun k => H.tubeMotion (l, k) := by
  have h : ∀ r, Bijective fun p => lineMotion (H.height r) (l, p) := fun r =>
    bijective_lineMotion (H.exists_height r).choose_spec.2.1 (H.exists_height r).choose_spec.2.2.1
      (H.exists_height r).choose_spec.2.2.2 l
  constructor
  · rintro ⟨r, p⟩ ⟨r', p'⟩ e
    obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
    exact Prod.ext rfl ((h r).1 e)
  · rintro ⟨r, p⟩
    obtain ⟨p', e⟩ := (h r).2 p
    exact ⟨(r, p'), Prod.ext rfl e⟩

end Halves

/-- Points of the boxes of strands are different. -/
theorem thick_injective {r r' : Γ.Strand} {p p' : ℝ × ℝ × ℝ} (hp : p ∈ box) (hp' : p' ∈ box)
    (h : Γ.thick r p = Γ.thick r' p') : r = r' ∧ p = p' := by
  obtain ⟨⟨a, e⟩, he⟩ := r
  obtain ⟨⟨a', e'⟩, he'⟩ := r'
  obtain rfl : a = a' := by_contra fun hne =>
    (Γ.arc_disjoint a a' e e' hne).ne_of_mem (mem_image_of_mem _ hp) (mem_image_of_mem _ hp') h
  have hd := Γ.cut_disjoint a
  cases e <;> cases e'
  · exact ⟨rfl, Γ.injOn_arc a false hp hp' h⟩
  · exact absurd h ((hd (he' rfl)).ne_of_mem (mem_image_of_mem _ hp) (mem_image_of_mem _ hp'))
  · exact absurd h.symm ((hd (he rfl)).ne_of_mem (mem_image_of_mem _ hp') (mem_image_of_mem _ hp))
  · exact ⟨rfl, Γ.injOn_arc a true hp hp' h⟩

/-- The coupons and the boundary of the manifold meet the box of a strand at its ends. -/
theorem end_of_thick_mem {r : Γ.Strand} {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h : Γ.thick r p ∈ (⋃ c, Γ.coupon c '' box) ∪ (𝓡∂ (2 + 1)).boundary W.W) :
    p.2.1 = 0 ∨ p.2.1 = 1 := by
  rcases h with h | h
  · obtain ⟨c, q, hq, h⟩ := mem_iUnion.1 h
    exact (Γ.arc_coupon _ _ c p hp q hq h.symm).symm.imp And.left And.left
  · obtain ⟨D⟩ := nonempty_thickChart (Γ.isThick_arc r.1.1 r.1.2)
    obtain ⟨i, -, hi⟩ := (D.mem_boundary p ⟨D.box_subset hp, box_subset_within _ hp⟩).1 h
    cases i
    exacts [.inl hi, .inr hi]

section Tube

variable {Γ} {B : Set W.W} (hB : ∀ r, ∀ p ∈ arcOuter, Γ.thick r p ∈ B)

/-- The long sides of the strands in a part of the manifold. -/
def tube : C(Γ.Tube, B) :=
  ⟨fun k => ⟨Γ.thick k.1 k.2, hB k.1 k.2 k.2.2⟩, (continuous_prod_of_discrete_left.2 fun r =>
    (Γ.continuousOn_arc r.1.1 r.1.2).comp_continuous continuous_subtype_val
      fun p => p.2.1).subtype_mk _⟩

theorem injective_tube : Injective (tube hB) := fun k k' h => by
  obtain ⟨h₁, h₂⟩ := Γ.thick_injective k.2.2.1 k'.2.2.1 (congrArg Subtype.val h)
  exact Prod.ext h₁ (Subtype.ext h₂)

namespace Halves

variable (H : Γ.Halves) (hB' : B ⊆ (⋃ r, Γ.thick r '' arcOuter) ∪
  ((⋃ c, Γ.coupon c '' box) ∪ (𝓡∂ (2 + 1)).boundary W.W))

include hB' in
/-- The rest is on the coupons and on the boundary of the manifold. -/
theorem mem_of_mem_closure {y : B} (h : y ∈ closure (range (tube hB))ᶜ) :
    (y : W.W) ∈ (⋃ c, Γ.coupon c '' box) ∪ (𝓡∂ (2 + 1)).boundary W.W := by
  have hc : IsClosed ((⋃ c, Γ.coupon c '' box) ∪ (𝓡∂ (2 + 1)).boundary W.W) :=
    (isClosed_iUnion_of_finite fun c => ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
      IsCompact box).image_of_continuousOn (Γ.continuousOn_coupon c)).isClosed).union
        ((𝓡∂ (2 + 1)).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0))
  refine closure_minimal (fun y hy => ?_) (hc.preimage continuous_subtype_val) h
  refine (hB' y.2).resolve_left fun h => hy ?_
  obtain ⟨r, p, hp, h⟩ := mem_iUnion.1 h
  exact ⟨(r, ⟨p, hp⟩), Subtype.ext h⟩

include hB' in
theorem tubeMotion_eq_self (k : Γ.Tube) (h : tube hB k ∈ closure (range (tube hB))ᶜ) (l : I) :
    H.tubeMotion (l, k) = k :=
  Prod.ext rfl (lineMotion_eq_self _ l (H.height_eq_of_end k.1
    (Γ.end_of_thick_mem k.2.2.1 (mem_of_mem_closure hB hB' h))))

/-- **The motion to other halves of the arcs.** -/
def motion : C(I × B, B) :=
  pieceMotion (injective_tube hB) H.tubeMotion (H.tubeMotion_eq_self hB hB')

theorem motion_zero (y : B) : H.motion hB hB' (0, y) = y := by
  by_cases h : y ∈ range (tube hB)
  · obtain ⟨k, rfl⟩ := h
    exact (pieceMotion_apply _ _ _ 0 k).trans (congrArg _ (Prod.ext rfl (lineMotion_zero _ k.2)))
  · exact pieceMotion_of_notMem _ _ _ 0 h

theorem bijective_motion (l : I) : Bijective fun y => H.motion hB hB' (l, y) :=
  bijective_pieceMotion _ _ _ (H.bijective_tubeMotion l)

/-- A point of the long sides of a strand moves on its line. -/
theorem motion_thick (l : I) (r : Γ.Strand) (p : arcOuter) :
    (H.motion hB hB' (l, tube hB (r, p)) : W.W) =
      Γ.thick r (atHeight p (mixHeight l (outerHeight p) (H.height r p))) :=
  congrArg Subtype.val (pieceMotion_apply _ _ _ l (r, p))

/-- Points of coupons and of the boundary of the manifold do not move. -/
theorem motion_eq_self (l : I) {y : B}
    (h : (y : W.W) ∈ (⋃ c, Γ.coupon c '' box) ∪ (𝓡∂ (2 + 1)).boundary W.W) :
    H.motion hB hB' (l, y) = y := by
  by_cases hy : y ∈ range (tube hB)
  · obtain ⟨k, rfl⟩ := hy
    exact (pieceMotion_apply _ _ _ l k).trans (congrArg _ (Prod.ext rfl
      (lineMotion_eq_self _ l (H.height_eq_of_end k.1 (Γ.end_of_thick_mem k.2.2.1 h)))))
  · exact pieceMotion_of_notMem _ _ _ l hy

/-- The new half of an arc in the box of its strand. -/
theorem exists_thick_eq_half (a : Γ.Arc) (e : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ halfBox e)
    (hp' : p ∈ arcOuter) : ∃ q ∈ arcOuter, Γ.half a e p = Γ.thick (Γ.strand a e) q ∧
      H.half a e p = H.thick (Γ.strand a e) q := by
  obtain ⟨t, ht, h₁, h₂, h₃⟩ := Γ.exists_half_eq a e hp
  refine ⟨(p.1, t, p.2.2), ⟨⟨hp.1.1, ht, hp.1.2.2⟩, hp'.2⟩, by rw [h₁, Γ.thick_strand], ?_⟩
  by_cases ha : a ∈ Γ.cut
  · have hr : Γ.strand a e = ⟨(a, e), fun _ => ha⟩ := dif_pos ha
    rw [hr, H.thick_of_mem ha]
    refine congrArg (H.half a e) (Prod.ext rfl (Prod.ext ?_ rfl))
    have := h₂ ha
    cases e <;> simp only [cond_true, cond_false] at this ⊢ <;> linarith
  · have hr : (Γ.strand a e).1.1 = a := congrArg (fun r : Γ.Strand => r.1.1) (dif_neg ha)
    have e' : ((p.1, t, p.2.2) : ℝ × ℝ × ℝ) = p := Prod.ext rfl (Prod.ext (h₃ ha) rfl)
    rw [e', H.thick_of_notMem (by rwa [hr]) hp, hr]

/-- **The motion ends in the new halves.** -/
theorem motion_half (a : Γ.Arc) (e : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ halfBox e)
    (hp' : p ∈ arcOuter) {y : B} (hy : (y : W.W) = Γ.half a e p) :
    (H.motion hB hB' (1, y) : W.W) = H.half a e p := by
  obtain ⟨q, hq, h₁, h₂⟩ := H.exists_thick_eq_half a e hp hp'
  obtain rfl : y = tube hB (Γ.strand a e, ⟨q, hq⟩) := Subtype.ext (hy.trans h₁)
  rw [motion_thick, h₂, H.thick_eq _ ⟨q, hq⟩]
  exact congrArg (Γ.thick _) (congrArg Subtype.val (lineMotion_one _ _))

end Halves

end Tube

end FurtherTheorems.GraphHQFT.CutGraph

end
