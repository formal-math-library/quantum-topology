/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Refinement
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.Erased
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.Rings
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.Sides
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Series.Roof

/-!
# The annuli at an erased coupon

A coupon with one slot is erased.  One annulus of the graph changes: that of the slot into which the
coupon goes, towards the coupon.  The coupon is squeezed into its port.  Then the old annulus there
and the two of the coupon cover the changed one.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.slot`: the slot into which the coupon goes.
* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.annuli`: the changed annulus and the three squeezed
  ones.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.cellFace_erase`: the other triangles do not change.
* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.isSeries`: the three annuli are in place of the
  changed one.
-/

open Set Function
open FieldTheoryResults.SurgeryHQFT (box)
open FieldTheoryResults.CutExterior
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W}

namespace IsErasable

variable {D : Fin Γ.coupons} {e : Bool} (h : Γ.IsErasable D e) {m m' : Fin 4}
  {q q' : stdSimplex ℝ (Fin 3)}

/-- **The slot into which the coupon goes**, in the graph without it. -/
def slot : h.erase.Arc :=
  h.erase.foot h.joined !e

theorem sideArc_slot : h.erase.sideArc h.slot.1 (!e) h.slot.2 = h.joined := by
  cases e
  · exact h.erase.perm.symm_apply_apply _
  · rfl

/-- In the old graph the arc there goes to the coupon. -/
theorem sideArc_keep_slot : Γ.sideArc (Γ.keep D h.slot.1) (!e) h.slot.2 =
    Γ.sideArc D e (Γ.first D).2 := by
  cases e
  · refine Γ.perm.symm_apply_eq.2 ?_
    exact h.restPerm_of_eq (b := h.joined) h.old_joined_false
  · exact h.old_joined_false

/-- In the old graph the strand at the slot is the one at the coupon. -/
theorem legStrand_slot :
    Γ.legStrand (!e) ⟨Γ.keep D h.slot.1, h.slot.2⟩ = Γ.legStrand e (Γ.first D) := by
  have h₁ := h.sideArc_keep_slot
  rw [h.legStrand_first (!e)]
  cases e
  · exact congrArg (Γ.strand · true) h₁
  · exact congrArg (Γ.strand · false) h₁

/-- No other arc there goes to the coupon. -/
theorem eq_slot {c : Fin h.erase.coupons} {j : Fin (h.erase.size c)}
    (hj : h.old (h.erase.sideArc c (!e) j) false = Γ.above D) :
    (⟨c, j⟩ : h.erase.Arc) = h.slot := by
  have : h.erase.sideArc c (!e) j = h.joined :=
    h.keepArc.injective (Subtype.ext (hj.trans h.old_joined_false.symm))
  rw [slot, ← this, h.erase.foot_sideArc]

include h in
theorem sideArc_notMem : Γ.sideArc D e (Γ.first D).2 ∉ Γ.cut := by
  have := h.notMem_cut
  cases e
  exacts [this, this]

include h in
theorem sideArc_ne (b : Bool) : Γ.sideArc D b (Γ.first D).2 ≠ Γ.sideArc D (!b) (Γ.first D).2 := by
  have := h.above_ne
  cases b
  exacts [this.symm, this]

/-! ### The cells -/

/-- The triangles of the slot, towards the coupon. -/
def changed (m : Fin 4) : h.erase.Cell :=
  ⟨h.slot.1, !e, h.slot.2, m⟩

/-- The old triangle in the place of a triangle. -/
def oldCell (x : h.erase.Cell) : Γ.Cell :=
  ⟨Γ.keep D x.1, x.2⟩

/-- The triangles at the coupon: those of the coupon (`o = true`) and those of the slot into which
it goes. -/
def nearCell (o b : Bool) (m : Fin 4) : Γ.Cell :=
  cond o ⟨D, b, (Γ.first D).2, m⟩ (h.oldCell (h.changed m))

theorem notMem_changed {c : Fin h.erase.coupons} {b : Bool} {j : Fin (h.erase.size c)} :
    (⟨c, b, j, m⟩ : h.erase.Cell) ∉ range h.changed ↔
      b = e ∨ (⟨c, j⟩ : h.erase.Arc) ≠ h.slot := by
  rw [← not_iff_not, not_not, not_or, not_not]
  constructor
  · rintro ⟨m', hm⟩
    have hb : (!e) = b := congrArg (fun x : h.erase.Cell => x.2.1) hm
    exact ⟨by cases e <;> simp [← hb],
      congrArg (fun x : h.erase.Cell => (⟨x.1, x.2.2.1⟩ : h.erase.Arc)) hm.symm⟩
  · rintro ⟨hb, hs⟩
    obtain rfl := Bool.eq_not.2 hb
    exact ⟨m, by rw [changed, ← hs]⟩

theorem cell_cases (x : Γ.Cell) : (∃ y ∉ range h.changed, h.oldCell y = x) ∨
    ∃ o b m, (o, b) ≠ (false, !e) ∧ h.nearCell o b m = x := by
  obtain ⟨c, b, j, m⟩ := x
  by_cases hc : c = D
  · subst hc
    have : Subsingleton (Fin (Γ.size c)) := by
      rw [h.size_eq]
      infer_instance
    obtain rfl : j = (Γ.first c).2 := Subsingleton.elim _ _
    exact .inr ⟨true, b, m, by simp, rfl⟩
  obtain ⟨c, rfl⟩ : ∃ c', (Γ.keep D c' : Fin Γ.coupons) = c :=
    ⟨(Γ.keep D).symm ⟨c, hc⟩, by rw [Equiv.apply_symm_apply]⟩
  by_cases hx : (⟨c, b, j, m⟩ : h.erase.Cell) ∈ range h.changed
  · obtain ⟨m, hm⟩ := hx
    exact .inr ⟨false, e, m, by cases e <;> simp, congrArg h.oldCell hm⟩
  · exact .inl ⟨_, hx, rfl⟩

/-! ### The triangles that do not change -/

/-- **The triangles of other slots** are those of the old graph. -/
theorem cellFace_erase {x : h.erase.Cell} (hx : x ∉ range h.changed ∨ ringHeight x.2.2.2 q = 1) :
    h.erase.cellFace x q = Γ.cellFace (h.oldCell x) q := by
  obtain ⟨c, b, j, m⟩ := x
  refine h.sheet_erase c b _ fun i hb hi => ?_
  subst hb
  have hs : (⟨c, i⟩ : h.erase.Arc) = h.slot := h.eq_slot hi
  by_contra! hn
  obtain ⟨rfl, hq⟩ := near_slot _ (hn.trans_le (by norm_num [stripWidth]))
  refine hx.elim (fun hx => ?_) hq.ne
  exact (h.notMem_changed.1 hx).elim (by cases e <;> simp) fun hx => hx hs

/-- The joined arc and the arc beyond the coupon have the same middle. -/
theorem half_joined {p : ℝ × ℝ × ℝ} (hp : p ∈ column) (ht : p.2.1 = 1 / 2) :
    h.erase.half h.joined (!e) p = Γ.half (Γ.sideArc D (!e) (Γ.first D).2) (!e) p := by
  have key : ∀ {f : ℝ → ℝ}, f (1 / 2) = 1 / 2 → lift f p = p := fun hf =>
    Prod.ext rfl (Prod.ext (by rw [lift, ht, hf]) rfl)
  cases e
  · obtain ⟨_, β, -, -, -, -, -, -, -, hβ, H⟩ := h.exists_half_erase_true h.old_joined_false
    exact ((H p hp).2.2 (by rw [ht]; norm_num)).trans (by rw [key hβ]; rfl)
  · obtain ⟨_, β, -, -, -, -, -, -, hβ, -, H⟩ := h.exists_half_erase_false h.old_joined_false
    exact ((H p hp).2.2 (by rw [ht]; norm_num)).trans (by rw [key hβ]; rfl)

/-- **The inner circle of the changed annulus** is that of the annulus of the coupon. -/
theorem cellFace_changed (hq : ringHeight m q = 0) :
    h.erase.cellFace (h.changed m) q = Γ.cellFace (h.nearCell true (!e) m) q := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  have hn := norm_stdFace_sub_eq_iff (hr := h.erase.size_pos h.slot.1) (j := h.slot.2).2 hq
  have ho := stdFace_sub_eq (hr := h.erase.size_pos h.slot.1) (hr' := Γ.size_pos D)
    (j := h.slot.2) (j' := (Γ.first D).2) hq
  refine (h.erase.sheet_of_le _ _ (j := h.slot.2) (hn.trans_le (by norm_num [hw]))).trans ?_
  refine Eq.trans ?_ (Γ.sheet_of_le _ _ (j := (Γ.first D).2) ((congrArg norm ho).symm.trans_le
    (hn.trans_le (by norm_num [hw])))).symm
  show h.erase.half (h.erase.sideArc h.slot.1 (!e) h.slot.2) (!e) _ = _
  rw [← ho, h.sideArc_slot]
  have hp := tubeBox_mem (!e) hn.ge (hn.trans_le (by norm_num [hw]))
  exact h.half_joined ⟨hp.1, trivial, hp.2.2⟩ (by simp [tubeBox, hn])

end IsErasable

/-! ### The points that do not move -/

namespace Squeeze

variable {D : Fin Γ.coupons} (K : Γ.Squeeze D) {e : Bool} (h : Γ.IsErasable D e)

include h

theorem map_half (t : I) (a : Γ.Arc) (i : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ halfBox i) :
    K.map t (Γ.half a i p) = Γ.half a i p := by
  obtain ⟨u, hu, hp', -⟩ := Γ.exists_half_eq a i hp
  rw [hp']
  exact K.map_arc h t a i ⟨hp.1.1, hu, hp.1.2.2⟩

/-- The sheets of other coupons do not move. -/
theorem map_sheet (t : I) {c : Fin Γ.coupons} (hc : c ≠ D) (b : Bool) (z : couponPage (Γ.size c)) :
    K.map t (Γ.sheet c b z) = Γ.sheet c b z := by
  rcases Γ.sheet_cases c b z with ⟨j, hj, hz⟩ | ⟨hj, hz⟩ <;> rw [hz]
  · exact K.map_half h t _ b (tubeBox_mem_halfBox b (z.2.2.2 j) hj.le)
  · exact K.map_coupon t hc
      (pushBox_sheet_mem_couponOuter (Γ.size_pos c) b (narrowed_spec z.2 hj).1).1

/-- The inner circles of the annuli of the coupon do not move. -/
theorem map_cellFace (t : I) (b : Bool) {m : Fin 4} {q : stdSimplex ℝ (Fin 3)}
    (hq : ringHeight m q = 0) : K.map t (Γ.cellFace ⟨D, b, (Γ.first D).2, m⟩ q) =
      Γ.cellFace ⟨D, b, (Γ.first D).2, m⟩ q := by
  have hn := norm_stdFace_sub_eq_iff (hr := Γ.size_pos D) (j := (Γ.first D).2).2 hq
  have hn' := hn.trans_le (show (1 / 20 : ℝ) ≤ 1 / 20 + stripWidth / 2 by norm_num [stripWidth])
  have hs : Γ.cellFace ⟨D, b, (Γ.first D).2, m⟩ q = _ := Γ.sheet_of_le D b hn'
  rw [hs]
  exact K.map_half h t _ b (tubeBox_mem_halfBox b hn.ge hn')

omit h in
/-- The points on one side of the strips stay there. -/
theorem map_mem_side (h : Γ.IsErasable D e) (t : I) {up : Bool} {w : W.W} (hw : w ∈ Γ.side up) :
    K.map t w ∈ Γ.side up := by
  obtain ⟨p, hp, hz, ⟨c, rfl⟩ | ⟨a, i, rfl⟩⟩ := hw
  · by_cases hc : c = D
    · subst hc
      obtain ⟨a, ha, hK⟩ := K.exists_map_eq t p hp
      refine ⟨_, ?_, ?_, .inl ⟨c, hK.symm⟩⟩
      · rw [mem_box_iff] at hp ⊢
        rw [add_sub_cancel_left]
        exact (boxSize_smul_le ha _).trans hp
      · have : (boxMiddle + a • (p - boxMiddle)).2.2 = a * p.2.2 := by simp [boxMiddle]
        rw [this]
        cases up
        exacts [mul_neg_of_pos_of_neg ha.1 hz, mul_pos ha.1 hz]
    · rw [K.map_coupon t hc hp]
      exact ⟨p, hp, hz, .inl ⟨c, rfl⟩⟩
  · rw [K.map_arc h t a i hp]
    exact ⟨p, hp, hz, .inr ⟨a, i, rfl⟩⟩

end Squeeze

/-! ### The four annuli -/

namespace IsErasable

variable {D : Fin Γ.coupons} {e : Bool} (h : Γ.IsErasable D e) (K : Γ.Squeeze D) {m m' : Fin 4}
  {q q' : stdSimplex ℝ (Fin 3)}

/-- **The squeezed triangles** of other slots are those of the graph without the coupon. -/
theorem map_oldCell {x : h.erase.Cell} (hx : x ∉ range h.changed ∨ ringHeight x.2.2.2 q = 1) :
    K.map 1 (Γ.cellFace (h.oldCell x) q) = h.erase.cellFace x q :=
  (K.map_sheet h 1 (Γ.keep D x.1).2 _ _).trans (h.cellFace_erase hx).symm

/-- **The annuli at an erased coupon**: the changed annulus of the graph without the coupon, and
three squeezed annuli of the old graph. -/
def annuli (o b : Bool) (m : Fin 4) : C(stdSimplex ℝ (Fin 3), W.W) :=
  if (o, b) = (false, !e) then h.erase.cellFace (h.changed m)
  else (K.map 1 : C(W.W, W.W)).comp (Γ.cellFace (h.nearCell o b m))

theorem annuli_old (m : Fin 4) : h.annuli K false (!e) m = h.erase.cellFace (h.changed m) :=
  if_pos rfl

theorem annuli_new {o b : Bool} (ho : (o, b) ≠ (false, !e)) (m : Fin 4) :
    h.annuli K o b m = (K.map 1 : C(W.W, W.W)).comp (Γ.cellFace (h.nearCell o b m)) :=
  if_neg ho

/-- The changed annulus has the outer circle of the old one. -/
theorem annuli_outer (hq : ringHeight m q = 1) :
    h.annuli K false (!e) m q = h.annuli K false e m q := by
  rw [annuli_old, annuli_new h K (by cases e <;> simp)]
  exact (h.map_oldCell K (.inr hq)).symm

/-- Its inner circle is that of the annulus of the coupon beyond it. -/
theorem annuli_inner (hq : ringHeight m q = 0) :
    h.annuli K false (!e) m q = h.annuli K true (!e) m q := by
  rw [annuli_old, annuli_new h K (by simp), h.cellFace_changed hq]
  exact (K.map_cellFace h 1 _ hq).symm

theorem cellFace_eq_iff_changed {b : Bool} : Γ.cellFace (h.nearCell true b m) q =
    Γ.cellFace (h.oldCell (h.changed m')) q' ↔
      ring m q = ring m' q' ∧ b = e ∧ ringHeight m q = 0 := by
  have hD := (Γ.keep D h.slot.1).2.symm
  by_cases hb : b = e
  · subst hb
    exact (Γ.cellFace_eq_iff_of_arc hD h.sideArc_keep_slot.symm h.sideArc_notMem).trans (by simp)
  · obtain rfl := Bool.eq_not.2 hb
    exact iff_of_false (Γ.cellFace_ne_of_ne hD) fun h' => hb h'.2.1

/-- **The annuli of the old graph** meet as on the boundary of the solid torus. -/
theorem meetsAs {o b o' b' : Bool} (ho : (o, b) ≠ (false, !e)) (ho' : (o', b') ≠ (false, !e)) :
    MeetsAs (h.annuli K) o b m o' b' m' := by
  intro q q'
  rw [annuli_new h K ho, annuli_new h K ho', wedgeFace_eq_iff]
  refine (K.map 1).injective.eq_iff.trans ?_
  have hf : ∀ {b}, (false, b) ≠ (false, !e) → b = e := fun hb => by
    cases e <;> simpa using hb
  have h₁ : ringHeight m q = 0 → ringHeight m q ≠ 1 := fun h => by rw [h]; norm_num
  cases o <;> cases o'
  · obtain rfl := hf ho
    obtain rfl := hf ho'
    exact (Γ.isRing_cellFace m m' q q').trans (by simp)
  · obtain rfl := hf ho
    refine eq_comm.trans (h.cellFace_eq_iff_changed.trans ?_)
    constructor
    · rintro ⟨hr, rfl, hq⟩
      exact ⟨hr.symm, .inl rfl, .inr ((ring_eq_ring_iff.1 hr).1.symm.trans hq)⟩
    · rintro ⟨hr, hb, hq⟩
      have hq := hq.resolve_left Bool.false_ne_true
      exact ⟨hr.symm, (hb.resolve_right (h₁ hq)).symm, (ring_eq_ring_iff.1 hr).1.symm.trans hq⟩
  · obtain rfl := hf ho'
    refine h.cellFace_eq_iff_changed.trans ?_
    constructor
    · rintro ⟨hr, rfl, hq⟩
      exact ⟨hr, .inl rfl, .inr hq⟩
    · rintro ⟨hr, hb, hq⟩
      have hq := hq.resolve_left Bool.false_ne_true.symm
      exact ⟨hr, hb.resolve_right (h₁ hq), hq⟩
  · by_cases hb : b = b'
    · subst hb
      exact (Γ.isRing_cellFace m m' q q').trans (by simp)
    · obtain rfl := Bool.eq_not.2 (Ne.symm hb)
      exact (Γ.cellFace_eq_iff_of_size h.size_eq (h.sideArc_ne b)).trans (by simp)

/-- The points of the changed annulus are on the squeezed ones. -/
theorem exists_annuli_eq (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) : ∃ o b m' q',
    (o, b) ≠ (false, !e) ∧ h.annuli K o b m' q' = h.annuli K false (!e) m q := by
  by_cases h₀ : ringHeight m q = 0
  · exact ⟨true, !e, m, q, by simp, (h.annuli_inner K h₀).symm⟩
  by_cases h₁ : ringHeight m q = 1
  · exact ⟨false, e, m, q, by cases e <;> simp, (h.annuli_outer K h₁).symm⟩
  rw [annuli_old]
  have hw : h.erase.cellFace (h.changed m) q ∈ h.erase.body ∩ h.erase.exterior :=
    iUnion_range_cellFace.le (mem_iUnion.2 ⟨_, q, rfl⟩)
  rw [← K.image_body h, ← K.image_exterior h, ← image_inter (K.map 1).injective,
    ← iUnion_range_cellFace] at hw
  obtain ⟨w, hw, e'⟩ := hw
  obtain ⟨x, q', rfl⟩ := mem_iUnion.1 hw
  rcases h.cell_cases x with ⟨⟨c, b, j, m'⟩, hx, rfl⟩ | ⟨o, b, m', ho, rfl⟩
  · rcases cellFace_cases ((h.map_oldCell K (.inl hx)).symm.trans e').symm with
      ⟨hs, hb⟩ | ⟨-, hq⟩ | ⟨hq, -⟩
    · rcases h.notMem_changed.1 hx with hx | hx
      · cases e <;> simp [hx] at hb
      · exact absurd hs.symm hx
    · exact absurd hq h₁
    · exact absurd hq h₀
  · exact ⟨o, b, m', q', ho, by rw [annuli_new h K ho, ← e']; rfl⟩

/-- The points of the squeezed annuli are on the changed one. -/
theorem exists_changed_eq {o b : Bool} (ho : (o, b) ≠ (false, !e)) (m : Fin 4)
    (q : stdSimplex ℝ (Fin 3)) :
    ∃ m' q', h.annuli K false (!e) m' q' = h.annuli K o b m q := by
  have hw : h.annuli K o b m q ∈ h.erase.body ∩ h.erase.exterior := by
    rw [annuli_new h K ho, ← K.image_body h, ← K.image_exterior h,
      ← image_inter (K.map 1).injective, ← iUnion_range_cellFace]
    exact mem_image_of_mem _ (mem_iUnion.2 ⟨h.nearCell o b m, q, rfl⟩)
  rw [← iUnion_range_cellFace] at hw
  obtain ⟨x, q', e'⟩ := mem_iUnion.1 hw
  by_cases hx : x ∈ range h.changed
  · obtain ⟨m', rfl⟩ := hx
    exact ⟨m', q', by rw [annuli_old, e']⟩
  have e'' : Γ.cellFace (h.nearCell o b m) q = Γ.cellFace (h.oldCell x) q' := by
    rw [annuli_new h K ho, ← h.map_oldCell K (.inl hx)] at e'
    exact (K.map 1).injective e'.symm
  obtain ⟨c, b', j, m'⟩ := x
  have hD := (Γ.keep D c).2
  have hs : (⟨Γ.keep D h.slot.1, h.slot.2⟩ : Γ.Arc) = ⟨Γ.keep D c, j⟩ → b' ≠ !e := by
    rintro hs rfl
    refine (h.notMem_changed.1 hx).elim (by cases e <;> simp)
      (absurd (h.keepArc.injective (Subtype.ext ?_)))
    exact hs.symm
  cases o
  · obtain rfl : b = e := by cases e <;> simpa using ho
    rcases cellFace_cases e'' with ⟨h', hb⟩ | ⟨-, hq⟩ | ⟨-, hb, h'⟩
    · exact absurd hb.symm (hs h')
    · exact ⟨m, q, h.annuli_outer K hq⟩
    · obtain rfl : b' = b := hb.trans (Bool.not_not b)
      exact absurd (congrArg Sigma.fst ((Γ.foot_sideArc D b' (Γ.first D).2).symm.trans
        ((congrArg (Γ.foot · b') (h.sideArc_keep_slot.symm.trans h')).trans
          (Γ.foot_sideArc _ b' j)))).symm hD
  · rcases cellFace_cases e'' with ⟨h', -⟩ | ⟨h', -⟩ | ⟨hq, hb, h'⟩
    · exact absurd (congrArg Sigma.fst h').symm hD
    · exact absurd h'.symm hD
    · subst hb
      by_cases hb : b = e
      · subst hb
        exact absurd rfl (hs ((Γ.foot_sideArc _ (!b) h.slot.2).symm.trans
          ((congrArg (Γ.foot · !b) (h.sideArc_keep_slot.trans h')).trans
            (Γ.foot_sideArc _ (!b) j))))
      · obtain rfl := Bool.eq_not.2 hb
        exact ⟨m, q, h.annuli_inner K hq⟩

/-- **Three squeezed annuli in place of the changed one.** -/
theorem isSeries : IsSeries (!e) (h.annuli K) where
  meets _ _ _ _ _ _ ho ho' := h.meetsAs K ho ho'
  isRing m m' q q' := by
    rw [annuli_old, annuli_old]
    exact h.erase.isRing_cellFace m m' q q'
  border m q o b m' q' ho hq := by
    rcases hq with hq | hq
    · rw [h.annuli_inner K hq]
      refine (h.meetsAs K (by simp) ho q q').trans ?_
      rw [wedgeFace_eq_iff, wedgeFace_eq_iff]
      simp [hq]
    · rw [h.annuli_outer K hq]
      refine (h.meetsAs K (by cases e <;> simp) ho q q').trans ?_
      rw [wedgeFace_eq_iff, wedgeFace_eq_iff]
      simp [hq]
  cover w := by
    constructor
    · rintro ⟨m, q, rfl⟩
      obtain ⟨o, b, m', q', ho, h'⟩ := h.exists_annuli_eq K m q
      exact ⟨o, b, m', q', ho, h'⟩
    · rintro ⟨o, b, m, q, ho, rfl⟩
      exact h.exists_changed_eq K ho m q
  apart o b m q m' q' ho hq hq' e' := by
    rw [annuli_new h K ho, annuli_old] at e'
    refine Γ.disjoint_side.le_bot ⟨?_, h.side_erase_subset false
      (h.erase.cellFace_mem_side_false (x := h.changed m') hq')⟩
    rw [← e']
    exact K.map_mem_side h 1 (Γ.cellFace_mem_side_true (by cases o <;> exact hq))

end IsErasable

end FurtherTheorems.GraphHQFT.CutGraph

end
