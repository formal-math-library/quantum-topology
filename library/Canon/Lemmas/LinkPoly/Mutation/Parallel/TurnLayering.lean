/-
Strands and layerings under turns of the disc of a marked code.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Turn
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Turning
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Count
import Canon.Lemmas.LinkPoly.Mutation.Parallel.TurnCheck

/-!
# Strands and layerings under turns of the disc

A turning carries the arcs inside to arcs and the closed strands to closed strands, and a
layering to a layering, with the ranks subtracted from a bound if over and under are exchanged.
The three turns of a disc with eight marked points are a rotation and two half turns about axes in
the plane, each followed by the reversal of the strands if it exchanges the entering and the
leaving points.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.turnBy`: the turns of eight marked points, with
  `LinkPoly.Mutation.MarkedCode.turnByTurning`.
* `LinkPoly.Mutation.MarkedCode.Turning.rankImage`: the ranks of the turned strands.

## Main statements

* `LinkPoly.Mutation.MarkedCode.Turning.isLayering`: layerings go to layerings.
* `LinkPoly.Mutation.MarkedCode.exists_isLayering_turnBy`: layerings of turned codes.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

namespace MarkedCode

variable {N : ℕ} [NeZero N]

/-! ### The three operations -/

/-- A rotation is a turning. -/
def rotateTurning (T : MarkedCode N) (k : ZMod N) :
    Turning T (T.rotate k) false false (fun p => p + k) where
  cross := Equiv.refl _
  shift _ := 0
  cross_mark _ := rfl
  shift_mark _ := rfl
  edge_eq d := by simp [turnPlace]
  inner_eq _ _ := rfl
  isOver_eq d := by simp [turnPlace]
  out_eq d := by simp [turnPlace]
  loops_eq := rfl

/-- Turning over is a turning. -/
def turnOverTurning (T : MarkedCode N) : Turning T T.turnOver true false Neg.neg where
  cross := Equiv.refl _
  shift _ := 0
  cross_mark _ := rfl
  shift_mark _ := rfl
  edge_eq d := by simp [turnPlace, turnEdge, turnDart]
  inner_eq _ _ := rfl
  isOver_eq d := by
    simp only [turnPlace, Equiv.refl_apply, if_true, add_zero, turnDart, neg_neg, Prod.mk.eta,
      Bool.true_and]
    rfl
  out_eq d := by
    simp only [turnPlace, Equiv.refl_apply, if_true, add_zero, turnDart, neg_neg, Prod.mk.eta]
    by_cases hn : T.region d = none <;> simp [hn]
  loops_eq := rfl

/-- The reversal is a turning. -/
def reverseTurning (T : MarkedCode N) : Turning T T.reverse false true id where
  cross := Equiv.refl _
  shift _ := 0
  cross_mark _ := rfl
  shift_mark _ := rfl
  edge_eq d := by simp [turnPlace]
  inner_eq _ _ := rfl
  isOver_eq d := by simp [turnPlace]
  out_eq d := by
    simp only [turnPlace, Equiv.refl_apply, Bool.false_eq_true, if_false, add_zero, Prod.mk.eta]
    by_cases hn : T.region d = none <;> simp [hn]
  loops_eq := rfl

namespace Turning

/-! ### Strands -/

variable {T T' : MarkedCode N} {m v : Bool} {π : ZMod N → ZMod N} (h : Turning T T' m v π)
  {α : Type*}

/-- A strand function of the code gives one of the image. -/
theorem isStrandFun_comp_symm {f : T.code.Dart → α} (hf : T.IsStrandFun f) :
    T'.IsStrandFun (f ∘ h.dart.symm) where
  edge d hd := by
    obtain ⟨x, rfl⟩ := h.dart.surjective d
    rw [h.region_dart] at hd
    simp only [Function.comp_apply, h.edge_dart, Equiv.symm_apply_apply]
    exact hf.edge x hd
  opp d hd := by
    obtain ⟨x, rfl⟩ := h.dart.surjective d
    simp only [Function.comp_apply, h.opp_dart, Equiv.symm_apply_apply]
    exact hf.opp x ((h.onSide_cross true x.1).1 hd)

/-- Strands of the code go to strands of the image. -/
theorem componentOf_dart_iff (d e : T.code.Dart) :
    T'.code.componentOf (h.dart d) = T'.code.componentOf (h.dart e) ↔
      T.code.componentOf d = T.code.componentOf e := by
  constructor
  · intro hde
    have := T'.code.eq_of_componentOf_eq (fun x => T.code.componentOf (h.dart.symm x))
      (fun x => ?_) (fun x => ?_) hde
    · simpa using this
    all_goals obtain ⟨y, rfl⟩ := h.dart.surjective x
    · simp only [h.edge_dart, Equiv.symm_apply_apply, T.code.componentOf_edge]
    · simp only [h.opp_dart, Equiv.symm_apply_apply, T.code.componentOf_opp]
  · intro hde
    refine T.code.eq_of_componentOf_eq (fun x => T'.code.componentOf (h.dart x))
      (fun x => ?_) (fun x => ?_) hde
    · simp only [← h.edge_dart, T'.code.componentOf_edge]
    · simp only [← h.opp_dart, T'.code.componentOf_opp]

/-- The arcs go to arcs. -/
theorem onArc_dart (d : T.code.Dart) : T'.OnArc (h.dart d) ↔ T.OnArc d := by
  constructor
  · rintro ⟨p, hp⟩
    rw [← h.dart_mark_zero, h.componentOf_dart_iff] at hp
    exact ⟨π p, hp⟩
  · rintro ⟨q, hq⟩
    obtain ⟨p, rfl⟩ := h.surjective_map q
    exact ⟨p, by rw [← h.dart_mark_zero, h.componentOf_dart_iff]; exact hq⟩

include h in
/-- The closed strands go to closed strands. -/
theorem mem_freeDarts_dart (d : T.code.Dart) : h.dart d ∈ T'.freeDarts ↔ d ∈ T.freeDarts := by
  simp only [freeDarts, Finset.mem_filter, Finset.mem_univ, true_and, h.region_dart, h.onArc_dart]

include h in
/-- Turnings keep the number of closed strands. -/
theorem freeCount_eq : T'.freeCount = T.freeCount := by
  have e : T'.freeDarts = T.freeDarts.image h.dart := by
    ext d
    obtain ⟨x, rfl⟩ := h.dart.surjective d
    rw [Finset.mem_image, h.mem_freeDarts_dart]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, he⟩ => h.dart.injective he ▸ hy⟩
  rw [freeCount, freeCount, h.loops_eq, e, Finset.image_image]
  congr 1
  exact card_image_eq_card_image _ _ fun x _ y _ => h.componentOf_dart_iff x y

/-! ### Layerings -/

/-- The ranks of the turned strands: `M - r` if over and under are exchanged, else `r`. -/
def rankImage (M : ℕ) (r : T.code.Dart → ℕ) (d : T'.code.Dart) : ℕ :=
  if m then M - r (h.dart.symm d) else r (h.dart.symm d)

/-- The ranks of the turned strands at the marked crossings. -/
theorem markRank_rankImage (M : ℕ) (r : T.code.Dart → ℕ) (p : ZMod N) :
    T'.markRank (h.rankImage M r) p =
      if m then M - T.markRank r (π p) else T.markRank r (π p) := by
  simp only [markRank, rankImage, ← h.dart_mark_zero, Equiv.symm_apply_apply]

/-- The dart after the image of a dart around its crossing. -/
theorem rot_dart (d : T.code.Dart) :
    T'.code.rot (h.dart d) = h.dart (d.1, if m then d.2 - 1 else d.2 + 1) := by
  refine Prod.ext rfl ?_
  show turnPlace m d.2 + h.shift d.1 + 1 = turnPlace m _ + h.shift d.1
  cases m <;> simp [turnPlace] <;> ring

/-- **Turnings carry layerings to layerings.** -/
theorem isLayering {r : T.code.Dart → ℕ} (hr : T.IsLayering r) {M : ℕ}
    (hM : m = true → ∀ p, T.markRank r p ≤ M) : T'.IsLayering (h.rankImage M r) where
  toIsStrandFun := h.isStrandFun_comp_symm
    (f := fun x => if m then M - r x else r x)
    ⟨fun d hd => by simp only [hr.edge d hd], fun d hd => by simp only [hr.opp d hd]⟩
  le_of_over d hd ho := by
    obtain ⟨x, rfl⟩ := h.dart.surjective d
    obtain ⟨c, i⟩ := x
    have hc := (h.onSide_cross true c).1 hd
    have ho' : (T.code.isOver (c, i) != (m && decide (¬ T.IsMarked c))) = true :=
      (h.isOver_eq (c, i)).symm.trans ho
    simp only [rankImage, h.rot_dart, Equiv.symm_apply_apply]
    cases m
    · simp only [Bool.false_eq_true, if_false]
      exact hr.le_of_over (c, i) hc (by simpa using ho')
    · simp only [if_true]
      have := hr.le_of_over (c, i - 1) hc (by
        rw [T.code.isOver_sub_one]
        simpa [hc.1] using ho')
      simp only [PD.rot, sub_add_cancel] at this
      exact Nat.sub_le_sub_left this M
  injOn p p' hp hp' e := by
    have e' : T.markRank r (π p) = T.markRank r (π p') := by
      have := (h.markRank_rankImage M r p).symm.trans (e.trans (h.markRank_rankImage M r p'))
      cases m
      · simpa using this
      · simp only [if_true] at this
        have := hM rfl (π p)
        have := hM rfl (π p')
        omega
    refine h.injective_map ?_
    have d1 := h.dir_eq p
    have d2 := h.dir_eq p'
    rw [hp] at d1
    rw [hp'] at d2
    cases v
    · exact hr.injOn _ _ (by simpa using d1.symm) (by simpa using d2.symm) e'
    · exact hr.injOn_leaving (by simpa using d1.symm) (by simpa using d2.symm) e'

end Turning

/-! ### The turns of eight marked points -/

/-- The disc with eight marked points turned by `t`, with the strands reversed afterwards if
`v`. -/
def turnBy (T : MarkedCode 8) (t : Fin 3) (v : Bool) : MarkedCode 8 :=
  let T' : MarkedCode 8 :=
    if t = 0 then T.rotate 4 else if t = 1 then T.turnOver.rotate 5 else T.turnOver.rotate 1
  if v then T'.reverse else T'

/-- The turn of the eight marked points as a turning. -/
def turnByTurning (T : MarkedCode 8) :
    ∀ (t : Fin 3) (v : Bool), Turning T (T.turnBy t v) (decide (t ≠ 0)) v (turnPoint t)
  | 0, false => (T.rotateTurning 4).copy rfl rfl rfl
  | 0, true => ((T.rotateTurning 4).trans (reverseTurning _)).copy rfl rfl rfl
  | 1, false => (T.turnOverTurning.trans (rotateTurning _ 5)).copy rfl rfl
      (funext (by decide))
  | 1, true => ((T.turnOverTurning.trans (rotateTurning _ 5)).trans (reverseTurning _)).copy
      rfl rfl (funext (by decide))
  | 2, false => (T.turnOverTurning.trans (rotateTurning _ 1)).copy rfl rfl
      (funext (by decide))
  | 2, true => ((T.turnOverTurning.trans (rotateTurning _ 1)).trans (reverseTurning _)).copy
      rfl rfl (funext (by decide))

variable (T : MarkedCode 8) (t : Fin 3) (v : Bool)

/-- The directions at the marked crossings of a turned code. -/
theorem dir_turnBy (p : ZMod 8) : (T.turnBy t v).dir p = (T.dir (turnPoint t p) != v) :=
  (T.turnByTurning t v).dir_eq p

/-- The number of closed strands of a turned code. -/
theorem freeCount_turnBy : (T.turnBy t v).freeCount = T.freeCount :=
  (T.turnByTurning t v).freeCount_eq

/-- **A layering with ranks up to `3` on the arcs gives one of the turned code, with the turned
ranks.** -/
theorem exists_isLayering_turnBy {r : T.code.Dart → ℕ} (hr : T.IsLayering r)
    (hle : ∀ p, T.markRank r p ≤ 3) :
    ∃ r', (T.turnBy t v).IsLayering r' ∧
      ∀ p, (T.turnBy t v).markRank r' p = turnRank t (T.markRank r (turnPoint t p)) := by
  refine ⟨_, (T.turnByTurning t v).isLayering hr (M := 3) fun _ => hle, fun p => ?_⟩
  rw [(T.turnByTurning t v).markRank_rankImage, turnRank]
  by_cases ht : t = 0 <;> simp [ht]

end MarkedCode

end Mutation

end LinkPoly
