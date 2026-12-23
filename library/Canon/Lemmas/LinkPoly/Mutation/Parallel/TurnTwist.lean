/-
Twists under turns of the disc.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Twist
import Canon.Lemmas.LinkPoly.Mutation.Parallel.TurnLayering

/-!
# Twists under turns of the disc

A turning that carries two neighbouring marks to two neighbouring marks carries a twist at the
first pair to a twist at the second, with the same over flag, so with the same sign.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.Turning.twist`: the turning of twisted codes.

## Main statements

* `LinkPoly.Mutation.MarkedCode.value_turnBy_twist`: a turn of a twist and a twist of the turned
  code have one value against every outside.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

/-- A bijection extended by the last point to the last point. -/
def lastExtend {n n' : ℕ} (e : Fin n ≃ Fin n') : Fin (n + 1) ≃ Fin (n' + 1) :=
  finSuccEquivLast.trans ((Equiv.optionCongr e).trans finSuccEquivLast.symm)

/-- The extended bijection on the old points. -/
@[simp]
theorem lastExtend_castSucc {n n' : ℕ} (e : Fin n ≃ Fin n') (x : Fin n) :
    lastExtend e x.castSucc = (e x).castSucc := by
  simp [lastExtend]

/-- The extended bijection on the last point. -/
@[simp]
theorem lastExtend_last {n n' : ℕ} (e : Fin n ≃ Fin n') :
    lastExtend e (Fin.last n) = Fin.last n' := by
  simp [lastExtend]

namespace MarkedCode

variable {N : ℕ} [NeZero N]

namespace Turning

variable {T T' : MarkedCode N} {m v : Bool} {π : ZMod N → ZMod N} (h : Turning T T' m v π)
  {p p' : ZMod N}

include h in
/-- The image of a pair of marks that can be twisted can be twisted. -/
theorem canTwist (hT : T.CanTwist p) (h0 : π p' = if m then p + 1 else p)
    (h1 : π (p' + 1) = if m then p else p + 1) : T'.CanTwist p' := by
  refine ⟨fun e => ?_, ?_⟩
  · rw [e, h0] at h1
    cases m
    · exact hT.ne h1.symm
    · exact hT.ne h1
  · rw [h.dir_eq, h.dir_eq, h0, h1]
    cases m <;> simp [hT.dir_eq]

/-- The rotations at the crossings of the twisted codes. -/
def twistShift (c : Fin (T.code.numCrossings + 1)) : ZMod 4 :=
  Fin.lastCases (motive := fun _ => ZMod 4) (if m then 1 else 0) h.shift c

/-- The image of an end of an arc in the twisted codes. -/
theorem twistDart_dart (h0 : π p' = if m then p + 1 else p)
    (h1 : π (p' + 1) = if m then p else p + 1) (hne : p + 1 ≠ p) (d : T.code.Dart) :
    (lastExtend h.cross (T.twistDart p d).1,
        turnPlace m (T.twistDart p d).2 + h.twistShift (T.twistDart p d).1) =
      T'.twistDart p' (h.dart d) := by
  have hpp : p' + 1 ≠ p' := fun e => by
    rw [e, h0] at h1
    cases m
    · exact hne h1.symm
    · exact hne h1
  have hp : h.dart (T.mark p, 0) = if m then (T'.mark (p' + 1), 0) else (T'.mark p', 0) := by
    cases m
    · simp only [Bool.false_eq_true, if_false] at h0 ⊢
      rw [← h0, h.dart_mark_zero]
    · simp only [if_true] at h1 ⊢
      rw [← h1, h.dart_mark_zero]
  have hp1 : h.dart (T.mark (p + 1), 0) = if m then (T'.mark p', 0) else (T'.mark (p' + 1), 0) := by
    cases m
    · simp only [Bool.false_eq_true, if_false] at h1 ⊢
      rw [← h1, h.dart_mark_zero]
    · simp only [if_true] at h0 ⊢
      rw [← h0, h.dart_mark_zero]
  have hne' : (T'.mark (p' + 1), (0 : ZMod 4)) ≠ (T'.mark p', 0) := fun e =>
    hpp (T'.mark_injective (congrArg Prod.fst e))
  by_cases hdx : d = (T.mark p, 0)
  · subst hdx
    rw [hp]
    cases m
    · simp [twistDart, twistShift, turnPlace]
    · simp [twistDart, twistShift, turnPlace, hne']
      rfl
  by_cases hdy : d = (T.mark (p + 1), 0)
  · subst hdy
    rw [hp1]
    cases m
    · simp [twistDart, twistShift, turnPlace, hdx, hne']
    · simp [twistDart, twistShift, turnPlace, hdx]
      rfl
  have hx' : h.dart d ≠ h.dart (T.mark p, 0) := fun e => hdx (h.dart.injective e)
  have hy' : h.dart d ≠ h.dart (T.mark (p + 1), 0) := fun e => hdy (h.dart.injective e)
  rw [hp] at hx'
  rw [hp1] at hy'
  have hd : T.twistDart p d = liftDart d := (if_neg hdx).trans (if_neg hdy)
  rw [hd]
  refine Eq.trans ?_ (Eq.symm (b := liftDart (h.dart d)) ?_)
  · exact Prod.ext (lastExtend_castSucc h.cross d.1) (by simp [twistShift, liftDart, dart])
  · cases m
    · exact (if_neg hx').trans (if_neg hy')
    · exact (if_neg hy').trans (if_neg hx')

/-- **The turning of twisted codes.** -/
def twist (ov : Bool) (hT : T.CanTwist p) (hT' : T'.CanTwist p')
    (h0 : π p' = if m then p + 1 else p) (h1 : π (p' + 1) = if m then p else p + 1) :
    Turning (T.twist p ov hT) (T'.twist p' ov hT') m v π where
  cross := lastExtend h.cross
  shift := h.twistShift
  cross_mark q := (lastExtend_castSucc h.cross _).trans (congrArg Fin.castSucc (h.cross_mark q))
  shift_mark q := by simp [twistShift, h.shift_mark]
  edge_eq d := by
    have hl : ∀ x : T.code.Dart, (lastExtend h.cross (liftDart x).1,
        turnPlace m (liftDart x).2 + h.twistShift (liftDart x).1) = liftDart (h.dart x) :=
      fun x => Prod.ext (lastExtend_castSucc h.cross x.1) (by simp [twistShift, liftDart, dart])
    have hlast : ∀ i, (lastExtend h.cross (Fin.last _),
        turnPlace m i + h.twistShift (Fin.last T.code.numCrossings)) =
        (Fin.last T'.code.numCrossings, turnPlace m i + if m then 1 else 0) :=
      fun i => by simp [twistShift]
    have hp : h.dart (T.mark (π p'), 0) = (T'.mark p', 0) := h.dart_mark_zero p'
    have hp1 : h.dart (T.mark (π (p' + 1)), 0) = (T'.mark (p' + 1), 0) :=
      h.dart_mark_zero (p' + 1)
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · refine (congrArg (T'.twistCode p' ov hT').edge (hl d)).trans ?_
      by_cases hdx : d = (T.mark p, 0)
      · subst hdx
        rw [twistCode_edge_left ov hT]
        refine Eq.trans ?_ (hlast 0).symm
        cases m
        · simp only [Bool.false_eq_true, if_false] at h0
          rw [← h0, hp, twistCode_edge_left ov hT']
          simp [turnPlace]
        · simp only [if_true] at h1
          rw [← h1, hp1, twistCode_edge_right ov hT']
          simp [turnPlace]
      by_cases hdy : d = (T.mark (p + 1), 0)
      · subst hdy
        rw [twistCode_edge_right ov hT]
        refine Eq.trans ?_ (hlast 1).symm
        cases m
        · simp only [Bool.false_eq_true, if_false] at h1
          rw [← h1, hp1, twistCode_edge_right ov hT']
          simp [turnPlace]
        · simp only [if_true] at h0
          rw [← h0, hp, twistCode_edge_left ov hT']
          simp [turnPlace]
      rw [twistCode_edge_liftDart ov hT hdx hdy, h.twistDart_dart h0 h1 hT.ne,
        ← h.edge_dart]
      have hx' : h.dart d ≠ h.dart (T.mark p, 0) := fun e => hdx (h.dart.injective e)
      have hy' : h.dart d ≠ h.dart (T.mark (p + 1), 0) := fun e => hdy (h.dart.injective e)
      cases m
      · simp only [Bool.false_eq_true, if_false] at h0 h1
        rw [← h0, hp] at hx'
        rw [← h1, hp1] at hy'
        exact twistCode_edge_liftDart ov hT' hx' hy'
      · simp only [if_true] at h0 h1
        rw [← h1, hp1] at hx'
        rw [← h0, hp] at hy'
        exact twistCode_edge_liftDart ov hT' hy' hx'
    · refine (congrArg (T'.twistCode p' ov hT').edge (hlast i)).trans ?_
      have key : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
      have place : ∀ (m : Bool) (j : ZMod 4),
          turnPlace m j + (if m = true then 1 else 0) = if m then 1 - j else j := by decide
      rw [place]
      cases m
      · simp only [Bool.false_eq_true, if_false] at h0 h1
        rw [if_neg Bool.false_ne_true]
        rcases key i with rfl | rfl | rfl | rfl
        · rw [twistCode_edge_zero ov hT, twistCode_edge_zero ov hT', hl, ← h0, hp]
        · rw [twistCode_edge_one ov hT, twistCode_edge_one ov hT', hl, ← h1, hp1]
        · rw [twistCode_edge_two ov hT, twistCode_edge_two ov hT', hl, ← h.edge_dart, ← h1,
            hp1]
        · rw [twistCode_edge_three ov hT, twistCode_edge_three ov hT', hl, ← h.edge_dart, ← h0,
            hp]
      · simp only [if_true] at h0 h1
        rw [if_pos rfl]
        rcases key i with rfl | rfl | rfl | rfl
        · rw [show (1 : ZMod 4) - 0 = 1 from rfl, twistCode_edge_zero ov hT,
            twistCode_edge_one ov hT', hl, ← h1, hp1]
        · rw [show (1 : ZMod 4) - 1 = 0 from rfl, twistCode_edge_one ov hT,
            twistCode_edge_zero ov hT', hl, ← h0, hp]
        · rw [show (1 : ZMod 4) - 2 = 3 from rfl, twistCode_edge_two ov hT,
            twistCode_edge_three ov hT', hl, ← h.edge_dart, ← h0, hp]
        · rw [show (1 : ZMod 4) - 3 = 2 from rfl, twistCode_edge_three ov hT,
            twistCode_edge_two ov hT', hl, ← h.edge_dart, ← h1, hp1]
  inner_eq c hc := by
    induction c using Fin.lastCases with
    | last => simp [twistInner]
    | cast c =>
      show T'.twistInner (lastExtend h.cross c.castSucc) = T.twistInner c.castSucc
      simp only [lastExtend_castSucc, twistInner, Fin.lastCases_castSucc]
      exact h.inner_eq c fun e => hc ((exists_mark_castSucc_iff c).2 e)
  isOver_eq d := by
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · have hm : (T.twist p ov hT).IsMarked (liftDart d).1 ↔ T.IsMarked d.1 :=
        exists_mark_castSucc_iff d.1
      rw [show (lastExtend h.cross (liftDart d).1, turnPlace m (liftDart d).2 +
          h.twistShift (liftDart d).1) = liftDart (h.dart d) from
        Prod.ext (lastExtend_castSucc h.cross d.1) (by simp [twistShift, liftDart, dart])]
      simp only [hm]
      exact ((twistCode_isOver_liftDart ov hT' (h.dart d)).trans (h.isOver_eq d)).trans
        (congrArg (· != _) (twistCode_isOver_liftDart ov hT d).symm)
    · have hm : ¬ (T.twist p ov hT).IsMarked (Fin.last _) := (onSide_twistCrossing ov hT).1
      simp only [lastExtend_last, twistShift, Fin.lastCases_last, hm, not_false_eq_true,
        decide_true, Bool.and_true]
      have key : ∀ (m : Bool) (i : ZMod 4) (ov : Bool),
          (decide (turnPlace m i + (if m = true then 1 else 0) = 1 ∨
              turnPlace m i + (if m = true then 1 else 0) = 3) == ov) =
            ((decide (i = 1 ∨ i = 3) == ov) != m) := by decide
      exact key m i ov
  out_eq d := by
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rw [region_twist_liftDart ov hT, show (lastExtend h.cross (liftDart d).1,
          turnPlace m (liftDart d).2 + h.twistShift (liftDart d).1) = liftDart (h.dart d) from
        Prod.ext (lastExtend_castSucc h.cross d.1) (by simp [twistShift, liftDart, dart])]
      exact ((twistOut_liftDart (h.dart d)).trans (h.out_eq d)).trans
        (congrArg (· != _) (twistOut_liftDart d).symm)
    · have hr := region_twist_last (T := T) ov hT i
      simp only [lastExtend_last, twistShift, Fin.lastCases_last, hr, reduceCtorEq, if_false]
      show T'.twistOut p' _ = (T.twistOut p _ != v)
      rw [twistOut_last, twistOut_last, h.dir_eq, h0]
      have hd := hT.dir_eq
      have key : ∀ (i : ZMod 4) (m b v : Bool),
          (if turnPlace m i + (if m then 1 else 0) = 2 ∨ turnPlace m i + (if m then 1 else 0) = 3
            then (b != v) else !(b != v)) = ((if i = 2 ∨ i = 3 then b else !b) != v) := by decide
      have hb : T.dir (if m then p + 1 else p) = T.dir p := by cases m <;> simp [hd]
      rw [hb]
      exact key i m (T.dir p) v
  loops_eq := h.loops_eq

end Turning

/-! ### The turns of eight marked points -/

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R} (T : MarkedCode 8) (t : Fin 3) (v : Bool)
  {p p' : ZMod 8}

/-- The turn carries the group at `p'` to the group at `p`, reversed for the turns over. -/
theorem canTwist_turnBy (hT : T.CanTwist p)
    (h0 : turnPoint t p' = if t = 0 then p else p + 1)
    (h1 : turnPoint t (p' + 1) = if t = 0 then p + 1 else p) : (T.turnBy t v).CanTwist p' :=
  (T.turnByTurning t v).canTwist hT (by by_cases ht : t = 0 <;> simp [ht] at h0 ⊢ <;> exact h0)
    (by by_cases ht : t = 0 <;> simp [ht] at h1 ⊢ <;> exact h1)

/-- **A turn of a twist is the twist of the turned code**, up to value. -/
theorem value_turnBy_twist (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (ov : Bool) (hT : T.CanTwist p)
    (h0 : turnPoint t p' = if t = 0 then p else p + 1)
    (h1 : turnPoint t (p' + 1) = if t = 0 then p + 1 else p) (U : MarkedCode 8) :
    value a z δ ((T.turnBy t v).twist p' ov (T.canTwist_turnBy t v hT h0 h1)) U =
      value a z δ ((T.twist p ov hT).turnBy t v) U :=
  Turning.value_eq hδ
    ((T.turnByTurning t v).twist ov hT _
      (by by_cases ht : t = 0 <;> simp [ht] at h0 ⊢ <;> exact h0)
      (by by_cases ht : t = 0 <;> simp [ht] at h1 ⊢ <;> exact h1))
    ((T.twist p ov hT).turnByTurning t v) U

/-- The image of a group under a turn. -/
theorem exists_group_turnPoint (t : Fin 3) (j : Fin 4) :
    ∃ k : Fin 4, turnPoint t (2 * (k : ℕ) : ℕ) =
        (if t = 0 then ((2 * (j : ℕ) : ℕ) : ZMod 8)
          else ((2 * (j : ℕ) : ℕ) : ZMod 8) + 1) ∧
      turnPoint t (((2 * (k : ℕ) : ℕ) : ZMod 8) + 1) =
        if t = 0 then ((2 * (j : ℕ) : ℕ) : ZMod 8) + 1
          else ((2 * (j : ℕ) : ℕ) : ZMod 8) := by
  revert t j
  decide

end MarkedCode

end Mutation

end LinkPoly
