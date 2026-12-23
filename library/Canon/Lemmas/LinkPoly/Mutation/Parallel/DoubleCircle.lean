/-
The 2-cable of a marked code with four marks, with the circle kept single.
-/
import Canon.Lemmas.ColoredJones.Tail.CableTails
import Canon.Lemmas.LinkPoly.Mutation.Parallel.EraseCircle

/-!
# Doubling a marked code

Every component of a marked code with four marks is doubled, only the circle is drawn once.  The
circle then crosses the doubled strands in eight points: the two copies at the mark `k` give the
marks `2 k` and `2 k + 1`.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.doubled`: the doubled code, its crossings, places and directions
  those of the cable.

## Main statements

* `LinkPoly.Mutation.MarkedCode.region_doubled`, `isMarked_doubled_iff`, `dir_doubled`: regions,
  marks and directions are those of the code beneath.
* `LinkPoly.Mutation.MarkedCode.cableCoord_doubled_edge`: the arcs between two grids.
-/

namespace LinkPoly

namespace Mutation

open Diagram

/-- The group of one of the eight points: `2 k` and `2 k + 1` lie in the group `k`. -/
def doubleGroup (q : ZMod 8) : ZMod 4 :=
  ((q.val / 2 : ℕ) : ZMod 4)

/-- The number of the copy at one of the eight points. -/
def doubleCopy (q : ZMod 8) : ℕ :=
  1 - q.val % 2

/-- There are two copies. -/
theorem doubleCopy_lt (q : ZMod 8) : doubleCopy q < 2 := by
  unfold doubleCopy
  omega

/-- A point is given by its group and its copy. -/
theorem double_injective : ∀ q q' : ZMod 8,
    doubleGroup q = doubleGroup q' → doubleCopy q = doubleCopy q' → q = q' := by
  decide

/-- Every copy in every group is one of the eight points. -/
theorem exists_double : ∀ (k : ZMod 4) (b : Fin 2),
    ∃ q : ZMod 8, doubleGroup q = k ∧ doubleCopy q = b.val := by
  decide

/-- The next point is the other copy of the group or the first copy of the next group. -/
theorem double_add_one : ∀ q : ZMod 8,
    (0 < doubleCopy q → doubleGroup (q + 1) = doubleGroup q ∧
        doubleCopy (q + 1) = doubleCopy q - 1) ∧
      (¬ 0 < doubleCopy q → doubleGroup (q + 1) = doubleGroup q + 1 ∧ doubleCopy (q + 1) = 1) := by
  decide

namespace MarkedCode

variable (T : MarkedCode 4)

/-- One copy of the circle and two of every other component. -/
def doubleMult : T.code.Component → ℕ :=
  fun i => if i = T.code.componentOf (T.mark 0, 3) then 1 else 2

/-- The number of copies of a strand. -/
theorem strandMult_doubleMult (d : T.code.Dart) :
    T.code.strandMult T.doubleMult d = if T.region d = none then 1 else 2 :=
  if_congr (T.region_eq_none_iff_componentOf d).symm rfl rfl

/-- Every strand is drawn. -/
theorem strandMult_doubleMult_pos (d : T.code.Dart) : 0 < T.code.strandMult T.doubleMult d := by
  rw [strandMult_doubleMult]
  split <;> omega

/-- Every crossing is kept. -/
theorem inCable_doubleMult (c : T.code.Crossing) : T.code.InCable T.doubleMult c :=
  ⟨T.strandMult_doubleMult_pos _, T.strandMult_doubleMult_pos _⟩

/-- The circle is drawn once at a mark. -/
theorem strandMult_mark_one (k : ZMod 4) :
    T.code.strandMult T.doubleMult (T.mark k, 1) = 1 := by
  rw [strandMult_doubleMult, if_pos (by rw [T.region_mark]; decide)]

/-- The strand through a mark is drawn twice. -/
theorem strandMult_mark_zero (k : ZMod 4) :
    T.code.strandMult T.doubleMult (T.mark k, 0) = 2 := by
  rw [strandMult_doubleMult, if_neg (by rw [T.region_mark]; decide)]

/-- The crossing of the circle with one of the eight copies. -/
def doubleMark (q : ZMod 8) : (T.code.cable T.doubleMult).Crossing :=
  (T.code.cableCode T.doubleMult).symm
    ⟨T.mark (doubleGroup q), ⟨0, by rw [T.strandMult_mark_one]; omega⟩,
      ⟨doubleCopy q, by rw [T.strandMult_mark_zero]; exact doubleCopy_lt q⟩⟩

/-- The triple of a doubled mark. -/
theorem cableTriple_doubleMark (q : ZMod 8) :
    T.code.cableTriple T.doubleMult (T.doubleMark q) =
      (T.mark (doubleGroup q), 0, doubleCopy q) := by
  unfold doubleMark PD.cableTriple
  rw [Equiv.apply_symm_apply]

/-- The doubled marks are the crossings over the marks. -/
theorem exists_doubleMark_eq_iff (x : (T.code.cable T.doubleMult).Crossing) :
    (∃ q, T.doubleMark q = x) ↔ T.IsMarked (T.code.cableTriple T.doubleMult x).1 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [T.cableTriple_doubleMark]
    exact T.isMarked_mark _
  · rintro ⟨k, hk⟩
    obtain ⟨ha, hb⟩ := T.code.cableTriple_valid T.doubleMult x
    rw [← hk, T.strandMult_mark_one] at ha
    rw [← hk, T.strandMult_mark_zero] at hb
    obtain ⟨q, hq, hq'⟩ := exists_double k ⟨_, hb⟩
    refine ⟨q, T.code.cableTriple_injective T.doubleMult ?_⟩
    rw [T.cableTriple_doubleMark, hq, hq', hk]
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)

/-- The region of a dart of the doubled code is that of the dart beneath. -/
theorem regionOf_doubleMark (x : (T.code.cable T.doubleMult).Dart) :
    regionOf T.doubleMark (fun c => T.inner (T.code.cableTriple T.doubleMult c).1) x =
      T.region (T.code.cableCoord T.doubleMult x).1 := by
  show regionOf T.doubleMark _ x =
    regionOf T.mark T.inner ((T.code.cableTriple T.doubleMult x.1).1, x.2)
  unfold regionOf
  exact if_congr (T.exists_doubleMark_eq_iff x.1) rfl rfl

/-- A dart that is not on the side of its grid lies on the circle or away from the marks. -/
theorem region_opp_of_depth {x : (T.code.cable T.doubleMult).Dart}
    (hs : (T.code.cableCoord T.doubleMult x).2.2 ≠ 0) :
    T.region (T.code.opp (T.code.cableCoord T.doubleMult x).1) =
      T.region (T.code.cableCoord T.doubleMult x).1 := by
  have hlt := (T.code.cableCoord_lt T.doubleMult x).2
  generalize (T.code.cableCoord T.doubleMult x).1 = d at hlt ⊢
  obtain ⟨c, i⟩ := d
  by_cases hm : T.IsMarked c
  · obtain ⟨k, rfl⟩ := hm
    rw [strandMult_doubleMult] at hlt
    show T.region (T.mark k, i + 2) = T.region (T.mark k, i)
    split at hlt
    · omega
    · rename_i hne
      rw [T.region_mark, T.region_mark]
      rw [show T.code.rot (T.mark k, i) = (T.mark k, i + 1) from rfl, T.region_mark] at hne
      clear hlt hs
      revert hne i
      decide
  · rw [T.region_of_not_isMarked (d := T.code.opp (c, i)) hm,
      T.region_of_not_isMarked (d := (c, i)) hm]
    rfl

/-- **The doubled code**: two copies of every component except the circle. -/
@[reducible]
def doubled : MarkedCode 8 where
  code := T.code.cable T.doubleMult
  ori := T.code.cableOrientation T.ori T.doubleMult
  mark := T.doubleMark
  inner c := T.inner (T.code.cableTriple T.doubleMult c).1
  mark_injective q q' h := by
    have e := congrArg (T.code.cableTriple T.doubleMult) h
    rw [T.cableTriple_doubleMark, T.cableTriple_doubleMark, Prod.mk.injEq, Prod.mk.injEq] at e
    exact double_injective q q' (T.mark_injective e.1) e.2.2
  edge_circle q := by
    have key := T.code.cableTriple_edge_eq T.doubleMult (T.doubleMark q, 3)
    rw [T.cableTriple_doubleMark, PD.cableEdge] at key
    simp only [show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
      show (3 : ZMod 4) ≠ 2 by decide, if_false] at key
    refine Prod.ext (T.code.cableTriple_injective T.doubleMult ?_) ?_
    · show (T.code.cableTriple T.doubleMult _) = T.code.cableTriple T.doubleMult (T.doubleMark _)
      rw [T.cableTriple_doubleMark]
      refine (congrArg Prod.fst key).trans ?_
      by_cases hb : 0 < doubleCopy q
      · rw [if_pos hb, ((double_add_one q).1 hb).1, ((double_add_one q).1 hb).2]
      · rw [if_neg hb, ((double_add_one q).2 hb).1, ((double_add_one q).2 hb).2, PD.cableExit,
          T.code.nextInCable_eq_edge _ _ (T.inCable_doubleMult _), T.edge_circle,
          PD.cableEntry]
        simp only [show (1 : ZMod 4) ≠ 0 by decide, if_false, if_true, T.strandMult_mark_one,
          T.strandMult_mark_zero]
        rw [T.code.strandMult_three, T.strandMult_mark_one]
    · refine (congrArg Prod.snd key).trans ?_
      by_cases hb : 0 < doubleCopy q
      · rw [if_pos hb]
      · rw [if_neg hb, PD.cableExit, T.code.nextInCable_eq_edge _ _ (T.inCable_doubleMult _),
          T.edge_circle, PD.cableEntry_snd]
  edge_region x := by
    rw [T.regionOf_doubleMark, T.regionOf_doubleMark]
    by_cases hs : (T.code.cableCoord T.doubleMult x).2.2 = 0
    · rw [T.code.cableCoord_edge_of_eq_zero _ _ hs,
        T.code.nextInCable_eq_edge _ _ (T.inCable_doubleMult _)]
      exact T.region_edge _
    · rw [T.code.cableCoord_edge_of_ne_zero _ _ hs]
      exact T.region_opp_of_depth hs
  circle_over q := by
    show T.code.isOver ((T.code.cableTriple T.doubleMult (T.doubleMark q)).1, 1) = true
    rw [T.cableTriple_doubleMark]
    exact T.circle_over _
  circle_out q := by
    show T.ori.out ((T.code.cableTriple T.doubleMult (T.doubleMark q)).1, (3 : ZMod 4)) = true
    rw [T.cableTriple_doubleMark]
    exact T.circle_out _

/-- The marked crossings of the doubled code. -/
theorem isMarked_doubled_iff (x : T.doubled.code.Crossing) :
    T.doubled.IsMarked x ↔ T.IsMarked (T.code.cableTriple T.doubleMult x).1 :=
  T.exists_doubleMark_eq_iff x

/-- The regions of the doubled code. -/
theorem region_doubled (x : T.doubled.code.Dart) :
    T.doubled.region x = T.region (T.code.cableCoord T.doubleMult x).1 :=
  T.regionOf_doubleMark x

/-- The two copies at a mark have its direction. -/
theorem dir_doubled (q : ZMod 8) : T.doubled.dir q = T.dir (doubleGroup q) := by
  show T.ori.out ((T.code.cableTriple T.doubleMult (T.doubleMark q)).1, (0 : ZMod 4)) = _
  rw [T.cableTriple_doubleMark]
  rfl

/-- The coordinates of the inward dart of a doubled mark. -/
theorem cableCoord_doubleMark_zero (q : ZMod 8) :
    T.code.cableCoord T.doubleMult (T.doubleMark q, 0) =
      ((T.mark (doubleGroup q), 0), 1 - doubleCopy q, 0) := by
  have ho : T.code.isOver (T.mark (doubleGroup q), 0) = false := by
    rw [T.code.isOver_eq, show T.code.oddOver _ = true from T.circle_over _]
    decide
  rw [PD.cableCoord, T.cableTriple_doubleMark]
  simp [PD.cableCoordRaw, PD.cablePos, PD.cableDepth, ho, T.strandMult_mark_zero]

/-- An arc between two grids of the doubled code, in coordinates. -/
theorem cableCoord_doubled_edge (x : T.doubled.code.Dart)
    (hs : (T.code.cableCoord T.doubleMult x).2.2 = 0) :
    T.code.cableCoord T.doubleMult (T.doubled.code.edge x) =
      (T.code.edge (T.code.cableCoord T.doubleMult x).1,
        if T.code.isOver (T.code.cableCoord T.doubleMult x).1 =
            T.code.isOver (T.code.edge (T.code.cableCoord T.doubleMult x).1) then
          T.code.strandMult T.doubleMult (T.code.cableCoord T.doubleMult x).1 - 1 -
            (T.code.cableCoord T.doubleMult x).2.1
        else (T.code.cableCoord T.doubleMult x).2.1, 0) := by
  rw [T.code.cableCoord_edge_of_eq_zero _ _ hs,
    T.code.nextInCable_eq_edge _ _ (T.inCable_doubleMult _)]

end MarkedCode

end Mutation

end LinkPoly
