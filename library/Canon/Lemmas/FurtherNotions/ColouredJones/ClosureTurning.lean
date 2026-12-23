/-
The turning of the closure diagram of a braid word.
-/
import Canon.Lemmas.ColoredJones.Tail.StateTurning
import Canon.Lemmas.Lescop.ClosureStates

/-!
# The turning of a closed braid diagram

A turning of a diagram code says by how many quarter turns its arcs turn in the plane.  This file
gives the turning of the closure of a braid word: the strands run down the braid without turning,
and the arcs around the closure make one full turn each.  It is a turning because the faces of the
closure lie in the gaps between the strands: the face on the left of the braid is the outer one, and
all other faces turn once in the other direction.

## Main definitions

* `FurtherNotions.ColouredJones.closureWind`: which arcs run around the closure, and in which direction.
* `FurtherNotions.ColouredJones.closureTurn`: the quarter turns of the arcs.

## Main results

* `FurtherNotions.ColouredJones.isTurning_closureTurn`: these are a turning of the closure diagram, when
  every gap between two strands has a letter.
-/

open Equiv Finset CombinatorialMapB Diagram Braid Lescop

namespace FurtherNotions.ColouredJones

variable {n : ℕ} {w : List (Fin (n + 1 - 1) × Bool)}

/-- The winding of an arc of a closed braid around the closure, followed from a dart: `1` if the
arc runs down from the last letter at its position to the first one, `-1` in the other direction,
and `0` for the other arcs. -/
def closureWind (w : List (Fin (n + 1 - 1) × Bool)) (d : Fin w.length × ZMod 4) : ℤ :=
  if d.2 = 0 ∨ d.2 = 3 then
    if ∀ m, d.1 < m → ¬ Touches w (dartPosition w d) m then 1 else 0
  else if ∀ m, m < d.1 → ¬ Touches w (dartPosition w d) m then -1 else 0

/-- Whether a dart lies on the strand from the upper right to the lower left of its crossing. -/
def oddDart (i : ZMod 4) : ℤ := if i = 1 ∨ i = 3 then 1 else 0

/-- The turning of the arcs of a closed braid, in quarter turns, followed from a dart: the darts
point to the four corners of their crossing, and the arcs around the closure turn once more. -/
def closureTurn (w : List (Fin (n + 1 - 1) × Bool)) (d : Fin w.length × ZMod 4) : ℤ :=
  oddDart d.2 - oddDart (closureEdge w d).2 + 4 * closureWind w d

/-- The winding of an arc followed down the braid. -/
theorem closureWind_below {p : ℕ} {j k : Fin w.length} (hj : Touches w p j)
    (h : IsCyclicNext (Touches w p) j k) :
    closureWind w (j, dartAt w j p true) = if k ≤ j then 1 else 0 := by
  rw [closureWind, if_pos ((dartAt_below_iff w j p true).2 rfl),
    dartPosition_dartAt w ((mem_lettersAt w p j).2 hj) true]
  obtain ⟨hk, ⟨hlt, -⟩ | ⟨hle, hafter, -⟩⟩ := h
  · rw [if_neg (not_le.2 hlt), if_neg fun H => H k hlt hk]
  · rw [if_pos hle, if_pos hafter]

/-- The winding of an arc followed up the braid. -/
theorem closureWind_above {p : ℕ} {j k : Fin w.length} (hj : Touches w p j)
    (h : IsCyclicNext (Touches w p) j k) :
    closureWind w (k, dartAt w k p false) = -if k ≤ j then 1 else 0 := by
  rw [closureWind, if_neg (by rw [dartAt_below_iff]; exact Bool.false_ne_true),
    dartPosition_dartAt w ((mem_lettersAt w p k).2 h.1) false]
  obtain ⟨hk, ⟨hlt, -⟩ | ⟨hle, -, hbefore⟩⟩ := h
  · rw [if_neg (not_le.2 hlt), if_neg fun H => H j hlt hj, neg_zero]
  · rw [if_pos hle, if_pos hbefore]

/-- The two directions of an arc have opposite windings. -/
theorem closureWind_closureEdge (d : Fin w.length × ZMod 4) :
    closureWind w (closureEdge w d) = -closureWind w d := by
  obtain ⟨p, j, k, hj, hjk, rfl | rfl⟩ := exists_below_or_above w d
  · rw [closureEdge_below hj hjk, closureWind_below hj hjk, closureWind_above hj hjk]
  · rw [closureEdge_above hj hjk, closureWind_below hj hjk, closureWind_above hj hjk, neg_neg]

/-- The two directions of an arc turn oppositely. -/
theorem closureTurn_closureEdge (d : Fin w.length × ZMod 4) :
    closureTurn w (closureEdge w d) = -closureTurn w d := by
  rw [closureTurn, closureTurn, closureWind_closureEdge, closureEdge_closureEdge]
  ring

/-- The number of letters in the gap of a dart above the level of the dart. -/
def gapCount (w : List (Fin (n + 1 - 1) × Bool)) (d : Fin w.length × ZMod 4) : ℕ :=
  midsBefore w (cornerGap (w.get d.1).1 d.2) (d.1.val + if d.2 = 0 then 1 else 0)

/-- The gap on the right of a dart below a letter, and the count of the letters in it. -/
theorem gap_below {p : ℕ} {j : Fin w.length} (hj : Touches w p j) {g : Fin (n + 2)}
    (hg : g.val = p) :
    cornerGap (w.get j).1 (dartAt w j p true) = g ∧
      gapCount w (j, dartAt w j p true) = midsBefore w g (j.val + 1) := by
  rcases hj with hp | hp
  · rw [show dartAt w j p true = 3 from (if_pos hp).trans (if_pos rfl)]
    have hgap : cornerGap (w.get j).1 3 = g := Fin.ext (hp.symm.trans hg.symm)
    have hne : midGap (w.get j).1 ≠ g := fun e => by
      have := congrArg Fin.val e; simp only [midGap] at this; omega
    refine ⟨hgap, ?_⟩
    rw [gapCount, hgap, if_neg (by decide : (3 : ZMod 4) ≠ 0), midsBefore_succ g j.isLt,
      if_neg hne]
    rfl
  · rw [show dartAt w j p true = 0 from (if_neg (by omega)).trans (if_pos rfl)]
    have hgap : cornerGap (w.get j).1 0 = g := Fin.ext (hp.symm.trans hg.symm)
    exact ⟨hgap, by rw [gapCount, hgap, if_pos rfl]⟩

/-- The gap on the right of a dart above a letter, and the count of the letters in it. -/
theorem gap_above {p : ℕ} {k : Fin w.length} (hk : Touches w p k) {g : Fin (n + 2)}
    (hg : g.val = p + 1) :
    cornerGap (w.get k).1 (dartAt w k p false) = g ∧
      gapCount w (k, dartAt w k p false) = midsBefore w g k.val := by
  rcases hk with hp | hp
  · rw [show dartAt w k p false = 2 from (if_pos hp).trans (if_neg Bool.false_ne_true)]
    have hgap : cornerGap (w.get k).1 2 = g := Fin.ext (show (w.get k).1.val + 1 = g.val by omega)
    exact ⟨hgap, by rw [gapCount, hgap, if_neg (by decide : (2 : ZMod 4) ≠ 0), add_zero]⟩
  · rw [show dartAt w k p false = 1 from (if_neg (by omega)).trans (if_neg Bool.false_ne_true)]
    have hgap : cornerGap (w.get k).1 1 = g := Fin.ext (show (w.get k).1.val + 2 = g.val by omega)
    exact ⟨hgap, by rw [gapCount, hgap, if_neg (by decide : (1 : ZMod 4) ≠ 0), add_zero]⟩

/-- The gap and the count of the next dart along a face, from a dart below a letter. -/
theorem gap_faceNext_below {p : ℕ} {k : Fin w.length} (hk : Touches w p k) {g : Fin (n + 2)}
    (hg : g.val = p) :
    cornerGap (w.get k).1 (if p = (w.get k).1.val then 3 else 2) = g ∧
      gapCount w (k, if p = (w.get k).1.val then 3 else 2) = midsBefore w g k.val := by
  by_cases hp : p = (w.get k).1.val
  · rw [if_pos hp]
    have hgap : cornerGap (w.get k).1 3 = g := Fin.ext (hp.symm.trans hg.symm)
    exact ⟨hgap, by rw [gapCount, hgap, if_neg (by decide : (3 : ZMod 4) ≠ 0), add_zero]⟩
  · rw [if_neg hp]
    have hgap : cornerGap (w.get k).1 2 = g :=
      Fin.ext (((hk.resolve_left hp).symm.trans hg.symm : (w.get k).1.val + 1 = g.val))
    exact ⟨hgap, by rw [gapCount, hgap, if_neg (by decide : (2 : ZMod 4) ≠ 0), add_zero]⟩

/-- The gap and the count of the next dart along a face, from a dart above a letter. -/
theorem gap_faceNext_above {p : ℕ} {j : Fin w.length} (hj : Touches w p j) {g : Fin (n + 2)}
    (hg : g.val = p + 1) :
    cornerGap (w.get j).1 (if p = (w.get j).1.val then 0 else 1) = g ∧
      gapCount w (j, if p = (w.get j).1.val then 0 else 1) = midsBefore w g (j.val + 1) := by
  by_cases hp : p = (w.get j).1.val
  · rw [if_pos hp]
    have hgap : cornerGap (w.get j).1 0 = g := Fin.ext (show (w.get j).1.val + 1 = g.val by omega)
    exact ⟨hgap, by rw [gapCount, hgap, if_pos rfl]⟩
  · rw [if_neg hp]
    have hp' := hj.resolve_left hp
    have hgap : cornerGap (w.get j).1 1 = g := Fin.ext (show (w.get j).1.val + 2 = g.val by omega)
    have hne : midGap (w.get j).1 ≠ g := fun e => by
      have := congrArg Fin.val e; simp only [midGap] at this; omega
    refine ⟨hgap, ?_⟩
    rw [gapCount, hgap, if_neg (by decide : (1 : ZMod 4) ≠ 0), midsBefore_succ g j.isLt,
      if_neg hne]
    rfl

/-- Along a face the count of the letters drops by their number where the face runs down around
the closure, and grows by it where the face runs up. -/
theorem midCount_mul_closureWind (d : Fin w.length × ZMod 4) :
    (midCount w (cornerGap (w.get d.1).1 d.2) : ℤ) * closureWind w d =
      gapCount w d - gapCount w (faceNext w d) := by
  obtain ⟨p, j, k, hj, hjk, rfl | rfl⟩ := exists_below_or_above w d
  · obtain ⟨g, hg⟩ : ∃ g : Fin (n + 2), g.val = p := ⟨⟨p, by
      have := (w.get j).1.isLt; unfold Touches at hj; omega⟩, rfl⟩
    have himp : ∀ m : Fin w.length, midGap (w.get m).1 = g → Touches w p m := fun m e => by
      subst e; exact Or.inr hg.symm
    rw [faceStep_below hj hjk, (gap_below hj hg).1, (gap_below hj hg).2,
      (gap_faceNext_below hjk.1 hg).2, closureWind_below hj hjk]
    obtain ⟨-, ⟨hlt, hbetween⟩ | ⟨hle, hafter, hbefore⟩⟩ := hjk
    · rw [if_neg (not_le.2 hlt), mul_zero, midsBefore_eq_of_forall g (t := k.val) hlt k.isLt.le
        fun m h1 h2 e => hbetween m h1 h2 (himp m e), sub_self]
    · rw [if_pos hle, mul_one, midsBefore_eq_of_forall g (t := w.length) j.isLt le_rfl
          fun m h1 _ e => hafter m h1 (himp m e),
        ← midsBefore_eq_of_forall g (s := 0) (t := k.val) (Nat.zero_le _) k.isLt.le
          fun m _ h2 e => hbefore m h2 (himp m e)]
      simp [midsBefore, midCount]
  · obtain ⟨g, hg⟩ : ∃ g : Fin (n + 2), g.val = p + 1 := ⟨⟨p + 1, by
      have := (w.get j).1.isLt; unfold Touches at hj; omega⟩, rfl⟩
    have himp : ∀ m : Fin w.length, midGap (w.get m).1 = g → Touches w p m := fun m e => by
      subst e; exact Or.inl (by simp only [midGap] at hg; omega)
    rw [faceStep_above hj hjk, (gap_above hjk.1 hg).1, (gap_above hjk.1 hg).2,
      (gap_faceNext_above hj hg).2, closureWind_above hj hjk]
    obtain ⟨-, ⟨hlt, hbetween⟩ | ⟨hle, hafter, hbefore⟩⟩ := hjk
    · rw [if_neg (not_le.2 hlt), neg_zero, mul_zero, midsBefore_eq_of_forall g (t := k.val) hlt
        k.isLt.le fun m h1 h2 e => hbetween m h1 h2 (himp m e), sub_self]
    · rw [if_pos hle, midsBefore_eq_of_forall g (t := w.length) j.isLt le_rfl
          fun m h1 _ e => hafter m h1 (himp m e),
        ← midsBefore_eq_of_forall g (s := 0) (t := k.val) (Nat.zero_le _) k.isLt.le
          fun m _ h2 e => hbefore m h2 (himp m e)]
      simp [midsBefore, midCount]

/-- The sum over a cycle does not change when the function is read one step further. -/
theorem cycleSum_comp {X : Type*} [Fintype X] [DecidableEq X] (f : Perm X) (g : X → ℤ) (x : X) :
    cycleSum f (fun y => g (f y)) x = cycleSum f g x :=
  sum_equiv f (fun y => by simp only [mem_filter, mem_univ, true_and, Perm.sameCycle_apply_right])
    fun _ _ => rfl

/-- Whether a dart lies on the left of its crossing. -/
def leftDart (i : ZMod 4) : ℤ := if i = 2 ∨ i = 3 then 1 else 0

/-- The next dart along a face lies on the left when the face runs down. -/
theorem leftDart_faceNext (d : Fin w.length × ZMod 4) :
    leftDart (faceNext w d).2 = leftDart d.2 + (if d.2 = 0 then 1 else 0) -
      if d.2 = 2 then 1 else 0 := by
  have key : ∀ i j : ZMod 4, ((j = 0 ∨ j = 3) ↔ ¬ (i = 0 ∨ i = 3)) →
      leftDart (j + 1) = leftDart i + (if i = 0 then 1 else 0) - if i = 2 then 1 else 0 := by
    decide
  exact key _ _ (closureEdge_below_iff w d)

/-- The next dart along a face, as a permutation of the darts. -/
def facePerm (w : List (Fin (n + 1 - 1) × Bool)) : Perm (Fin w.length × ZMod 4) :=
  quarterTurn w.length * Function.Involutive.toPerm (closureEdge w) (closureEdge_closureEdge w)

/-- The turning of a step along a face. -/
def faceTurn (w : List (Fin (n + 1 - 1) × Bool)) (d : Fin w.length × ZMod 4) : ℤ :=
  closureTurn w d + -1

/-- The turning of a step along a face, from the two darts. -/
theorem faceTurn_eq (d : Fin w.length × ZMod 4) :
    faceTurn w d = oddDart d.2 + oddDart (faceNext w d).2 - 2 + 4 * closureWind w d := by
  have key : ∀ i : ZMod 4, oddDart (i + 1) = 1 - oddDart i := by decide
  have h : oddDart (faceNext w d).2 = 1 - oddDart (closureEdge w d).2 := key _
  rw [h, faceTurn, closureTurn]
  ring

/-- The gap is the same along a face. -/
theorem cornerGap_eq_of_sameCycle {d e : Fin w.length × ZMod 4}
    (h : (facePerm w).SameCycle d e) :
    cornerGap (w.get d.1).1 d.2 = cornerGap (w.get e.1).1 e.2 :=
  congrArg Prod.fst (faceLabel_of_sameFace h)

variable (hK : ∀ g : Fin (n + 2), g ≠ 0 → g ≠ Fin.last (n + 1) → midCount w g ≠ 0)

include hK in
/-- The darts in an outer gap lie on one face. -/
theorem sameCycle_of_outer {d e : Fin w.length × ZMod 4}
    (hg : cornerGap (w.get d.1).1 d.2 = 0 ∨ cornerGap (w.get d.1).1 d.2 = Fin.last (n + 1))
    (h : cornerGap (w.get d.1).1 d.2 = cornerGap (w.get e.1).1 e.2) :
    (facePerm w).SameCycle d e := by
  refine (sameFace_iff_gapClass hK d e).2 (Prod.ext h ?_)
  have key : ∀ t, t ≤ w.length → midsBefore w (cornerGap (w.get d.1).1 d.2) t %
      midCount w (cornerGap (w.get d.1).1 d.2) = 0 := fun t ht => by
    have h0 := midCount_outer (w := w) _ hg
    have h1 := midsBefore_mono (w := w) (cornerGap (w.get d.1).1 d.2) ht le_rfl
    rw [show midsBefore w _ w.length = midCount w _ from rfl, h0] at h1
    rw [Nat.le_zero.1 h1, Nat.zero_mod]
  have hle : ∀ x : Fin w.length × ZMod 4, x.1.val + (if x.2 = 0 then 1 else 0) ≤ w.length :=
    fun x => by have := x.1.isLt; split_ifs <;> omega
  change midsBefore w _ _ % midCount w _ = midsBefore w (cornerGap (w.get e.1).1 e.2) _ %
    midCount w (cornerGap (w.get e.1).1 e.2)
  rw [key _ (hle d), ← h, key _ (hle e)]

include hK in
/-- The faces in the inner gaps turn once clockwise. -/
theorem cycleSum_inner {x : Fin w.length × ZMod 4} (h0 : cornerGap (w.get x.1).1 x.2 ≠ 0)
    (hl : cornerGap (w.get x.1).1 x.2 ≠ Fin.last (n + 1)) :
    cycleSum (facePerm w) (faceTurn w) x = -4 := by
  set S : Finset (Fin w.length × ZMod 4) := univ.filter fun y => (facePerm w).SameCycle x y with hS
  have hmem : ∀ {y}, y ∈ S → (facePerm w).SameCycle x y := fun hy => (mem_filter.1 hy).2
  have hsum : ∀ g : Fin w.length × ZMod 4 → ℤ, ∑ y ∈ S, g (faceNext w y) = ∑ y ∈ S, g y :=
    fun g => cycleSum_comp (facePerm w) g x
  -- the face does not wind around the closure
  have hwind : ∑ y ∈ S, closureWind w y = 0 := by
    have h1 : (midCount w (cornerGap (w.get x.1).1 x.2) : ℤ) * ∑ y ∈ S, closureWind w y = 0 := by
      rw [mul_sum, sum_congr rfl fun y hy => by
        rw [cornerGap_eq_of_sameCycle (hmem hy), midCount_mul_closureWind y],
        sum_sub_distrib, hsum fun y => (gapCount w y : ℤ), sub_self]
    exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 (hK _ h0 hl))
  -- it passes above one crossing and below one crossing
  have htop : ∑ y ∈ S, (if y.2 = 2 then 1 else 0 : ℤ) = 1 := by
    obtain ⟨l, hxl⟩ : ∃ l, (facePerm w).SameCycle x (l, 2) := exists_sameFace_two hK x h0 hl
    rw [sum_eq_single_of_mem (l, 2) (mem_filter.2 ⟨mem_univ _, hxl⟩)]
    · rfl
    · rintro ⟨j, i⟩ hy hne
      refine if_neg fun hi => hne ?_
      obtain rfl : i = 2 := hi
      have he := (faceLabel_of_sameFace hxl).symm.trans (faceLabel_of_sameFace (hmem hy))
      have hgl : midGap (w.get l).1 = midGap (w.get j).1 := congrArg Prod.fst he
      have hc := congrArg (fun x => x.2.1) he
      simp only [faceLabel, show (2 : ZMod 4) ≠ 0 from by decide, if_false, add_zero] at hc
      rw [show cornerGap (w.get l).1 2 = midGap (w.get l).1 from rfl,
        show cornerGap (w.get j).1 2 = midGap (w.get j).1 from rfl,
        Nat.mod_eq_of_lt (midsBefore_lt_midCount l), Nat.mod_eq_of_lt (midsBefore_lt_midCount j),
        ← hgl] at hc
      rw [midsBefore_injective hgl hc]
  have hbot : ∑ y ∈ S, (if y.2 = 0 then 1 else 0 : ℤ) = 1 := by
    have hleft := hsum fun y => leftDart y.2
    rw [sum_congr rfl fun y _ => leftDart_faceNext y, sum_sub_distrib, sum_add_distrib, htop]
      at hleft
    linarith
  have hodd := hsum fun y => oddDart y.2
  have key : ∀ i : ZMod 4, 2 * oddDart i - 2 =
      -2 * (if i = 0 then 1 else 0) - 2 * if i = 2 then 1 else 0 := by decide
  have hkey : ∑ y ∈ S, (2 * oddDart y.2 - 2) = -4 := by
    rw [sum_congr rfl fun y _ => key y.2, sum_sub_distrib, ← mul_sum, ← mul_sum, htop, hbot]
    norm_num
  rw [sum_sub_distrib, ← mul_sum] at hkey
  change ∑ y ∈ S, _ = _
  rw [sum_congr rfl fun y _ => faceTurn_eq y, sum_add_distrib, sum_sub_distrib,
    sum_add_distrib, ← mul_sum, hwind, hodd]
  linarith

/-- A dart in the gap on the left of the braid lies below and on the left of its letter. -/
theorem eq_three_of_cornerGap {x : Fin w.length × ZMod 4} (h : cornerGap (w.get x.1).1 x.2 = 0) :
    x.2 = 3 ∧ Touches w 0 x.1 := by
  obtain ⟨j, k⟩ := x
  have hv := congrArg Fin.val h
  obtain rfl | rfl | rfl | rfl := zmod_four_cases k
  · exact absurd (show (w.get j).1.val + 1 = 0 from hv) (by omega)
  · exact absurd (show (w.get j).1.val + 2 = 0 from hv) (by omega)
  · exact absurd (show (w.get j).1.val + 1 = 0 from hv) (by omega)
  · exact ⟨rfl, Or.inl (show (w.get j).1.val = 0 from hv).symm⟩

/-- A dart in the gap on the right of the braid lies above and on the right of its letter. -/
theorem eq_one_of_cornerGap {x : Fin w.length × ZMod 4}
    (h : cornerGap (w.get x.1).1 x.2 = Fin.last (n + 1)) : x.2 = 1 ∧ Touches w n x.1 := by
  obtain ⟨j, k⟩ := x
  have hv := congrArg Fin.val h
  have hlt := (w.get j).1.isLt
  obtain rfl | rfl | rfl | rfl := zmod_four_cases k
  · exact absurd (show (w.get j).1.val + 1 = n + 1 from hv) (by omega)
  · have h' : (w.get j).1.val + 2 = n + 1 := hv
    exact ⟨rfl, Or.inr (show n = (w.get j).1.val + 1 by omega)⟩
  · exact absurd (show (w.get j).1.val + 1 = n + 1 from hv) (by omega)
  · exact absurd (show (w.get j).1.val = n + 1 from hv) (by omega)

include hK in
/-- The face on the left of the braid turns once counterclockwise. -/
theorem cycleSum_left {x : Fin w.length × ZMod 4} (h : cornerGap (w.get x.1).1 x.2 = 0) :
    cycleSum (facePerm w) (faceTurn w) x = 4 := by
  set S : Finset (Fin w.length × ZMod 4) := univ.filter fun y => (facePerm w).SameCycle x y with hS
  have hmem : ∀ {y}, y ∈ S ↔ cornerGap (w.get y.1).1 y.2 = 0 := fun {y} => by
    rw [hS, mem_filter]
    exact ⟨fun hy => (cornerGap_eq_of_sameCycle hy.2).symm.trans h, fun hy =>
      ⟨mem_univ _, sameCycle_of_outer hK (Or.inl h) (h.trans hy.symm)⟩⟩
  have hodd : ∑ y ∈ S, oddDart (faceNext w y).2 = ∑ y ∈ S, oddDart y.2 :=
    cycleSum_comp (facePerm w) (fun y => oddDart y.2) x
  -- the last letter in the first place
  obtain ⟨l, hl, hmax⟩ := exists_max_image (univ.filter fun j => Touches w 0 j) id
    ⟨x.1, mem_filter.2 ⟨mem_univ _, (eq_three_of_cornerGap h).2⟩⟩
  have hl0 : (w.get l).1.val = 0 := by
    rcases (mem_filter.1 hl).2 with h | h
    · exact h.symm
    · omega
  have hwind : ∑ y ∈ S, closureWind w y = 1 := by
    rw [sum_eq_single_of_mem (l, 3) (hmem.2 (Fin.ext hl0))]
    · rw [closureWind, if_pos (Or.inr rfl), if_pos]
      intro m hm ht
      exact (hmax m (mem_filter.2 ⟨mem_univ _, by
        rwa [show dartPosition w (l, 3) = 0 from hl0] at ht⟩)).not_gt hm
    · rintro ⟨j, i⟩ hy hne
      obtain ⟨rfl, hj⟩ := eq_three_of_cornerGap (hmem.1 hy)
      have hj0 : (w.get j).1.val = 0 := by
        rcases hj with h | h
        · exact h.symm
        · omega
      rw [closureWind, if_pos (Or.inr rfl), if_neg]
      intro H
      refine H l (lt_of_le_of_ne (hmax j (mem_filter.2 ⟨mem_univ _, hj⟩)) fun e => hne ?_) ?_
      · exact Prod.ext e rfl
      · rw [show dartPosition w (j, 3) = 0 from hj0]
        exact (mem_filter.1 hl).2
  have h1 : ∑ y ∈ S, (2 * oddDart y.2 - 2) = 0 := sum_eq_zero fun y hy => by
    rw [(eq_three_of_cornerGap (hmem.1 hy)).1]
    rfl
  rw [sum_sub_distrib, ← mul_sum] at h1
  change ∑ y ∈ S, _ = _
  rw [sum_congr rfl fun y _ => faceTurn_eq y, sum_add_distrib, sum_sub_distrib,
    sum_add_distrib, ← mul_sum, hwind, hodd]
  linarith

include hK in
/-- The face on the right of the braid turns once clockwise. -/
theorem cycleSum_right {x : Fin w.length × ZMod 4}
    (h : cornerGap (w.get x.1).1 x.2 = Fin.last (n + 1)) :
    cycleSum (facePerm w) (faceTurn w) x = -4 := by
  set S : Finset (Fin w.length × ZMod 4) := univ.filter fun y => (facePerm w).SameCycle x y with hS
  have hmem : ∀ {y}, y ∈ S ↔ cornerGap (w.get y.1).1 y.2 = Fin.last (n + 1) := fun {y} => by
    rw [hS, mem_filter]
    exact ⟨fun hy => (cornerGap_eq_of_sameCycle hy.2).symm.trans h, fun hy =>
      ⟨mem_univ _, sameCycle_of_outer hK (Or.inr h) (h.trans hy.symm)⟩⟩
  have hodd : ∑ y ∈ S, oddDart (faceNext w y).2 = ∑ y ∈ S, oddDart y.2 :=
    cycleSum_comp (facePerm w) (fun y => oddDart y.2) x
  have hpos : ∀ j : Fin w.length, Touches w n j → (w.get j).1.val + 1 = n := fun j hj => by
    have := (w.get j).1.isLt
    rcases hj with h | h <;> omega
  -- the first letter in the last place
  obtain ⟨l, hl, hmin⟩ := exists_min_image (univ.filter fun j => Touches w n j) id
    ⟨x.1, mem_filter.2 ⟨mem_univ _, (eq_one_of_cornerGap h).2⟩⟩
  have hln := hpos l (mem_filter.1 hl).2
  have hwind : ∑ y ∈ S, closureWind w y = -1 := by
    rw [sum_eq_single_of_mem (l, 1)
      (hmem.2 (Fin.ext (show (w.get l).1.val + 2 = n + 1 by omega)))]
    · rw [closureWind, if_neg (show ¬ ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 3) by decide), if_pos]
      intro m hm ht
      exact (hmin m (mem_filter.2 ⟨mem_univ _, by
        rwa [show dartPosition w (l, 1) = n from hln] at ht⟩)).not_gt hm
    · rintro ⟨j, i⟩ hy hne
      obtain ⟨rfl, hj⟩ := eq_one_of_cornerGap (hmem.1 hy)
      rw [closureWind, if_neg (show ¬ ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 3) by decide), if_neg]
      intro H
      refine H l (lt_of_le_of_ne (hmin j (mem_filter.2 ⟨mem_univ _, hj⟩)) fun e => hne ?_) ?_
      · exact Prod.ext e.symm rfl
      · rw [show dartPosition w (j, 1) = n from hpos j hj]
        exact (mem_filter.1 hl).2
  have h1 : ∑ y ∈ S, (2 * oddDart y.2 - 2) = 0 := sum_eq_zero fun y hy => by
    rw [(eq_one_of_cornerGap (hmem.1 hy)).1]
    rfl
  rw [sum_sub_distrib, ← mul_sum] at h1
  change ∑ y ∈ S, _ = _
  rw [sum_congr rfl fun y _ => faceTurn_eq y, sum_add_distrib, sum_sub_distrib,
    sum_add_distrib, ← mul_sum, hwind, hodd]
  linarith

include hK in
/-- **The turning of a closed braid** in which letters cross in every inner gap. -/
theorem isTurning_closureTurn :
    IsTurning (closureDiagram w).rotPerm (closureDiagram w).edgePerm (fun _ => -1)
      (closureTurn w) := by
  refine ⟨⟨(closureDiagram w).edge_edge, (closureDiagram w).edge_ne,
    (closureDiagram w).isGenusZero, fun z => ?_, closureTurn_closureEdge⟩, fun x => ?_⟩
  · obtain ⟨c, i⟩ := z
    rw [(closureDiagram w).cycleSum_crossing (σ := (closureDiagram w).rotPerm) fun _ => rfl]
    rfl
  · by_cases h0 : cornerGap (w.get x.1).1 x.2 = 0
    · exact Or.inl (cycleSum_left hK h0)
    · by_cases hl : cornerGap (w.get x.1).1 x.2 = Fin.last (n + 1)
      · exact Or.inr (cycleSum_right hK hl)
      · exact Or.inr (cycleSum_inner hK h0 hl)

end FurtherNotions.ColouredJones
