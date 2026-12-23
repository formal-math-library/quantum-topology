/-
The faces of the closure diagram of a braid word.
-/
import Canon.Braid.ClosureDiagram
import Canon.Lemmas.Braid.ClosureDiagram.Arcs
import Canon.Lemmas.Lescop.GapMatrix
import Canon.LinkPoly.ConwayPotential

/-!
# The faces of a closed braid

A dart of the closure diagram sees a corner in one gap, at a level of the word.  The gap and the
number of letters in that gap above this level, taken modulo the number of all such letters, are
the same along a face, and they tell the faces apart when every inner gap has a letter.

* `Lescop.faceLabel`, `Lescop.sameFace_iff_faceLabel`.
-/

namespace Lescop

open Braid Diagram LinkPoly

variable {n : ℕ}

/-- The number of letters among the first `t` whose crossing lies in the gap `g`. -/
def midsBefore (w : List (Fin (n + 1 - 1) × Bool)) (g : Fin (n + 2)) (t : ℕ) : ℕ :=
  (w.take t).countP fun a => midGap a.1 = g

/-- The number of letters whose crossing lies in the gap `g`. -/
def midCount (w : List (Fin (n + 1 - 1) × Bool)) (g : Fin (n + 2)) : ℕ :=
  midsBefore w g w.length

/-- The gap of a dart, the count of the letters in it above the dart, and, for a gap without
letters, the side of the dart. -/
def faceLabel (w : List (Fin (n + 1 - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    Fin (n + 2) × ℕ × Bool :=
  (cornerGap (w.get d.1).1 d.2,
    midsBefore w (cornerGap (w.get d.1).1 d.2) (d.1.val + if d.2 = 0 then 1 else 0) %
      midCount w (cornerGap (w.get d.1).1 d.2),
    decide (midCount w (cornerGap (w.get d.1).1 d.2) = 0 ∧ d.2 = 1))

variable {w : List (Fin (n + 1 - 1) × Bool)}

/-- The count one letter further down. -/
theorem midsBefore_succ (g : Fin (n + 2)) {t : ℕ} (ht : t < w.length) :
    midsBefore w g (t + 1) =
      midsBefore w g t + if midGap (w.get ⟨t, ht⟩).1 = g then 1 else 0 := by
  rw [midsBefore, midsBefore, List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
    List.countP_append, List.countP_singleton]
  simp

/-- The count grows along the word. -/
theorem midsBefore_mono (g : Fin (n + 2)) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ w.length) :
    midsBefore w g s ≤ midsBefore w g t := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => rw [midsBefore_succ g ht]; exact (ih (by omega)).trans (Nat.le_add_right _ _)

/-- The count stays where no letter lies in the gap. -/
theorem midsBefore_eq_of_forall (g : Fin (n + 2)) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ w.length)
    (h : ∀ m : Fin w.length, s ≤ m.val → m.val < t → midGap (w.get m).1 ≠ g) :
    midsBefore w g s = midsBefore w g t := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hs ih =>
    rw [midsBefore_succ g ht, if_neg (h ⟨t, by omega⟩ hs (Nat.lt_succ_self t)), add_zero]
    exact ih (by omega) fun m h1 h2 => h m h1 (by omega)

/-- A letter in a gap makes its count positive and is counted below the total. -/
theorem midsBefore_lt_midCount (j : Fin w.length) :
    midsBefore w (midGap (w.get j).1) j.val < midCount w (midGap (w.get j).1) := by
  have h := midsBefore_succ (midGap (w.get j).1) j.isLt
  rw [if_pos rfl] at h
  have := midsBefore_mono (midGap (w.get j).1) (Nat.succ_le_iff.2 j.isLt) le_rfl
  rw [midCount]
  rw [Nat.succ_eq_add_one, h] at this
  omega

/-- Two letters in one gap have different counts. -/
theorem midsBefore_injective {j k : Fin w.length} (hg : midGap (w.get j).1 = midGap (w.get k).1)
    (h : midsBefore w (midGap (w.get j).1) j.val = midsBefore w (midGap (w.get j).1) k.val) :
    j = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := midsBefore_succ (midGap (w.get j).1) j.isLt
    rw [if_pos rfl] at h1
    have := midsBefore_mono (midGap (w.get j).1) (s := j.val + 1) hlt k.isLt.le
    omega
  · have h1 := midsBefore_succ (midGap (w.get j).1) k.isLt
    rw [if_pos hg.symm] at h1
    have := midsBefore_mono (midGap (w.get j).1) (s := k.val + 1) hlt j.isLt.le
    omega

/-- From below a letter to above the next one at its position the count is the same modulo the
total. -/
theorem midsBefore_mod_cyclicNext (g : Fin (n + 2)) {p : ℕ}
    (himp : ∀ m : Fin w.length, midGap (w.get m).1 = g → Touches w p m) {j k : Fin w.length}
    (h : IsCyclicNext (Touches w p) j k) :
    midsBefore w g (j.val + 1) % midCount w g = midsBefore w g k.val % midCount w g := by
  obtain ⟨-, ⟨hlt, hbetween⟩ | ⟨-, hafter, hbefore⟩⟩ := h
  · rw [midsBefore_eq_of_forall g (t := k.val) hlt k.isLt.le fun m h1 h2 e =>
      hbetween m h1 h2 (himp m e)]
  · rw [midsBefore_eq_of_forall g (t := w.length) j.isLt le_rfl fun m h1 _ e =>
        hafter m h1 (himp m e),
      ← midsBefore_eq_of_forall g (s := 0) (t := k.val) (Nat.zero_le _) k.isLt.le
        fun m _ h2 e => hbefore m h2 (himp m e)]
    simp [midsBefore, midCount]

/-- The next dart along a face. -/
def faceNext (w : List (Fin (n + 1 - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    Fin w.length × ZMod 4 :=
  ((closureEdge w d).1, (closureEdge w d).2 + 1)

/-- The step along a face from a dart below a letter. -/
theorem faceStep_below {p : ℕ} {j k : Fin w.length} (hj : Touches w p j)
    (h : IsCyclicNext (Touches w p) j k) :
    faceNext w (j, dartAt w j p true) = (k, if p = (w.get k).1.val then 3 else 2) := by
  rw [faceNext, closureEdge_below hj h]
  unfold dartAt
  split_ifs <;> first | rfl | contradiction

/-- The step along a face from a dart above a letter. -/
theorem faceStep_above {p : ℕ} {j k : Fin w.length} (hj : Touches w p j)
    (h : IsCyclicNext (Touches w p) j k) :
    faceNext w (k, dartAt w k p false) = (j, if p = (w.get j).1.val then 0 else 1) := by
  rw [faceNext, closureEdge_above hj h]
  unfold dartAt
  split_ifs <;> first | rfl | contradiction

/-- The label does not change along a face. -/
theorem faceLabel_faceNext (d : Fin w.length × ZMod 4) :
    faceLabel w (faceNext w d) = faceLabel w d := by
  have n20 : (2 : ZMod 4) ≠ 0 := by decide
  have n21 : (2 : ZMod 4) ≠ 1 := by decide
  have n30 : (3 : ZMod 4) ≠ 0 := by decide
  have n31 : (3 : ZMod 4) ≠ 1 := by decide
  have n01 : (0 : ZMod 4) ≠ 1 := by decide
  have n10 : (1 : ZMod 4) ≠ 0 := by decide
  obtain ⟨p, j, k, hj, hjk, rfl | rfl⟩ := exists_below_or_above w d
  · rw [faceStep_below hj hjk]
    obtain ⟨g, hg⟩ : ∃ g : Fin (n + 2), g.val = p := ⟨⟨p, by
      have := (w.get j).1.isLt; unfold Touches at hj; omega⟩, rfl⟩
    have himp : ∀ m : Fin w.length, midGap (w.get m).1 = g → Touches w p m := fun m e => by
      subst e; exact Or.inr hg.symm
    have key := midsBefore_mod_cyclicNext g himp hjk
    have hsrc : faceLabel w (j, dartAt w j p true) =
        (g, midsBefore w g (j.val + 1) % midCount w g, false) := by
      rcases hj with hp | hp
      · rw [show dartAt w j p true = 3 from (if_pos hp).trans (if_pos rfl)]
        have hgap : cornerGap (w.get j).1 3 = g := Fin.ext (hp.symm.trans hg.symm)
        have hne : midGap (w.get j).1 ≠ g := fun e => by
          have := congrArg Fin.val e; simp only [midGap] at this; omega
        simp [-List.get_eq_getElem, faceLabel, hgap, n30, n31, midsBefore_succ g j.isLt, hne]
      · rw [show dartAt w j p true = 0 from (if_neg (by omega)).trans (if_pos rfl)]
        have hgap : cornerGap (w.get j).1 0 = g := Fin.ext (hp.symm.trans hg.symm)
        simp [-List.get_eq_getElem, faceLabel, hgap, n01]
    rw [hsrc, key]
    rcases hjk.1 with hp | hp
    · rw [if_pos hp]
      have hgap : cornerGap (w.get k).1 3 = g := Fin.ext (hp.symm.trans hg.symm)
      simp [-List.get_eq_getElem, faceLabel, hgap, n30, n31]
    · rw [if_neg (by omega)]
      have hgap : cornerGap (w.get k).1 2 = g := Fin.ext (hp.symm.trans hg.symm)
      simp [-List.get_eq_getElem, faceLabel, hgap, n20, n21]
  · rw [faceStep_above hj hjk]
    obtain ⟨g, hg⟩ : ∃ g : Fin (n + 2), g.val = p + 1 := ⟨⟨p + 1, by
      have := (w.get j).1.isLt; unfold Touches at hj; omega⟩, rfl⟩
    have himp : ∀ m : Fin w.length, midGap (w.get m).1 = g → Touches w p m := fun m e => by
      subst e; exact Or.inl (by simp only [midGap] at hg; omega)
    have key := midsBefore_mod_cyclicNext g himp hjk
    have hpos : ∀ m : Fin w.length, p = (w.get m).1.val → midCount w g ≠ 0 := fun m hp h0 => by
      have hm := midsBefore_lt_midCount m
      rw [show midGap (w.get m).1 = g from Fin.ext (by simp only [midGap]; omega), h0] at hm
      omega
    have htgt : faceLabel w (j, if p = (w.get j).1.val then 0 else 1) =
        (g, midsBefore w g (j.val + 1) % midCount w g, decide (midCount w g = 0)) := by
      rcases hj with hp | hp
      · rw [if_pos hp]
        have hgap : cornerGap (w.get j).1 0 = g :=
          Fin.ext (show (w.get j).1.val + 1 = g.val by omega)
        simp [-List.get_eq_getElem, faceLabel, hgap, n01, hpos j hp]
      · rw [if_neg (by omega)]
        have hgap : cornerGap (w.get j).1 1 = g :=
          Fin.ext (show (w.get j).1.val + 2 = g.val by omega)
        have hne : midGap (w.get j).1 ≠ g := fun e => by
          have := congrArg Fin.val e; simp only [midGap] at this; omega
        simp [-List.get_eq_getElem, faceLabel, hgap, n10, midsBefore_succ g j.isLt, hne]
    rw [htgt, key]
    rcases hjk.1 with hp | hp
    · rw [show dartAt w k p false = 2 from (if_pos hp).trans (if_neg Bool.false_ne_true)]
      have hgap : cornerGap (w.get k).1 2 = g :=
        Fin.ext (show (w.get k).1.val + 1 = g.val by omega)
      simp [-List.get_eq_getElem, faceLabel, hgap, n20, n21, hpos k hp]
    · rw [show dartAt w k p false = 1 from (if_neg (by omega)).trans (if_neg Bool.false_ne_true)]
      have hgap : cornerGap (w.get k).1 1 = g :=
        Fin.ext (show (w.get k).1.val + 2 = g.val by omega)
      simp [-List.get_eq_getElem, faceLabel, hgap, n10]

/-- Darts that see one face have one label. -/
theorem faceLabel_of_sameFace {d e : (closureDiagram w).Dart}
    (h : SameFace (closureDiagram w) d e) : faceLabel w d = faceLabel w e := by
  obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (ih ⟨m, rfl⟩).trans (faceLabel_faceNext _).symm

/-- A dart sees the face of the next one along the face. -/
theorem sameFace_faceNext (d : Fin w.length × ZMod 4) :
    SameFace (closureDiagram w) d (faceNext w d) :=
  ⟨1, by rw [zpow_one]; rfl⟩

/-- The letters at one position form one cycle. -/
theorem exists_nextLetterAt_pow {p : ℕ} {j k : Fin w.length} (hj : Touches w p j)
    (hk : Touches w p k) : ∃ m, (nextLetterAt w p ^ m) j = k :=
  ((List.Nodup.isCycleOn_formPerm (l := lettersAt w p)
      ((List.nodup_finRange _).filter _)).2 ((mem_lettersAt w p j).2 hj)
    ((mem_lettersAt w p k).2 hk)).exists_nat_pow_eq

/-- Down a gap from a left corner one meets the corner above a crossing. -/
theorem exists_sameFace_two_of_left {p : ℕ} : ∀ (m : ℕ) {j : Fin w.length},
    p = (w.get j).1.val → p = (w.get ((nextLetterAt w p ^ m) j)).1.val + 1 →
      ∃ l, (w.get l).1.val + 1 = p ∧ SameFace (closureDiagram w) (j, 3) (l, 2)
  | 0, j, h1, h2 => absurd h2 (by simp only [pow_zero, Equiv.Perm.one_apply]; omega)
  | m + 1, j, h1, h2 => by
    have hnext := isCyclicNext_nextLetterAt w (p := p) (j := j) (Or.inl h1)
    have hs := sameFace_faceNext (w := w) (j, dartAt w j p true)
    rw [faceStep_below (Or.inl h1) hnext,
      show dartAt w j p true = 3 from by simp [dartAt, h1]] at hs
    rw [pow_succ, Equiv.Perm.mul_apply] at h2
    rcases hnext.1 with hk | hk
    · rw [if_pos hk] at hs
      obtain ⟨l, hl, hl'⟩ := exists_sameFace_two_of_left m hk h2
      exact ⟨l, hl, hs.trans hl'⟩
    · rw [if_neg (by omega)] at hs
      exact ⟨_, hk.symm, hs⟩

/-- Up a gap from a right corner one meets the corner below a crossing. -/
theorem exists_sameFace_zero_of_right {p : ℕ} : ∀ (m : ℕ) {j : Fin w.length},
    p = (w.get j).1.val → p = (w.get ((nextLetterAt w p ^ m) j)).1.val + 1 →
      ∃ l, (w.get l).1.val = p ∧
        SameFace (closureDiagram w) ((nextLetterAt w p ^ m) j, 1) (l, 0)
  | 0, j, h1, h2 => absurd h2 (by simp only [pow_zero, Equiv.Perm.one_apply]; omega)
  | m + 1, j, h1, h2 => by
    have ht : ∀ r, Touches w p ((nextLetterAt w p ^ r) j) := fun r => by
      induction r with
      | zero => exact Or.inl h1
      | succ r ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (isCyclicNext_nextLetterAt w ih).1
    rw [pow_succ', Equiv.Perm.mul_apply] at h2 ⊢
    set x := (nextLetterAt w p ^ m) j with hx
    have hs := sameFace_faceNext (w := w)
      (nextLetterAt w p x, dartAt w (nextLetterAt w p x) p false)
    rw [faceStep_above (ht m) (isCyclicNext_nextLetterAt w (ht m)),
      show dartAt w (nextLetterAt w p x) p false = 1 from
        (if_neg (by omega)).trans (if_neg Bool.false_ne_true)] at hs
    rcases ht m with hk | hk
    · rw [if_pos hk] at hs
      exact ⟨_, hk.symm, hs⟩
    · rw [if_neg (by omega)] at hs
      obtain ⟨l, hl, hl'⟩ := exists_sameFace_zero_of_right m h1 hk
      exact ⟨l, hl, hs.trans hl'⟩

/-- The four corners. -/
theorem zmod_four_cases : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

/-- In an inner gap with a letter every face goes through the corner above a crossing. -/
theorem exists_sameFace_two (hK : ∀ g : Fin (n + 2), g ≠ 0 → g ≠ Fin.last (n + 1) →
    midCount w g ≠ 0) (d : Fin w.length × ZMod 4)
    (h0 : cornerGap (w.get d.1).1 d.2 ≠ 0)
    (hl : cornerGap (w.get d.1).1 d.2 ≠ Fin.last (n + 1)) :
    ∃ l, SameFace (closureDiagram w) d (l, 2) := by
  have hex : ∃ l : Fin w.length, midGap (w.get l).1 = cornerGap (w.get d.1).1 d.2 := by
    by_contra hcon
    refine hK _ h0 hl (Eq.symm ?_)
    rw [midCount, ← midsBefore_eq_of_forall _ (Nat.zero_le _) le_rfl
      fun m _ _ e => hcon ⟨m, e⟩]
    simp [midsBefore]
  obtain ⟨l, hl'⟩ := hex
  have hl2 : (w.get l).1.val + 1 = (cornerGap (w.get d.1).1 d.2).val := congrArg Fin.val hl'
  obtain ⟨j, k⟩ := d
  -- a dart below a crossing in its gap
  have hzero : ∀ j : Fin w.length, ∃ l, SameFace (closureDiagram w) (j, 0) (l, 2) := by
    intro j
    set p := (w.get j).1.val + 1 with hp
    have hj : Touches w p j := Or.inr hp
    have hnext := isCyclicNext_nextLetterAt w hj
    have hs := sameFace_faceNext (w := w) (j, dartAt w j p true)
    rw [faceStep_below hj hnext, show dartAt w j p true = 0 from by simp [dartAt, hp]] at hs
    rcases hnext.1 with hk | hk
    · rw [if_pos hk] at hs
      obtain ⟨m, hm⟩ := exists_nextLetterAt_pow hnext.1 hj
      obtain ⟨l, -, h⟩ := exists_sameFace_two_of_left m hk (by rw [hm])
      exact ⟨l, hs.trans h⟩
    · rw [if_neg (by omega)] at hs
      exact ⟨_, hs⟩
  obtain rfl | rfl | rfl | rfl := zmod_four_cases k
  · exact hzero j
  · set p := (w.get j).1.val + 1 with hp
    have hl3 : (w.get l).1.val = p := by
      have h' : (w.get l).1.val + 1 = (w.get j).1.val + 2 := hl2
      omega
    obtain ⟨m, hm⟩ := exists_nextLetterAt_pow (p := p) (Or.inl hl3.symm) (Or.inr hp)
    obtain ⟨l', -, h⟩ := exists_sameFace_zero_of_right m hl3.symm (by rw [hm])
    rw [hm] at h
    obtain ⟨l'', h''⟩ := hzero l'
    exact ⟨l'', h.trans h''⟩
  · exact ⟨j, Equiv.Perm.SameCycle.refl _ _⟩
  · set p := (w.get j).1.val with hp
    have hl3 : (w.get l).1.val + 1 = p := hl2
    obtain ⟨m, hm⟩ := exists_nextLetterAt_pow (p := p) (Or.inl hp) (Or.inr hl3.symm)
    obtain ⟨l', -, h⟩ := exists_sameFace_two_of_left m hp (by rw [hm]; exact hl3.symm)
    exact ⟨l', h⟩

/-- **The labels tell the faces apart** when every inner gap has a letter. -/
theorem sameFace_iff_faceLabel (hK : ∀ g : Fin (n + 2), g ≠ 0 → g ≠ Fin.last (n + 1) →
    midCount w g ≠ 0) (d e : Fin w.length × ZMod 4) :
    SameFace (closureDiagram w) d e ↔ faceLabel w d = faceLabel w e := by
  refine ⟨faceLabel_of_sameFace, fun h => ?_⟩
  have hg : cornerGap (w.get d.1).1 d.2 = cornerGap (w.get e.1).1 e.2 := congrArg Prod.fst h
  by_cases h0 : cornerGap (w.get d.1).1 d.2 = 0
  · have key : ∀ x : Fin w.length × ZMod 4, cornerGap (w.get x.1).1 x.2 = 0 →
        x.2 = 3 ∧ Touches w 0 x.1 := by
      rintro ⟨j, k⟩ hx
      have hv := congrArg Fin.val hx
      obtain rfl | rfl | rfl | rfl := zmod_four_cases k
      · exact absurd (show (w.get j).1.val + 1 = 0 from hv) (by omega)
      · exact absurd (show (w.get j).1.val + 2 = 0 from hv) (by omega)
      · exact absurd (show (w.get j).1.val + 1 = 0 from hv) (by omega)
      · exact ⟨rfl, Or.inl (show (w.get j).1.val = 0 from hv).symm⟩
    obtain ⟨hd, hd'⟩ := key d h0
    obtain ⟨he, he'⟩ := key e (hg ▸ h0)
    obtain ⟨m, hm⟩ := exists_nextLetterAt_pow hd' he'
    have hchain : ∀ r, Touches w 0 ((nextLetterAt w 0 ^ r) d.1) ∧
        SameFace (closureDiagram w) d ((nextLetterAt w 0 ^ r) d.1, 3) := fun r => by
      induction r with
      | zero => exact ⟨hd', by rw [← hd]; exact Equiv.Perm.SameCycle.refl _ _⟩
      | succ r ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hnext := isCyclicNext_nextLetterAt w ih.1
        have hs := sameFace_faceNext (w := w)
          ((nextLetterAt w 0 ^ r) d.1, dartAt w ((nextLetterAt w 0 ^ r) d.1) 0 true)
        rw [faceStep_below ih.1 hnext] at hs
        rcases ih.1 with h1 | h1
        swap
        · omega
        rcases hnext.1 with h2 | h2
        swap
        · omega
        rw [if_pos h2, show dartAt w ((nextLetterAt w 0 ^ r) d.1) 0 true = 3 from
          (if_pos h1).trans (if_pos rfl)] at hs
        exact ⟨hnext.1, ih.2.trans hs⟩
    have := (hchain m).2
    rwa [hm, ← he] at this
  by_cases hl : cornerGap (w.get d.1).1 d.2 = Fin.last (n + 1)
  · have key : ∀ x : Fin w.length × ZMod 4, cornerGap (w.get x.1).1 x.2 = Fin.last (n + 1) →
        x.2 = 1 ∧ Touches w n x.1 := by
      rintro ⟨j, k⟩ hx
      have hv := congrArg Fin.val hx
      have hlt := (w.get j).1.isLt
      obtain rfl | rfl | rfl | rfl := zmod_four_cases k
      · exact absurd (show (w.get j).1.val + 1 = n + 1 from hv) (by omega)
      · have h' : (w.get j).1.val + 2 = n + 1 := hv
        exact ⟨rfl, Or.inr (show n = (w.get j).1.val + 1 by omega)⟩
      · exact absurd (show (w.get j).1.val + 1 = n + 1 from hv) (by omega)
      · exact absurd (show (w.get j).1.val = n + 1 from hv) (by omega)
    obtain ⟨hd, hd'⟩ := key d hl
    obtain ⟨he, he'⟩ := key e (hg ▸ hl)
    obtain ⟨m, hm⟩ := exists_nextLetterAt_pow he' hd'
    have hchain : ∀ r, Touches w n ((nextLetterAt w n ^ r) e.1) ∧
        SameFace (closureDiagram w) ((nextLetterAt w n ^ r) e.1, 1) e := fun r => by
      induction r with
      | zero => exact ⟨he', by rw [← he]; exact Equiv.Perm.SameCycle.refl _ _⟩
      | succ r ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        set x := (nextLetterAt w n ^ r) e.1
        have hnext := isCyclicNext_nextLetterAt w ih.1
        have hs := sameFace_faceNext (w := w)
          (nextLetterAt w n x, dartAt w (nextLetterAt w n x) n false)
        rw [faceStep_above ih.1 hnext] at hs
        have hlt := (w.get x).1.isLt
        have hlt' := (w.get (nextLetterAt w n x)).1.isLt
        rw [if_neg (by omega),
          show dartAt w (nextLetterAt w n x) n false = 1 from
            (if_neg (by omega)).trans (if_neg Bool.false_ne_true)] at hs
        exact ⟨hnext.1, hs.trans ih.2⟩
    have := (hchain m).2
    rwa [hm, ← hd] at this
  obtain ⟨l, hdl⟩ := exists_sameFace_two hK d h0 hl
  obtain ⟨l', hel⟩ := exists_sameFace_two hK e (hg ▸ h0) (hg ▸ hl)
  have he : faceLabel w (l, 2) = faceLabel w (l', 2) :=
    ((faceLabel_of_sameFace hdl).symm.trans h).trans (faceLabel_of_sameFace hel)
  have hgl : midGap (w.get l).1 = midGap (w.get l').1 := congrArg Prod.fst he
  have hc := congrArg (fun x => x.2.1) he
  simp only [faceLabel, show (2 : ZMod 4) ≠ 0 from by decide, if_false, add_zero] at hc
  rw [show cornerGap (w.get l).1 2 = midGap (w.get l).1 from rfl,
    show cornerGap (w.get l').1 2 = midGap (w.get l').1 from rfl,
    Nat.mod_eq_of_lt (midsBefore_lt_midCount l), Nat.mod_eq_of_lt (midsBefore_lt_midCount l'),
    ← hgl] at hc
  obtain rfl := midsBefore_injective hgl hc
  exact hdl.trans hel.symm

end Lescop
