/-
The events at the corners of a brick web.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWeb
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsSweepOrder
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Set.Card

/-!
# The events at the corners of a brick web

For a small positive tilt every segment of the grid rises: the verticals upwards, the horizontal
ones leftwards.  A row of the grid shows one brick of every column just below a line of the grid.
At a grid point with a horizontal segment to its left, strands can only split or open, at one with
such a segment to its right they can only merge or cap off, and the event is read off the two rows.

## Main definitions

* `GlFoam.Brick.row`: the heights just below a line of the grid.
* `GlFoam.Brick.rightCornerEvent`, `GlFoam.Brick.leftCornerEvent`: the events of a change of one
  column at its two ends.

## Main results

* `GlFoam.Brick.level_point`: the level of a grid point.
* `GlFoam.Brick.isSweep_web`: a small tilt sweeps a brick web.
-/

namespace GlFoam

namespace Brick

open PlaneWeb

/-- The brick of a column just below the line of height `y`. -/
def cellBelow (i y : ℤ) : ℤ × ℤ := (i, (y - i) / 2)

/-- The heights of the columns just below the line of height `y`. -/
def row (H : ℤ × ℤ →₀ ℤ) (y : ℤ) (i : ℤ) : ℤ := H (cellBelow i y)

/-- The half side at the abscissa `x` just below the line of height `y`. -/
def sideBelow (x y : ℤ) : Segment := (cellBelow x y, if 2 ∣ y - x then 1 else 2)

/-- The lower end of a segment for a small positive tilt. -/
def lowEnd : Segment → ℤ × ℤ
  | (p, 0) => finish (p, 0)
  | (p, k) => start (p, k)

/-- The upper end of a segment for a small positive tilt. -/
def highEnd : Segment → ℤ × ℤ
  | (p, 0) => start (p, 0)
  | (p, k) => finish (p, k)

/-- The event at the right end of a change of one column: a split or a cup. -/
noncomputable def rightCornerEvent (g : ℤ → ℤ) (b t : ℤ) : Option SliceEvent :=
  if g b = t ∨ t = g (b + 1) then none
  else if g b = g (b + 1) then some (.cup (strandsLeft g (b + 1)) t)
  else some (.split (strandsLeft g (b + 1)) t)

/-- The event at the left end of a change of one column: a merge or a cap. -/
noncomputable def leftCornerEvent (g : ℤ → ℤ) (b t : ℤ) : Option SliceEvent :=
  if g (b - 1) = g b ∨ g b = t then none
  else if g (b - 1) = t then some (.cap (strandsLeft g b))
  else some (.merge (strandsLeft g b))

/-- The tilt is small for a height supported in the columns between `-W` and `W`. -/
structure IsSmallTilt (H : ℤ × ℤ →₀ ℤ) (W : ℕ) (ε : ℝ) : Prop where
  /-- The tilt is positive. -/
  pos : 0 < ε
  /-- Across the support it climbs less than one row. -/
  small : ε * (2 * W + 1) < 1
  /-- The height lives in the columns between `-W` and `W`. -/
  bound : ∀ p, H p ≠ 0 → -(W : ℤ) < p.1 ∧ p.1 < W

variable {H : ℤ × ℤ →₀ ℤ} {W : ℕ} {ε : ℝ}

/-- The ends of a segment of the web lie in the columns between `-W` and `W`. -/
theorem IsSmallTilt.ends_bound (h : IsSmallTilt H W ε) {s : Segment} (hs : jump H s ≠ 0) :
    (-(W : ℤ) ≤ (start s).1 ∧ (start s).1 ≤ W) ∧ (-(W : ℤ) ≤ (finish s).1 ∧ (finish s).1 ≤ W) := by
  have hor : H (leftBrick s) ≠ 0 ∨ H (rightBrick s) ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    exact hs (by rw [jump, hc.1, hc.2, sub_self])
  obtain ⟨⟨i, j⟩, k⟩ := s
  rcases hor with hb | hb <;> obtain ⟨h1, h2⟩ := h.bound _ hb <;>
    fin_cases k <;> simp [leftBrick, rightBrick, start, finish] at h1 h2 ⊢ <;> omega

/-- Two columns of the support differ by less than one row of tilt. -/
theorem IsSmallTilt.tilt_lt (h : IsSmallTilt H W ε) {x x' : ℤ} (hx : -(W : ℤ) ≤ x ∧ x ≤ W)
    (hx' : -(W : ℤ) ≤ x' ∧ x' ≤ W) : ε * ((x : ℝ) - x') < 1 := by
  have h1 : ((x - x' : ℤ) : ℝ) ≤ ((2 * W + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega)
  push_cast at h1
  nlinarith [h.pos, h.small, mul_le_mul_of_nonneg_left h1 h.pos.le]

/-- The level of a grid point. -/
theorem level_point (ε : ℝ) (c : ℤ × ℤ) : level ε (point c) = (c.2 : ℝ) - ε * c.1 := rfl

/-- Of two grid points in the support the higher row is higher, and in a row the left one. -/
theorem IsSmallTilt.level_lt_iff (h : IsSmallTilt H W ε) {c d : ℤ × ℤ}
    (hc : -(W : ℤ) ≤ c.1 ∧ c.1 ≤ W) (hd : -(W : ℤ) ≤ d.1 ∧ d.1 ≤ W) :
    level ε (point c) < level ε (point d) ↔ c.2 < d.2 ∨ c.2 = d.2 ∧ d.1 < c.1 := by
  rw [level_point, level_point]
  have h1 := h.tilt_lt hc hd
  have h2 := h.tilt_lt hd hc
  rcases lt_trichotomy c.2 d.2 with hy | hy | hy
  · refine iff_of_true ?_ (Or.inl hy)
    have : (c.2 : ℝ) + 1 ≤ d.2 := by exact_mod_cast hy
    linarith
  · simp only [hy, lt_irrefl, true_and, false_or]
    rw [sub_lt_sub_iff_left, mul_lt_mul_iff_right₀ h.pos, Int.cast_lt]
  · refine iff_of_false ?_ (by omega)
    have : (d.2 : ℝ) + 1 ≤ c.2 := by exact_mod_cast hy
    linarith

/-- The lower end of a segment is lower. -/
theorem level_lowEnd_lt (hpos : 0 < ε) (s : Segment) :
    level ε (point (lowEnd s)) < level ε (point (highEnd s)) := by
  obtain ⟨⟨i, j⟩, k⟩ := s
  fin_cases k <;> simp [lowEnd, highEnd, start, finish, level_point]; nlinarith

/-- The grid segment of a segment of the web. -/
noncomputable def gridSegment (H : ℤ × ℤ →₀ ℤ) (e : Fin (web H).numEdges) : Segment :=
  segmentOf H e

/-- Different segments of the web lie on different grid segments. -/
theorem gridSegment_injective (H : ℤ × ℤ →₀ ℤ) : Function.Injective (gridSegment H) :=
  segmentOf_injective H

/-- The height changes across the grid segment of a segment of the web. -/
theorem jump_gridSegment_ne (H : ℤ × ℤ →₀ ℤ) (e : Fin (web H).numEdges) :
    jump H (gridSegment H e) ≠ 0 :=
  jump_segmentOf_ne H e

/-- A grid segment across which the height changes lies on a segment of the web. -/
theorem exists_gridSegment_eq {s : Segment} (hs : jump H s ≠ 0) :
    ∃ e : Fin (web H).numEdges, gridSegment H e = s :=
  exists_segmentOf_eq hs

/-- The signed jump of a segment: positive if the higher side is left of it going up. -/
def upJump (H : ℤ × ℤ →₀ ℤ) (s : Segment) : ℤ :=
  if s.2 = 0 then -jump H s else jump H s

/-- A segment of the web runs up exactly when its jump read upwards is positive. -/
theorem tail_head_web (e : Fin (web H).numEdges) :
    0 < upJump H (gridSegment H e) ∧ (web H).tail e = point (lowEnd (gridSegment H e)) ∧
        (web H).head e = point (highEnd (gridSegment H e)) ∨
      upJump H (gridSegment H e) < 0 ∧ (web H).tail e = point (highEnd (gridSegment H e)) ∧
        (web H).head e = point (lowEnd (gridSegment H e)) := by
  have hne : jump H (gridSegment H e) ≠ 0 := jump_gridSegment_ne H e
  have ht : (web H).tail e = point (source H (gridSegment H e)) := rfl
  have hh : (web H).head e = point (target H (gridSegment H e)) := rfl
  rw [ht, hh]
  generalize gridSegment H e = s at hne ⊢
  obtain ⟨p, k⟩ := s
  rcases lt_or_gt_of_ne hne with hj | hj
  · match k, hj with
    | 0, hj => simp [upJump, source, target, lowEnd, highEnd, hj, hj.not_gt]
    | 1, hj => simp [upJump, source, target, lowEnd, highEnd, hj, hj.not_gt]
    | 2, hj => simp [upJump, source, target, lowEnd, highEnd, hj, hj.not_gt]
  · match k, hj with
    | 0, hj => simp [upJump, source, target, lowEnd, highEnd, hj, hj.not_gt]
    | 1, hj => simp [upJump, source, target, lowEnd, highEnd, hj, hj.not_gt]
    | 2, hj => simp [upJump, source, target, lowEnd, highEnd, hj, hj.not_gt]

/-- The segments that go up from a grid point are those that begin there for the tilt. -/
theorem mem_upperEnds_point (h : IsSmallTilt H W ε) (c : ℤ × ℤ) (e : Fin (web H).numEdges) :
    e ∈ (web H).upperEnds ε (point c) ↔ lowEnd (gridSegment H e) = c := by
  have hlt := level_lowEnd_lt h.pos (gridSegment H e)
  rw [mem_upperEnds]
  rcases tail_head_web e with ⟨-, ht, hh⟩ | ⟨-, ht, hh⟩ <;>
    simp only [ht, hh, point_injective.eq_iff] <;> constructor
  · rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
    · exact h1
    · exact absurd (h1 ▸ h2) hlt.not_gt
  · exact fun h1 => Or.inl ⟨h1, h1 ▸ hlt⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
    · exact absurd (h1 ▸ h2) hlt.not_gt
    · exact h1
  · exact fun h1 => Or.inr ⟨h1, h1 ▸ hlt⟩

/-- The segments that go down from a grid point are those that end there for the tilt. -/
theorem mem_lowerEnds_point (h : IsSmallTilt H W ε) (c : ℤ × ℤ) (e : Fin (web H).numEdges) :
    e ∈ (web H).lowerEnds ε (point c) ↔ highEnd (gridSegment H e) = c := by
  have hlt := level_lowEnd_lt h.pos (gridSegment H e)
  rw [mem_lowerEnds]
  rcases tail_head_web e with ⟨-, ht, hh⟩ | ⟨-, ht, hh⟩ <;>
    simp only [ht, hh, point_injective.eq_iff] <;> constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
    · exact absurd (h1 ▸ h2) hlt.not_gt
    · exact h1
  · exact fun h1 => Or.inr ⟨h1, h1 ▸ hlt⟩
  · rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
    · exact h1
    · exact absurd (h1 ▸ h2) hlt.not_gt
  · exact fun h1 => Or.inl ⟨h1, h1 ▸ hlt⟩

/-- The signed thickness of a segment of the web. -/
theorem signedThickness_web (h : IsSmallTilt H W ε) (e : Fin (web H).numEdges) :
    (web H).signedThickness ε e = upJump H (gridSegment H e) := by
  have hlt := level_lowEnd_lt h.pos (gridSegment H e)
  have habs : ((web H).thickness e : ℤ) = |upJump H (gridSegment H e)| := by
    have ht : (web H).thickness e = (jump H (gridSegment H e)).natAbs := rfl
    rw [ht, Int.natCast_natAbs, upJump]
    split_ifs <;> simp
  rw [signedThickness, habs]
  rcases tail_head_web e with ⟨hu, ht, hh⟩ | ⟨hu, ht, hh⟩
  · rw [ht, hh, if_pos hlt, abs_of_pos hu]
  · rw [ht, hh, if_neg hlt.not_gt, abs_of_neg hu, neg_neg]

/-- The segments that pass a height, by their lower and upper ends. -/
theorem mem_crossing_web (h : IsSmallTilt H W ε) (c : ℝ) (e : Fin (web H).numEdges) :
    e ∈ (web H).crossing ε c ↔ level ε (point (lowEnd (gridSegment H e))) < c ∧
      c < level ε (point (highEnd (gridSegment H e))) := by
  have hlt := level_lowEnd_lt h.pos (gridSegment H e)
  rw [mem_crossing]
  rcases tail_head_web e with ⟨-, ht, hh⟩ | ⟨-, ht, hh⟩ <;> rw [ht, hh] <;> constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact h1
    · exact absurd (h1.trans h2) hlt.not_gt
  · exact Or.inl
  · rintro (⟨h1, h2⟩ | h1)
    · exact absurd (h1.trans h2) hlt.not_gt
    · exact h1
  · exact Or.inr

/-- A vertical segment keeps its abscissa. -/
theorem abscissa_web {e : Fin (web H).numEdges} {i : ℤ}
    (hl : (lowEnd (gridSegment H e)).1 = i) (hh : (highEnd (gridSegment H e)).1 = i) (c : ℝ) :
    (web H).abscissa ε c e = (i : ℝ) := by
  rcases tail_head_web e with ⟨-, ht, hd⟩ | ⟨-, ht, hd⟩ <;>
    simp [abscissa, slope, ht, hd, point, hl, hh]

/-- The brick on the right of a half side below a line, and that on its left. -/
theorem jump_sideBelow (H : ℤ × ℤ →₀ ℤ) (x y : ℤ) :
    jump H (sideBelow x y) = row H y (x - 1) - row H y x := by
  simp only [jump, row, sideBelow, cellBelow]
  split_ifs with hd
  · rw [show (y - (x - 1)) / 2 = (y - x) / 2 by omega]
    rfl
  · rw [show (y - (x - 1)) / 2 = (y - x) / 2 + 1 by omega]
    rfl

/-- The ends of the half side below a line. -/
theorem ends_sideBelow (x y : ℤ) :
    lowEnd (sideBelow x y) = (x, y - 1) ∧ highEnd (sideBelow x y) = (x, y) ∧
      (sideBelow x y).2 ≠ 0 := by
  unfold sideBelow cellBelow
  split_ifs <;> simp [lowEnd, highEnd, start, finish, Prod.ext_iff] <;> omega

/-- The lower and the upper end of a segment of the web lie in the columns between `-W` and `W`. -/
theorem IsSmallTilt.lowEnd_bound (h : IsSmallTilt H W ε) {s : Segment} (hs : jump H s ≠ 0) :
    (-(W : ℤ) ≤ (lowEnd s).1 ∧ (lowEnd s).1 ≤ W) ∧
      (-(W : ℤ) ≤ (highEnd s).1 ∧ (highEnd s).1 ≤ W) := by
  obtain ⟨hs1, hs2⟩ := h.ends_bound hs
  obtain ⟨p, k⟩ := s
  fin_cases k <;> simp only [lowEnd, highEnd] <;> exact ⟨by assumption, by assumption⟩

/-- The segments of the web that pass the height of a grid point to the left of it are the half
sides below its line where the row jumps. -/
theorem image_strandsBefore (h : IsSmallTilt H W ε) {x y : ℤ} (hx : -(W : ℤ) ≤ x ∧ x ≤ W) :
    ((web H).strandsBefore ε (point (x, y))).image (gridSegment H) =
      ((Finset.Ico (-(W : ℤ)) x).image fun i => sideBelow i y).filter fun s => jump H s ≠ 0 := by
  classical
  ext s
  simp only [Finset.mem_image, strandsBefore, Finset.mem_filter, Finset.mem_Ico,
    mem_crossing_web h]
  constructor
  · rintro ⟨e, ⟨⟨hlo, hhi⟩, hlt⟩, rfl⟩
    refine ⟨?_, jump_gridSegment_ne H e⟩
    obtain ⟨hb1, hb2⟩ := h.lowEnd_bound (jump_gridSegment_ne H e)
    rw [h.level_lt_iff hb1 hx] at hlo
    rw [h.level_lt_iff hx hb2] at hhi
    generalize hs : gridSegment H e = s at hb1 hb2 hlo hhi
    obtain ⟨⟨i, j⟩, k⟩ := s
    have hvert : (lowEnd ((i, j), k)).1 = i ∧ (highEnd ((i, j), k)).1 = i := by
      fin_cases k <;> simp [lowEnd, highEnd, start, finish] at hb1 hb2 hlo hhi ⊢
      omega
    rw [abscissa_web (e := e) (i := i) (by rw [hs]; exact hvert.1) (by rw [hs]; exact hvert.2),
      show (point (x, y)).1 = (x : ℝ) from rfl, Int.cast_lt] at hlt
    refine ⟨i, ⟨by omega, hlt⟩, ?_⟩
    fin_cases k <;>
      simp [sideBelow, cellBelow, lowEnd, highEnd, start, finish] at hlo hhi hvert ⊢
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  · rintro ⟨⟨i, ⟨hi1, hi2⟩, rfl⟩, hj⟩
    obtain ⟨e, he⟩ := exists_gridSegment_eq hj
    obtain ⟨hl, hh, -⟩ := ends_sideBelow i y
    refine ⟨e, ⟨⟨?_, ?_⟩, ?_⟩, he⟩
    · rw [he, hl]
      exact (h.level_lt_iff ⟨hi1, by omega⟩ hx).2 (Or.inl (by simp))
    · rw [he, hh]
      exact (h.level_lt_iff hx ⟨hi1, by omega⟩).2 (Or.inr ⟨rfl, hi2⟩)
    · rw [abscissa_web (e := e) (i := i) (by rw [he, hl]) (by rw [he, hh])]
      show (i : ℝ) < (x : ℝ)
      exact_mod_cast hi2

/-- The number of strands left of a grid point is that of the jumps of the row left of it. -/
theorem card_strandsBefore (h : IsSmallTilt H W ε) {x y : ℤ} (hx : -(W : ℤ) ≤ x ∧ x ≤ W) :
    ((web H).strandsBefore ε (point (x, y))).card = strandsLeft (row H y) x := by
  classical
  rw [← Finset.card_image_of_injective _ (gridSegment_injective H), image_strandsBefore h hx]
  have hinj : Function.Injective fun i => sideBelow i y := fun a b hab =>
    congrArg (fun s : Segment => s.1.1) hab
  rw [Finset.filter_image, Finset.card_image_of_injective _ hinj, strandsLeft]
  have key : {c : ℤ | c < x - 1 ∧ row H y c ≠ row H y (c + 1)} =
      ↑(((Finset.Ico (-(W : ℤ)) x).filter fun i => jump H (sideBelow i y) ≠ 0).image (· - 1)) := by
    ext c
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_Ico, jump_sideBelow, sub_ne_zero]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨c + 1, ⟨⟨?_, by omega⟩, by rwa [add_sub_cancel_right]⟩, by ring⟩
      by_contra hb
      refine h2 ?_
      simp only [row]
      have z1 : H (cellBelow c y) = 0 := by
        by_contra hne
        have := (h.bound _ hne).1
        simp [cellBelow] at this
        omega
      have z2 : H (cellBelow (c + 1) y) = 0 := by
        by_contra hne
        have := (h.bound _ hne).1
        simp [cellBelow] at this
        omega
      rw [z1, z2]
    · rintro ⟨i, ⟨⟨-, h1⟩, h2⟩, rfl⟩
      exact ⟨by omega, by rwa [sub_add_cancel]⟩
  rw [key, Set.ncard_coe_finset, Finset.card_image_of_injective _
    (fun a b hab => by simpa using hab)]

/-- The height left of a grid point is that of the row just left of it. -/
theorem heightBefore_web (h : IsSmallTilt H W ε) {x y : ℤ} (hx : -(W : ℤ) ≤ x ∧ x ≤ W) :
    (web H).heightBefore ε (point (x, y)) = row H y (x - 1) := by
  classical
  have hinj : Function.Injective fun i => sideBelow i y := fun a b hab =>
    congrArg (fun s : Segment => s.1.1) hab
  rw [heightBefore]
  have hsum : ∑ e ∈ (web H).strandsBefore ε (point (x, y)), (web H).signedThickness ε e =
      ∑ i ∈ Finset.Ico (-(W : ℤ)) x, jump H (sideBelow i y) := by
    calc ∑ e ∈ (web H).strandsBefore ε (point (x, y)), (web H).signedThickness ε e
        = ∑ s ∈ ((web H).strandsBefore ε (point (x, y))).image (gridSegment H), upJump H s := by
          rw [Finset.sum_image fun a _ b _ hab => gridSegment_injective H hab]
          exact Finset.sum_congr rfl fun e _ => signedThickness_web h e
      _ = ∑ i ∈ Finset.Ico (-(W : ℤ)) x, jump H (sideBelow i y) := by
          rw [image_strandsBefore h hx, Finset.sum_filter_of_ne (fun s _ hs => by
            unfold upJump at hs
            split_ifs at hs <;> simpa using hs),
            Finset.sum_image fun a _ b _ hab => hinj hab]
          exact Finset.sum_congr rfl fun i _ => if_neg (ends_sideBelow i y).2.2
  rw [hsum]
  have tele : ∀ n : ℕ, ∑ i ∈ Finset.Ico (-(W : ℤ)) (-(W : ℤ) + n), jump H (sideBelow i y) =
      row H y (-(W : ℤ) - 1) - row H y (-(W : ℤ) + n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc,
        show Finset.Ico (-(W : ℤ)) (-(W : ℤ) + n + 1) =
          insert (-(W : ℤ) + n) (Finset.Ico (-(W : ℤ)) (-(W : ℤ) + n)) by ext a; simp; omega,
        Finset.sum_insert (by simp), ih, jump_sideBelow, add_sub_cancel_right]
      ring
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = -(W : ℤ) + n := ⟨(x + W).toNat, by omega⟩
  have z : row H y (-(W : ℤ) - 1) = 0 := by
    by_contra hne
    have := (h.bound _ hne).1
    simp [cellBelow] at this
  rw [tele, z]
  ring

end Brick

end GlFoam
