/-
The events of a brick web, corner by corner.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsBrickCorner

/-!
# The events of a brick web

Whether a grid point has a horizontal segment to its left or to its right depends on the parity of
its coordinates; in either case its event is that of the two rows there.

## Main results

* `GlFoam.Brick.eventAt_even`, `GlFoam.Brick.eventAt_odd`: the event at a grid point.
* `GlFoam.Brick.isSweep_web`: a small tilt sweeps a brick web.
-/

namespace GlFoam

namespace Brick

open PlaneWeb

variable {H : ℤ × ℤ →₀ ℤ} {W : ℕ} {ε : ℝ}

/-- The segments that begin at a grid point from which a horizontal segment leads left. -/
theorem lowEnd_eq_even {x y : ℤ} (hy : 2 ∣ y - x) (s : Segment) :
    (lowEnd s = (x, y) ↔ s = ((x - 1, (y - x) / 2 + 1), 0) ∨ s = ((x, (y - x) / 2), 2)) ∧
      (highEnd s = (x, y) ↔ s = ((x, (y - x) / 2), 1)) := by
  obtain ⟨⟨i, j⟩, k⟩ := s
  fin_cases k <;> simp [lowEnd, highEnd, start, finish, Prod.ext_iff] <;> omega

/-- The segments that end at a grid point from which a horizontal segment leads right. -/
theorem lowEnd_eq_odd {x y : ℤ} (hy : ¬2 ∣ y - x) (s : Segment) :
    (lowEnd s = (x, y) ↔ s = ((x, (y - x + 1) / 2), 1)) ∧
      (highEnd s = (x, y) ↔
        s = ((x, (y - x + 1) / 2), 0) ∨ s = ((x, (y - x + 1) / 2 - 1), 2)) := by
  obtain ⟨⟨i, j⟩, k⟩ := s
  fin_cases k <;> simp [lowEnd, highEnd, start, finish, Prod.ext_iff] <;> omega

/-- The three jumps at a grid point from which a horizontal segment leads left. -/
theorem jumps_even (H : ℤ × ℤ →₀ ℤ) {x y : ℤ} (hy : 2 ∣ y - x) :
    jump H ((x - 1, (y - x) / 2 + 1), 0) = row H (y + 1) (x - 1) - row H y (x - 1) ∧
      jump H ((x, (y - x) / 2), 2) = row H (y + 1) (x - 1) - row H y x ∧
      jump H ((x, (y - x) / 2), 1) = row H y (x - 1) - row H y x := by
  simp only [jump, leftBrick, rightBrick, row, cellBelow]
  rw [show (y + 1 - (x - 1)) / 2 = (y - x) / 2 + 1 by omega,
    show (y - (x - 1)) / 2 = (y - x) / 2 by omega, add_sub_cancel_right]
  exact ⟨rfl, rfl, rfl⟩

/-- The three jumps at a grid point from which a horizontal segment leads right. -/
theorem jumps_odd (H : ℤ × ℤ →₀ ℤ) {x y : ℤ} (hy : ¬2 ∣ y - x) :
    jump H ((x, (y - x + 1) / 2), 0) = row H (y + 1) x - row H y x ∧
      jump H ((x, (y - x + 1) / 2 - 1), 2) = row H y (x - 1) - row H y x ∧
      jump H ((x, (y - x + 1) / 2), 1) = row H y (x - 1) - row H (y + 1) x := by
  simp only [jump, leftBrick, rightBrick, row, cellBelow]
  rw [show (y + 1 - x) / 2 = (y - x + 1) / 2 by omega,
    show (y - (x - 1)) / 2 = (y - x + 1) / 2 by omega,
    show (y - x) / 2 = (y - x + 1) / 2 - 1 by omega, sub_add_cancel]
  exact ⟨rfl, rfl, rfl⟩

/-- The segments of the web on one of two given grid segments. -/
theorem card_eq_two_candidates {S : Finset (Fin (web H).numEdges)} {a b : Segment} (hab : a ≠ b)
    (hS : ∀ e, e ∈ S ↔ gridSegment H e = a ∨ gridSegment H e = b) :
    S.card = (if jump H a = 0 then 0 else 1) + if jump H b = 0 then 0 else 1 := by
  classical
  have him : S.image (gridSegment H) = ({a, b} : Finset Segment).filter fun s => jump H s ≠ 0 := by
    ext s
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hS]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨he, jump_gridSegment_ne H e⟩
    · rintro ⟨hs, hj⟩
      obtain ⟨e, rfl⟩ := exists_gridSegment_eq hj
      exact ⟨e, hs, rfl⟩
  rw [← Finset.card_image_of_injective S (gridSegment_injective H), him, Finset.filter_insert,
    Finset.filter_singleton]
  split_ifs <;> simp_all

/-- The segments of the web on one given grid segment. -/
theorem card_eq_one_candidate {S : Finset (Fin (web H).numEdges)} {a : Segment}
    (hS : ∀ e, e ∈ S ↔ gridSegment H e = a) : S.card = if jump H a = 0 then 0 else 1 := by
  classical
  split_ifs with ha
  · exact Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun e he =>
      jump_gridSegment_ne H e ((hS e).1 he ▸ ha))
  · obtain ⟨e, he⟩ := exists_gridSegment_eq ha
    refine Finset.card_eq_one.2 ⟨e, Finset.ext fun e' => ?_⟩
    rw [hS, Finset.mem_singleton, ← he]
    exact (gridSegment_injective H).eq_iff

/-- The ends at a grid point from which a horizontal segment leads left. -/
theorem card_ends_even (h : IsSmallTilt H W ε) {x y : ℤ} (hy : 2 ∣ y - x) :
    ((web H).upperEnds ε (point (x, y))).card =
        (if row H (y + 1) (x - 1) = row H y (x - 1) then 0 else 1) +
          (if row H (y + 1) (x - 1) = row H y x then 0 else 1) ∧
      ((web H).lowerEnds ε (point (x, y))).card =
        if row H y (x - 1) = row H y x then 0 else 1 := by
  obtain ⟨j1, j2, j3⟩ := jumps_even H hy
  constructor
  · rw [card_eq_two_candidates (a := ((x - 1, (y - x) / 2 + 1), 0))
      (b := ((x, (y - x) / 2), 2)) (by simp) fun e => by
        rw [mem_upperEnds_point h, (lowEnd_eq_even hy _).1], j1, j2]
    simp only [sub_eq_zero]
  · rw [card_eq_one_candidate (a := ((x, (y - x) / 2), 1)) fun e => by
        rw [mem_lowerEnds_point h, (lowEnd_eq_even hy _).2], j3]
    simp only [sub_eq_zero]

/-- The ends at a grid point from which a horizontal segment leads right. -/
theorem card_ends_odd (h : IsSmallTilt H W ε) {x y : ℤ} (hy : ¬2 ∣ y - x) :
    ((web H).lowerEnds ε (point (x, y))).card =
        (if row H (y + 1) x = row H y x then 0 else 1) +
          (if row H y (x - 1) = row H y x then 0 else 1) ∧
      ((web H).upperEnds ε (point (x, y))).card =
        if row H y (x - 1) = row H (y + 1) x then 0 else 1 := by
  obtain ⟨j1, j2, j3⟩ := jumps_odd H hy
  constructor
  · rw [card_eq_two_candidates (a := ((x, (y - x + 1) / 2), 0))
      (b := ((x, (y - x + 1) / 2 - 1), 2)) (by simp) fun e => by
        rw [mem_lowerEnds_point h, (lowEnd_eq_odd hy _).2], j1, j2]
    simp only [sub_eq_zero]
  · rw [card_eq_one_candidate (a := ((x, (y - x + 1) / 2), 1)) fun e => by
        rw [mem_upperEnds_point h, (lowEnd_eq_odd hy _).1], j3]
    simp only [sub_eq_zero]

/-- The region above the horizontal segment at a grid point is the one the leftmost rising segment
bounds on its right. -/
theorem heightAbove_web (h : IsSmallTilt H W ε) {x y : ℤ} (hx : -(W : ℤ) ≤ x ∧ x ≤ W)
    (hy : 2 ∣ y - x) (ha : row H (y + 1) (x - 1) ≠ row H y (x - 1))
    (hb : row H (y + 1) (x - 1) ≠ row H y x) :
    (web H).heightAbove ε (point (x, y)) = row H (y + 1) (x - 1) := by
  classical
  obtain ⟨j1, j2, -⟩ := jumps_even H hy
  obtain ⟨e, he⟩ := exists_gridSegment_eq (H := H)
    (s := ((x - 1, (y - x) / 2 + 1), 0)) (by rw [j1]; omega)
  obtain ⟨e', he'⟩ := exists_gridSegment_eq (H := H)
    (s := ((x, (y - x) / 2), 2)) (by rw [j2]; omega)
  have slope0 : (web H).slope ε e' = 0 := by
    rcases tail_head_web e' with ⟨-, ht, hh⟩ | ⟨-, ht, hh⟩ <;>
      simp [slope, ht, hh, he', lowEnd, highEnd, start, finish, point]
  have slope1 : (web H).slope ε e < 0 := by
    have := h.pos
    rcases tail_head_web e with ⟨-, ht, hh⟩ | ⟨-, ht, hh⟩ <;>
      simp [slope, ht, hh, he, lowEnd, highEnd, start, finish, point, level] <;>
      ring_nf <;> simp [this]
  rw [heightAbove, heightBefore_web h hx, Finset.sum_eq_single_of_mem e]
  · rw [signedThickness_web h, he, upJump, if_pos rfl, j1]
    ring
  · refine Finset.mem_filter.2 ⟨?_, fun a ha' => ?_⟩
    · rw [mem_upperEnds_point h, (lowEnd_eq_even hy _).1, he]
      exact Or.inl rfl
    · rw [mem_upperEnds_point h, (lowEnd_eq_even hy _).1, ← he, ← he',
        (gridSegment_injective H).eq_iff, (gridSegment_injective H).eq_iff] at ha'
      rcases ha' with rfl | rfl
      · exact le_rfl
      · linarith
  · intro a ha' hne
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha'
    rw [mem_upperEnds_point h, (lowEnd_eq_even hy _).1, ← he, ← he',
      (gridSegment_injective H).eq_iff, (gridSegment_injective H).eq_iff] at ha1
    rcases ha1 with rfl | rfl
    · exact absurd rfl hne
    · have := ha2 e (by rw [mem_upperEnds_point h, (lowEnd_eq_even hy _).1, he]; exact Or.inl rfl)
      linarith

/-- The event at a grid point from which a horizontal segment leads left. -/
theorem eventAt_even (h : IsSmallTilt H W ε) {x y : ℤ} (hx : -(W : ℤ) ≤ x ∧ x ≤ W)
    (hy : 2 ∣ y - x) :
    (web H).eventAt ε (point (x, y)) =
      rightCornerEvent (row H y) (x - 1) (row H (y + 1) (x - 1)) := by
  obtain ⟨hU, hD⟩ := card_ends_even h hy
  rw [rightCornerEvent, sub_add_cancel, eventAt, hU, hD, card_strandsBefore h hx]
  by_cases e1 : row H (y + 1) (x - 1) = row H y (x - 1)
  · rw [if_pos e1, if_pos (Or.inl e1.symm)]
    split_ifs <;> rfl
  by_cases e2 : row H (y + 1) (x - 1) = row H y x
  · rw [if_neg e1, if_pos e2, if_pos (Or.inr e2)]
    split_ifs <;> rfl
  rw [if_neg e1, if_neg e2, if_neg (not_or.2 ⟨Ne.symm e1, e2⟩)]
  by_cases e3 : row H y (x - 1) = row H y x
  · rw [if_pos e3, if_pos e3, heightAbove_web h hx hy e1 e2]
    rfl
  · rw [if_neg e3, if_neg e3, heightAbove_web h hx hy e1 e2]
    rfl

/-- The event at a grid point from which a horizontal segment leads right. -/
theorem eventAt_odd (h : IsSmallTilt H W ε) {x y : ℤ} (hx : -(W : ℤ) ≤ x ∧ x ≤ W)
    (hy : ¬2 ∣ y - x) :
    (web H).eventAt ε (point (x, y)) = leftCornerEvent (row H y) x (row H (y + 1) x) := by
  obtain ⟨hD, hU⟩ := card_ends_odd h hy
  rw [leftCornerEvent, eventAt, hU, hD, card_strandsBefore h hx]
  by_cases e1 : row H y (x - 1) = row H y x
  · rw [if_pos e1, if_pos (Or.inl e1)]
    split_ifs <;> rfl
  by_cases e2 : row H (y + 1) x = row H y x
  · rw [if_neg e1, if_pos e2, if_pos (Or.inr e2.symm)]
    split_ifs <;> rfl
  rw [if_neg e1, if_neg e2, if_neg (not_or.2 ⟨e1, Ne.symm e2⟩)]
  by_cases e3 : row H y (x - 1) = row H (y + 1) x
  · rw [if_pos e3, if_pos e3]
    rfl
  · rw [if_neg e3, if_neg e3]
    rfl

/-- An end point of a brick web is a grid point in the columns between `-W` and `W`. -/
theorem exists_point_of_mem_points (h : IsSmallTilt H W ε) {p : ℝ × ℝ}
    (hp : p ∈ (web H).points) : ∃ c : ℤ × ℤ, p = point c ∧ -(W : ℤ) ≤ c.1 ∧ c.1 ≤ W := by
  obtain ⟨e, he⟩ := mem_points_iff.1 hp
  obtain ⟨hb1, hb2⟩ := h.lowEnd_bound (jump_gridSegment_ne H e)
  rcases tail_head_web e with ⟨-, ht, hh⟩ | ⟨-, ht, hh⟩ <;> rw [ht, hh] at he <;>
    rcases he with rfl | rfl <;> first | exact ⟨_, rfl, hb1⟩ | exact ⟨_, rfl, hb2⟩

/-- A small tilt sweeps a brick web. -/
theorem isSweep_web (h : IsSmallTilt H W ε) : (web H).IsSweep ε := by
  refine ⟨fun p hp q hq heq => ?_, fun p => ?_, fun p => ?_⟩
  · obtain ⟨c, rfl, hc⟩ := exists_point_of_mem_points h hp
    obtain ⟨d, rfl, hd⟩ := exists_point_of_mem_points h hq
    rcases lt_trichotomy c.2 d.2 with hy | hy | hy
    · exact absurd heq ((h.level_lt_iff hc hd).2 (Or.inl hy)).ne
    · rcases lt_trichotomy c.1 d.1 with hx | hx | hx
      · exact absurd heq.symm ((h.level_lt_iff hd hc).2 (Or.inr ⟨hy.symm, hx⟩)).ne
      · rw [Prod.ext hx hy]
      · exact absurd heq ((h.level_lt_iff hc hd).2 (Or.inr ⟨hy, hx⟩)).ne
    · exact absurd heq.symm ((h.level_lt_iff hd hc).2 (Or.inl hy)).ne
  · by_cases hp : ∃ c, p = point c
    · obtain ⟨⟨x, y⟩, rfl⟩ := hp
      by_cases hy : 2 ∣ y - x
      · rw [(card_ends_even h hy).1]
        split_ifs <;> omega
      · rw [(card_ends_odd h hy).2]
        split_ifs <;> omega
    · rw [Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun e he => hp ?_)]
      · omega
      · rcases tail_head_web e with ⟨-, ht, hh⟩ | ⟨-, ht, hh⟩ <;>
          rcases mem_upperEnds.1 he with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
          first | exact ⟨_, h1.symm.trans ht⟩ | exact ⟨_, h1.symm.trans hh⟩
  · by_cases hp : ∃ c, p = point c
    · obtain ⟨⟨x, y⟩, rfl⟩ := hp
      by_cases hy : 2 ∣ y - x
      · rw [(card_ends_even h hy).2]
        split_ifs <;> omega
      · rw [(card_ends_odd h hy).1]
        split_ifs <;> omega
    · rw [Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun e he => hp ?_)]
      · omega
      · rcases tail_head_web e with ⟨-, ht, hh⟩ | ⟨-, ht, hh⟩ <;>
          rcases mem_lowerEnds.1 he with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
          first | exact ⟨_, h1.symm.trans ht⟩ | exact ⟨_, h1.symm.trans hh⟩

end Brick

end GlFoam
