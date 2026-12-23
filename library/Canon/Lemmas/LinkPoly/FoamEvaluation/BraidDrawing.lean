/-
The closure of a braid word drawn with segments.
-/
import Canon.Braid.Perm
import Canon.LinkPoly.FoamEvaluation.Diagram
import Mathlib.Analysis.Convex.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The drawn diagram of the closure of a braid word

A braid word `w` on `m` strands is drawn downwards in rows: the strand at the position `p` runs
along `x = p`, the row `2 c` holds the crossing of the letter `c` and the rows `2 c + 1` are
straight, so that the quadrilaterals of two crossings have no common point.  Below the rows and
above them the strands are closed on the right by nested rectangles, that of the position `p`
at the distance `m - p`.  All segments have colour one.

The segments are named by pairs `(j, p)`: the segment from the point `j` at the position `p` to
the next point along the strand.  For `j < 2 * w.length` it lies in the row `j`, and the other five
values of `j` are the segments of the closing rectangle.

## Main definitions

* `GlFoam.BraidDrawing.node`: the points of the drawing.
* `GlFoam.BraidDrawing.diagram`: the drawn diagram of the closure of a braid word.
-/

namespace GlFoam

namespace BraidDrawing

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The number of points of the drawing on one turn of a strand. -/
abbrev turn : ℕ := 2 * w.length + 5

/-- The segments of the drawing: a point on a strand position, followed along the strand. -/
abbrev Edge : Type := Fin (turn w) × Fin m

/-- The point of index `j` at the position `p`, with integer coordinates. -/
def nodeInt (j : ℕ) (p : Fin m) : ℤ × ℤ :=
  if j ≤ 2 * w.length then ((p : ℤ), -(j : ℤ))
  else if j = 2 * w.length + 1 then ((p : ℤ), -(2 * (w.length : ℤ)) - ((m : ℤ) - p))
  else if j = 2 * w.length + 2 then
    (2 * (m : ℤ) - p, -(2 * (w.length : ℤ)) - ((m : ℤ) - p))
  else if j = 2 * w.length + 3 then (2 * (m : ℤ) - p, (m : ℤ) - p)
  else ((p : ℤ), (m : ℤ) - p)

/-- The point of index `j` at the position `p`. -/
def node (j : ℕ) (p : Fin m) : ℝ × ℝ := ((nodeInt w j p).1, (nodeInt w j p).2)

/-- Where the strands of a row move: across the crossing of a letter in its row, and nowhere
else. -/
def shift (j : ℕ) : Equiv.Perm (Fin m) :=
  if h : j % 2 = 0 ∧ j / 2 < w.length then
    Braid.BraidGroup.adjSwap m (w.get ⟨j / 2, h.2⟩).1 else 1

/-- The index after `j` along a strand. -/
def next (j : Fin (turn w)) : Fin (turn w) :=
  ⟨if j.1 + 1 = turn w then 0 else j.1 + 1, by split_ifs <;> omega⟩

/-- The point of a row. -/
theorem node_of_le {j : ℕ} (hj : j ≤ 2 * w.length) (p : Fin m) :
    node w j p = ((p.1 : ℝ), -(j : ℝ)) := by
  simp [node, nodeInt, if_pos hj]

/-- The first corner of a closing rectangle. -/
theorem node_corner₁ (p : Fin m) : node w (2 * w.length + 1) p =
    ((p.1 : ℝ), -(2 * (w.length : ℝ)) - ((m : ℝ) - p.1)) := by
  simp [node, nodeInt]

/-- The second corner of a closing rectangle. -/
theorem node_corner₂ (p : Fin m) : node w (2 * w.length + 2) p =
    (2 * (m : ℝ) - p.1, -(2 * (w.length : ℝ)) - ((m : ℝ) - p.1)) := by
  simp [node, nodeInt]

/-- The third corner of a closing rectangle. -/
theorem node_corner₃ (p : Fin m) : node w (2 * w.length + 3) p =
    (2 * (m : ℝ) - p.1, (m : ℝ) - p.1) := by
  simp [node, nodeInt]

/-- The last corner of a closing rectangle. -/
theorem node_corner₄ (p : Fin m) : node w (2 * w.length + 4) p =
    ((p.1 : ℝ), (m : ℝ) - p.1) := by
  simp [node, nodeInt]

/-- The index after one that is not the last. -/
theorem next_val {j : Fin (turn w)} (h : j.1 < 2 * w.length + 4) : (next w j).1 = j.1 + 1 := by
  simp only [next]
  rw [if_neg (by simp only [turn]; omega)]

/-- The index after the last one. -/
theorem next_last {j : Fin (turn w)} (h : j.1 = 2 * w.length + 4) : (next w j).1 = 0 := by
  simp only [next]
  rw [if_pos (by simp only [turn]; omega)]

/-- Different indices or positions give different points. -/
theorem node_inj {j j' : Fin (turn w)} {p p' : Fin m} (h : node w j p = node w j' p') :
    j = j' ∧ p = p' := by
  have h' : nodeInt w j p = nodeInt w j' p' := by
    simp only [node, Prod.mk.injEq, Int.cast_inj] at h
    exact Prod.ext h.1 h.2
  have := p.isLt
  have := p'.isLt
  have := j.isLt
  have := j'.isLt
  simp only [nodeInt, turn] at *
  rw [Fin.ext_iff, Fin.ext_iff]
  split_ifs at h' <;> simp only [Prod.mk.injEq] at h' <;> omega

/-- The index after is a bijection. -/
theorem next_bijective : Function.Bijective (next w) := by
  refine Finite.injective_iff_bijective.1 fun a b h => Fin.ext ?_
  have h' := congrArg Fin.val h
  have := a.isLt
  have := b.isLt
  simp only [next] at h'
  split_ifs at h' <;> omega

/-- A position moved in a row is a neighbour. -/
theorem shift_eq (j : ℕ) (p : Fin m) :
    (∃ c : Fin w.length, j = 2 * c.1 ∧ (p.1 = (w.get c).1.1 ∧
      (shift w j p).1 = (w.get c).1.1 + 1 ∨ p.1 = (w.get c).1.1 + 1 ∧
      (shift w j p).1 = (w.get c).1.1)) ∨
    shift w j p = p ∧ ∀ c : Fin w.length, j = 2 * c.1 →
      p.1 ≠ (w.get c).1.1 ∧ p.1 ≠ (w.get c).1.1 + 1 := by
  by_cases h : j % 2 = 0 ∧ j / 2 < w.length
  · obtain ⟨c, rfl⟩ : ∃ c : Fin w.length, j = 2 * c.1 := ⟨⟨j / 2, h.2⟩, by simp; omega⟩
    have hc : (⟨2 * c.1 / 2, h.2⟩ : Fin w.length) = c := Fin.ext (by simp)
    have he : shift w (2 * c.1) = Braid.BraidGroup.adjSwap m (w.get c).1 := by
      rw [shift, dif_pos h, hc]
    rw [he]
    simp only [Braid.BraidGroup.adjSwap, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · exact .inl ⟨c, rfl, .inl ⟨congrArg Fin.val h1, rfl⟩⟩
    · exact .inl ⟨c, rfl, .inr ⟨congrArg Fin.val h2, rfl⟩⟩
    · refine .inr ⟨rfl, fun d hd => ?_⟩
      obtain rfl : c = d := Fin.ext (by omega)
      exact ⟨fun e => h1 (Fin.ext e), fun e => h2 (Fin.ext e)⟩
  · refine .inr ⟨by rw [shift, dif_neg h]; rfl, fun c hc => ?_⟩
    exact absurd ⟨by omega, by have := c.isLt; omega⟩ h

/-- Outside the rows of the letters nothing moves. -/
theorem shift_eq_self {j : ℕ} (h : ∀ c : Fin w.length, j ≠ 2 * c.1) (p : Fin m) :
    shift w j p = p := by
  rcases shift_eq w j p with ⟨c, hc, -⟩ | ⟨h', -⟩
  · exact absurd hc (h c)
  · exact h'

/-- Where a segment starts. -/
def tail (e : Edge w) : ℝ × ℝ := node w e.1 e.2

/-- Where a segment ends. -/
def head (e : Edge w) : ℝ × ℝ := node w (next w e.1) (shift w e.1 e.2)

/-- The segment that follows. -/
def succ (e : Edge w) : Edge w := (next w e.1, shift w e.1 e.2)

/-- A segment starts at a point where another ends exactly when it follows it. -/
theorem tail_eq_head_iff {e e' : Edge w} : tail w e' = head w e ↔ e' = succ w e :=
  ⟨fun h => Prod.ext (node_inj w h).1 (node_inj w h).2, fun h => h ▸ rfl⟩

/-- Every segment follows one segment. -/
theorem succ_bijective : Function.Bijective (succ w) := by
  refine Finite.injective_iff_bijective.1 fun a b h => ?_
  have h1 := (next_bijective w).1 (congrArg Prod.fst h)
  have h2 : shift w a.1 a.2 = shift w b.1 b.2 := congrArg Prod.snd h
  rw [h1] at h2
  exact Prod.ext h1 ((shift w b.1).injective h2)

/-- Where a point of a segment lies: in a row, or on one of the five segments of a closing
rectangle. -/
theorem mem_segment_cases {e : Edge w} {z : ℝ × ℝ} (hz : z ∈ segment ℝ (tail w e) (head w e)) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ e.1.1 < 2 * w.length ∧
      z = ((1 - t) * e.2.1 + t * (shift w e.1 e.2).1, -(e.1.1 : ℝ) - t)) ∨
    (e.1.1 = 2 * w.length ∧ z.1 = e.2.1 ∧
      -(2 * (w.length : ℝ)) - ((m : ℝ) - e.2.1) ≤ z.2 ∧ z.2 ≤ -(2 * (w.length : ℝ))) ∨
    (e.1.1 = 2 * w.length + 1 ∧ (e.2.1 : ℝ) ≤ z.1 ∧ z.1 ≤ 2 * (m : ℝ) - e.2.1 ∧
      z.2 = -(2 * (w.length : ℝ)) - ((m : ℝ) - e.2.1)) ∨
    (e.1.1 = 2 * w.length + 2 ∧ z.1 = 2 * (m : ℝ) - e.2.1 ∧
      -(2 * (w.length : ℝ)) - ((m : ℝ) - e.2.1) ≤ z.2 ∧ z.2 ≤ (m : ℝ) - e.2.1) ∨
    (e.1.1 = 2 * w.length + 3 ∧ (e.2.1 : ℝ) ≤ z.1 ∧ z.1 ≤ 2 * (m : ℝ) - e.2.1 ∧
      z.2 = (m : ℝ) - e.2.1) ∨
    (e.1.1 = 2 * w.length + 4 ∧ z.1 = e.2.1 ∧ 0 ≤ z.2 ∧ z.2 ≤ (m : ℝ) - e.2.1) := by
  obtain ⟨j, p⟩ := e
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  obtain rfl : a = 1 - b := by linarith
  have hp : (p.1 : ℝ) + 1 ≤ m := by exact_mod_cast p.isLt
  have hj : j.1 < 2 * w.length + 5 := j.isLt
  rcases Nat.lt_or_ge j.1 (2 * w.length) with hr | hr
  · have hn : (next w j).1 = j.1 + 1 := by
      exact next_val w (by omega)
    refine .inl ⟨b, hb, by linarith, hr, ?_⟩
    simp only [tail, head, node, hn, nodeInt, if_pos hr.le, if_pos (Nat.succ_le_of_lt hr)]
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  · have hs : shift w j.1 p = p := shift_eq_self w (fun c => by have := c.isLt; omega) p
    have hw : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    have hb1 : b ≤ 1 := by linarith
    rcases (by omega : j.1 = 2 * w.length ∨ j.1 = 2 * w.length + 1 ∨ j.1 = 2 * w.length + 2 ∨
      j.1 = 2 * w.length + 3 ∨ j.1 = 2 * w.length + 4) with h | h | h | h | h
    · refine .inr (.inl ⟨h, ?_⟩)
      have hn : (next w j).1 = 2 * w.length + 1 := by
        rw [next_val w (by omega)]; omega
      simp only [tail, head, hn, hs]
      rw [h, node_corner₁, node_of_le w le_rfl]
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      exact ⟨by ring, by nlinarith, by nlinarith⟩
    · refine .inr (.inr (.inl ⟨h, ?_⟩))
      have hn : (next w j).1 = 2 * w.length + 2 := by
        rw [next_val w (by omega)]; omega
      simp only [tail, head, hn, hs]
      rw [h, node_corner₁, node_corner₂]
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      exact ⟨by nlinarith, by nlinarith, by ring⟩
    · refine .inr (.inr (.inr (.inl ⟨h, ?_⟩)))
      have hn : (next w j).1 = 2 * w.length + 3 := by
        rw [next_val w (by omega)]; omega
      simp only [tail, head, hn, hs]
      rw [h, node_corner₂, node_corner₃]
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      exact ⟨by ring, by nlinarith, by nlinarith⟩
    · refine .inr (.inr (.inr (.inr (.inl ⟨h, ?_⟩))))
      have hn : (next w j).1 = 2 * w.length + 4 := by
        rw [next_val w (by omega)]; omega
      simp only [tail, head, hn, hs]
      rw [h, node_corner₃, node_corner₄]
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      exact ⟨by nlinarith, by nlinarith, by ring⟩
    · refine .inr (.inr (.inr (.inr (.inr ⟨h, ?_⟩))))
      have hn : (next w j).1 = 0 := by
        exact next_last w (by omega)
      simp only [tail, head, hn, hs]
      rw [h, node_corner₄, node_of_le w (Nat.zero_le _)]
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Nat.cast_zero, neg_zero]
      exact ⟨by ring, by nlinarith, by nlinarith⟩

/-- The crossing segment of a letter that starts at the left. -/
def fromLeft (c : Fin w.length) : Edge w :=
  (⟨2 * c.1, by have := c.isLt; simp only [turn]; omega⟩,
    ⟨(w.get c).1.1, by have := (w.get c).1.isLt; omega⟩)

/-- The crossing segment of a letter that starts at the right. -/
def fromRight (c : Fin w.length) : Edge w :=
  (⟨2 * c.1, by have := c.isLt; simp only [turn]; omega⟩,
    ⟨(w.get c).1.1 + 1, by have := (w.get c).1.isLt; omega⟩)

/-- The segment that passes over at the crossing of a letter: from the upper right for a
generator. -/
def over (c : Fin w.length) : Edge w :=
  if (w.get c).2 then fromRight w c else fromLeft w c

/-- The segment that passes under at the crossing of a letter. -/
def under (c : Fin w.length) : Edge w :=
  if (w.get c).2 then fromLeft w c else fromRight w c

/-- The two crossing segments of a letter, in either order. -/
theorem over_under (c : Fin w.length) :
    over w c = fromRight w c ∧ under w c = fromLeft w c ∨
      over w c = fromLeft w c ∧ under w c = fromRight w c := by
  unfold over under
  split_ifs
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

/-- The ends of the crossing segment from the left. -/
theorem ends_fromLeft (c : Fin w.length) :
    tail w (fromLeft w c) = (((w.get c).1.1 : ℝ), -(2 * (c.1 : ℝ))) ∧
      head w (fromLeft w c) = (((w.get c).1.1 : ℝ) + 1, -(2 * (c.1 : ℝ)) - 1) := by
  have hc := c.isLt
  have hn : (next w (fromLeft w c).1).1 = 2 * c.1 + 1 := by
    exact (next_val w (by simp [fromLeft]; omega)).trans rfl
  have hs : (shift w (fromLeft w c).1 (fromLeft w c).2).1 = (w.get c).1.1 + 1 := by
    rcases shift_eq w (fromLeft w c).1 (fromLeft w c).2 with ⟨d, hd, h⟩ | ⟨-, h⟩
    · obtain rfl : c = d := Fin.ext (by simp [fromLeft] at hd; omega)
      simp [fromLeft] at h ⊢
      omega
    · exact absurd rfl (h c rfl).1
  constructor
  · rw [tail, node_of_le w (by simp [fromLeft])]
    simp [fromLeft]
  · rw [head, hn, node_of_le w (by omega), hs]
    simp
    ring

/-- The ends of the crossing segment from the right. -/
theorem ends_fromRight (c : Fin w.length) :
    tail w (fromRight w c) = (((w.get c).1.1 : ℝ) + 1, -(2 * (c.1 : ℝ))) ∧
      head w (fromRight w c) = (((w.get c).1.1 : ℝ), -(2 * (c.1 : ℝ)) - 1) := by
  have hc := c.isLt
  have hn : (next w (fromRight w c).1).1 = 2 * c.1 + 1 := by
    exact (next_val w (by simp [fromRight]; omega)).trans rfl
  have hs : (shift w (fromRight w c).1 (fromRight w c).2).1 = (w.get c).1.1 := by
    rcases shift_eq w (fromRight w c).1 (fromRight w c).2 with ⟨d, hd, h⟩ | ⟨-, h⟩
    · obtain rfl : c = d := Fin.ext (by simp [fromRight] at hd; omega)
      simp [fromRight] at h ⊢
      omega
    · exact absurd rfl (h c rfl).2
  constructor
  · rw [tail, node_of_le w (by simp [fromRight])]
    simp [fromRight]
  · rw [head, hn, node_of_le w (by omega), hs]
    simp
    ring

/-- A segment is one of the two of a crossing exactly when its position is one of the two of the
letter of its row. -/
theorem eq_crossing_iff (c : Fin w.length) (e : Edge w) :
    (e = fromLeft w c ∨ e = fromRight w c) ↔
      e.1.1 = 2 * c.1 ∧ (e.2.1 = (w.get c).1.1 ∨ e.2.1 = (w.get c).1.1 + 1) := by
  obtain ⟨j, p⟩ := e
  simp only [fromLeft, fromRight, Prod.mk.injEq, Fin.ext_iff]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> simp [h, h']
  · rintro ⟨h, h' | h'⟩ <;> simp [h, h']

/-- A point of a row at its top is the start of the segment, and at its bottom its end. -/
theorem ends_of_row {e : Edge w} (h : e.1.1 < 2 * w.length) :
    tail w e = ((e.2.1 : ℝ), -(e.1.1 : ℝ)) ∧
      head w e = (((shift w e.1 e.2).1 : ℝ), -(e.1.1 : ℝ) - 1) := by
  have hn : (next w e.1).1 = e.1.1 + 1 := by
    exact next_val w (by omega)
  refine ⟨node_of_le w h.le _, ?_⟩
  rw [head, hn, node_of_le w h]
  simp
  ring

/-- Two segments that are not the two of one crossing meet at most in a common end. -/
theorem meet_row_row {e e' : Edge w} (hne : e ≠ e') (hj : e.1.1 < 2 * w.length)
    (hj' : e'.1.1 < 2 * w.length)
    (hx : ∀ c, ¬(e = fromLeft w c ∧ e' = fromRight w c) ∧
      ¬(e = fromRight w c ∧ e' = fromLeft w c)) {t t' : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ht' : 0 ≤ t') (ht1' : t' ≤ 1)
    (h₁ : (1 - t) * e.2.1 + t * (shift w e.1 e.2).1 =
      (1 - t') * e'.2.1 + t' * (shift w e'.1 e'.2).1)
    (h₂ : -(e.1.1 : ℝ) - t = -(e'.1.1 : ℝ) - t') :
    (t = 1 ∧ t' = 0) ∨ t = 0 ∧ t' = 1 := by
  rcases lt_trichotomy e.1.1 e'.1.1 with h | h | h
  · have : (e.1.1 : ℝ) + 1 ≤ e'.1.1 := by exact_mod_cast h
    exact .inl ⟨by linarith, by linarith⟩
  · exfalso
    obtain rfl : t = t' := by rw [h] at h₂; linarith
    obtain ⟨j, p⟩ := e
    obtain ⟨j', q⟩ := e'
    obtain rfl : j = j' := Fin.ext h
    have hpq : p.1 ≠ q.1 := fun e => hne (by rw [Fin.ext e])
    have hsq : (shift w j p).1 ≠ (shift w j q).1 := fun e =>
      hpq (congrArg Fin.val ((shift w j).injective (Fin.ext e)))
    have ord : ¬ ∃ c : Fin w.length, j.1 = 2 * c.1 ∧
        (p.1 = (w.get c).1.1 ∧ q.1 = (w.get c).1.1 + 1 ∨
          p.1 = (w.get c).1.1 + 1 ∧ q.1 = (w.get c).1.1) := by
      rintro ⟨c, hc, ⟨hp, hq⟩ | ⟨hp, hq⟩⟩
      · exact (hx c).1 ⟨by simp [fromLeft, Prod.ext_iff, Fin.ext_iff, hc, hp],
          by simp [fromRight, Prod.ext_iff, Fin.ext_iff, hc, hq]⟩
      · exact (hx c).2 ⟨by simp [fromRight, Prod.ext_iff, Fin.ext_iff, hc, hp],
          by simp [fromLeft, Prod.ext_iff, Fin.ext_iff, hc, hq]⟩
    have key : (p.1 < q.1 ∧ (shift w j p).1 < (shift w j q).1) ∨
        (q.1 < p.1 ∧ (shift w j q).1 < (shift w j p).1) := by
      rcases shift_eq w j.1 p with ⟨c, hc, hp⟩ | ⟨hp, hp'⟩ <;>
        rcases shift_eq w j.1 q with ⟨d, hd, hq⟩ | ⟨hq, hq'⟩
      · obtain rfl : c = d := Fin.ext (by omega)
        exact absurd ⟨c, hc, by omega⟩ ord
      · obtain ⟨h1, h2⟩ := hq' c hc
        rw [hq]
        omega
      · obtain ⟨h1, h2⟩ := hp' d hd
        rw [hp]
        omega
      · rw [hp, hq]
        omega
    simp only at h₁
    rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · have k1' : (p.1 : ℝ) + 1 ≤ q.1 := by exact_mod_cast k1
      have k2' : ((shift w j p).1 : ℝ) + 1 ≤ (shift w j q).1 := by exact_mod_cast k2
      nlinarith [mul_le_mul_of_nonneg_left k1' (sub_nonneg.2 ht1),
        mul_le_mul_of_nonneg_left k2' ht]
    · have k1' : (q.1 : ℝ) + 1 ≤ p.1 := by exact_mod_cast k1
      have k2' : ((shift w j q).1 : ℝ) + 1 ≤ (shift w j p).1 := by exact_mod_cast k2
      nlinarith [mul_le_mul_of_nonneg_left k1' (sub_nonneg.2 ht1),
        mul_le_mul_of_nonneg_left k2' ht]
  · have : (e'.1.1 : ℝ) + 1 ≤ e.1.1 := by exact_mod_cast h
    exact .inr ⟨by linarith, by linarith⟩

/-- The two ends of a segment. -/
theorem mem_ends {e : Edge w} {z : ℝ × ℝ} (h : z = tail w e ∨ z = head w e) :
    z ∈ ({tail w e, head w e} : Set (ℝ × ℝ)) := by
  rcases h with rfl | rfl <;> simp

/-- A row segment meets a closing rectangle only at an end. -/
theorem meet_row_closing {e e' : Edge w} (hj : e.1.1 < 2 * w.length)
    (hj' : 2 * w.length ≤ e'.1.1) {z : ℝ × ℝ} (hz : z ∈ segment ℝ (tail w e) (head w e))
    (hz' : z ∈ segment ℝ (tail w e') (head w e')) :
    (z = tail w e ∨ z = head w e) ∧ (z = tail w e' ∨ z = head w e') := by
  obtain ⟨j, p⟩ := e
  obtain ⟨j', q⟩ := e'
  rcases mem_segment_cases w hz with ⟨t, ht, ht1, -, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
    ⟨h, -⟩ <;> try (exfalso; omega)
  obtain ⟨htl, hhd⟩ := ends_of_row w (e := (j, p)) hj
  simp only at hj hj' htl hhd hz'
  have hp : (p.1 : ℝ) + 1 ≤ m := by exact_mod_cast p.isLt
  have hsp : ((shift w j p).1 : ℝ) + 1 ≤ m := by exact_mod_cast (shift w j p).isLt
  have hq : (q.1 : ℝ) + 1 ≤ m := by exact_mod_cast q.isLt
  have hj2 : (j.1 : ℝ) + 1 ≤ 2 * (w.length : ℝ) := by exact_mod_cast hj
  have hx : (1 - t) * p.1 + t * (shift w j p).1 ≤ (m : ℝ) - 1 := by nlinarith
  rcases mem_segment_cases w hz' with ⟨_, -, -, h, -⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ |
    ⟨h, hc⟩
  · exfalso; simp only at h; omega
  · simp only at h hc
    obtain rfl : t = 1 := by linarith
    have hjn : (j.1 : ℝ) + 1 = 2 * (w.length : ℝ) := by linarith
    refine ⟨.inr (hhd ▸ Prod.ext (by simp) (by simp)), .inl ?_⟩
    rw [tail, h, node_of_le w le_rfl]
    refine Prod.ext ?_ ?_
    · simp only; linarith [hc.1]
    · simp only [Nat.cast_mul, Nat.cast_ofNat]; linarith
  · exfalso; simp only at hc; linarith
  · exfalso; simp only at hc; linarith
  · exfalso; simp only at hc; linarith
  · simp only at h hc
    obtain rfl : t = 0 := by linarith
    have hjn : (j.1 : ℝ) = 0 := by linarith
    refine ⟨.inl (htl ▸ Prod.ext (by simp) (by simp)), .inr ?_⟩
    have hn : (next w j').1 = 0 := by
      exact next_last w (by omega)
    rw [head, hn, shift_eq_self w (j := j'.1) (fun c => by have := c.isLt; omega),
      node_of_le w (Nat.zero_le _)]
    refine Prod.ext ?_ ?_
    · simp only; linarith [hc.1]
    · simp only [Nat.cast_zero]; linarith

/-- Two closing segments meet only at a common end. -/
theorem meet_closing_closing {e e' : Edge w} (hne : e ≠ e') (hj : 2 * w.length ≤ e.1.1)
    (hj' : 2 * w.length ≤ e'.1.1) {z : ℝ × ℝ} (hz : z ∈ segment ℝ (tail w e) (head w e))
    (hz' : z ∈ segment ℝ (tail w e') (head w e')) :
    z = tail w e ∨ z = head w e := by
  obtain ⟨j, p⟩ := e
  obtain ⟨j', q⟩ := e'
  have hjt : j.1 < 2 * w.length + 5 := j.isLt
  simp only at hj hj'
  have hp : (p.1 : ℝ) + 1 ≤ m := by exact_mod_cast p.isLt
  have hq : (q.1 : ℝ) + 1 ≤ m := by exact_mod_cast q.isLt
  have hw : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have hs : shift w j.1 p = p := shift_eq_self w (fun c => by have := c.isLt; omega) p
  obtain ⟨z₁, z₂⟩ := z
  rcases eq_or_ne p q with rfl | hpq
  · have hjj : j.1 ≠ j'.1 := fun h => hne (by rw [Fin.ext h])
    rcases mem_segment_cases w hz with ⟨_, -, -, h, -⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ |
      ⟨h, hc⟩ <;> try (exfalso; simp only at h; omega)
    all_goals
      simp only at h hc
      rcases mem_segment_cases w hz' with ⟨_, -, -, h', -⟩ | ⟨h', hc'⟩ | ⟨h', hc'⟩ | ⟨h', hc'⟩ |
        ⟨h', hc'⟩ | ⟨h', hc'⟩ <;> simp only at h' <;> (try (exfalso; omega)) <;>
        simp only at hc' <;> (try (exfalso; linarith)) <;>
        simp only [tail, head, hs] <;> simp only [next, h, turn] <;> norm_num <;>
        simp only [node_corner₁, node_corner₂, node_corner₃, node_corner₄,
          node_of_le w le_rfl, node_of_le w (Nat.zero_le _), Prod.mk.injEq] <;>
        first
          | (exact .inl ⟨by linarith, by push_cast; linarith⟩)
          | (exact .inr ⟨by linarith, by push_cast; linarith⟩)
  · exfalso
    rcases lt_or_gt_of_ne (fun h => hpq (Fin.ext h) : p.1 ≠ q.1) with h | h <;>
      have h₀ := h <;>
      (have hr : _ := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt h₀); push_cast at hr) <;>
      rcases mem_segment_cases w hz with ⟨_, -, -, h', -⟩ | ⟨-, hc⟩ | ⟨-, hc⟩ | ⟨-, hc⟩ |
        ⟨-, hc⟩ | ⟨-, hc⟩ <;> (try (simp only at h'; omega)) <;>
      rcases mem_segment_cases w hz' with ⟨_, -, -, h'', -⟩ | ⟨-, hc'⟩ | ⟨-, hc'⟩ | ⟨-, hc'⟩ |
        ⟨-, hc'⟩ | ⟨-, hc'⟩ <;> (try (simp only at h''; omega)) <;>
      simp only at hc hc' <;> linarith

/-- Two segments that do not form a crossing meet at most in a common end. -/
theorem meet {e e' : Edge w} (hne : e ≠ e')
    (hx : ∀ c, ¬(e = fromLeft w c ∧ e' = fromRight w c) ∧
      ¬(e = fromRight w c ∧ e' = fromLeft w c)) :
    segment ℝ (tail w e) (head w e) ∩ segment ℝ (tail w e') (head w e') ⊆
      ({tail w e, head w e} : Set (ℝ × ℝ)) ∩ {tail w e', head w e'} := by
  rintro z ⟨hz, hz'⟩
  rcases Nat.lt_or_ge e.1.1 (2 * w.length) with hj | hj <;>
    rcases Nat.lt_or_ge e'.1.1 (2 * w.length) with hj' | hj'
  · rcases mem_segment_cases w hz with ⟨t, ht, ht1, -, rfl⟩ | h | h | h | h | h <;>
      try (exfalso; have := h.1; omega)
    rcases mem_segment_cases w hz' with ⟨t', ht', ht1', -, h⟩ | h | h | h | h | h <;>
      try (exfalso; have := h.1; omega)
    obtain ⟨a, b⟩ := ends_of_row w hj
    obtain ⟨a', b'⟩ := ends_of_row w hj'
    rcases meet_row_row w hne hj hj' hx ht ht1 ht' ht1' (Prod.mk.inj h).1 (Prod.mk.inj h).2 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨mem_ends w (.inr (by rw [b]; simp)), mem_ends w (.inl (by rw [h, a']; simp))⟩
    · exact ⟨mem_ends w (.inl (by rw [a]; simp)), mem_ends w (.inr (by rw [h, b']; simp))⟩
  · exact ⟨mem_ends w (meet_row_closing w hj hj' hz hz').1,
      mem_ends w (meet_row_closing w hj hj' hz hz').2⟩
  · exact ⟨mem_ends w (meet_row_closing w hj' hj hz' hz).2,
      mem_ends w (meet_row_closing w hj' hj hz' hz).1⟩
  · exact ⟨mem_ends w (meet_closing_closing w hne hj hj' hz hz'),
      mem_ends w (meet_closing_closing w hne.symm hj' hj hz' hz)⟩

/-- The quadrilateral of a letter lies in a unit square. -/
theorem hull_subset (c : Fin w.length) :
    convexHull ℝ ({tail w (over w c), head w (over w c), tail w (under w c),
        head w (under w c)} : Set (ℝ × ℝ)) ⊆
      Set.Icc ((w.get c).1.1 : ℝ) ((w.get c).1.1 + 1) ×ˢ
        Set.Icc (-(2 * (c.1 : ℝ)) - 1) (-(2 * (c.1 : ℝ))) := by
  refine convexHull_min ?_ ((convex_Icc _ _).prod (convex_Icc _ _))
  obtain ⟨a, b⟩ := ends_fromLeft w c
  obtain ⟨a', b'⟩ := ends_fromRight w c
  rintro z (rfl | rfl | rfl | rfl) <;> rcases over_under w c with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    simp [h, h', a, b, a', b', Set.mem_Icc]

/-- The four corners of the square of a letter are the four ends of its segments. -/
theorem mem_corners (c : Fin w.length) {x y : ℝ}
    (hx : x = ((w.get c).1.1 : ℝ) ∨ x = ((w.get c).1.1 : ℝ) + 1)
    (hy : y = -(2 * (c.1 : ℝ)) ∨ y = -(2 * (c.1 : ℝ)) - 1) :
    (x, y) ∈ ({tail w (over w c), head w (over w c), tail w (under w c),
      head w (under w c)} : Set (ℝ × ℝ)) := by
  obtain ⟨a, b⟩ := ends_fromLeft w c
  obtain ⟨a', b'⟩ := ends_fromRight w c
  rcases over_under w c with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases hx with rfl | rfl <;>
    rcases hy with rfl | rfl <;> simp [h, h', a, b, a', b']

/-- The quadrilateral of a letter meets the other segments at most in its corners. -/
theorem quad_edge (c : Fin w.length) (e : Edge w) (h₁ : e ≠ over w c) (h₂ : e ≠ under w c) :
    convexHull ℝ ({tail w (over w c), head w (over w c), tail w (under w c),
        head w (under w c)} : Set (ℝ × ℝ)) ∩ segment ℝ (tail w e) (head w e) ⊆
      ({tail w (over w c), head w (over w c), tail w (under w c), head w (under w c)} :
        Set (ℝ × ℝ)) ∩ {tail w e, head w e} := by
  rintro ⟨x, y⟩ ⟨hh, hz⟩
  obtain ⟨⟨hx1, hx2⟩, hy1, hy2⟩ := hull_subset w c hh
  simp only at hx1 hx2 hy1 hy2
  have hc2 : 2 * (c.1 : ℝ) + 2 ≤ 2 * (w.length : ℝ) := by
    have : 2 * c.1 + 2 ≤ 2 * w.length := by have := c.isLt; omega
    exact_mod_cast this
  have hi : ((w.get c).1.1 : ℝ) + 2 ≤ m := by
    have : (w.get c).1.1 + 2 ≤ m := by have := (w.get c).1.isLt; omega
    exact_mod_cast this
  obtain ⟨j, p⟩ := e
  have hp : (p.1 : ℝ) + 1 ≤ m := by exact_mod_cast p.isLt
  have hc0 : (0 : ℝ) ≤ c.1 := Nat.cast_nonneg _
  rcases mem_segment_cases w hz with ⟨t, ht, ht1, hjl, hzt⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ |
    ⟨-, h, -⟩ | ⟨-, -, -, h⟩ | ⟨hj, h, h', -⟩
  · simp only at hjl hzt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzt
    obtain ⟨a, b⟩ := ends_of_row w (e := (j, p)) hjl
    simp only at a b
    have hne : ¬(j.1 = 2 * c.1 ∧ (p.1 = (w.get c).1.1 ∨ p.1 = (w.get c).1.1 + 1)) := fun h => by
      rcases over_under w c with ⟨ho, hu⟩ | ⟨ho, hu⟩ <;> rw [ho] at h₁ <;> rw [hu] at h₂ <;>
        rcases (eq_crossing_iff w c (j, p)).2 h with h' | h' <;> contradiction
    rcases lt_trichotomy j.1 (2 * c.1) with hlt | heq | hgt
    · have hjc : (j.1 : ℝ) + 1 ≤ 2 * c.1 := by exact_mod_cast hlt
      obtain rfl : t = 1 := by linarith
      have hy : -(j.1 : ℝ) - 1 = -(2 * (c.1 : ℝ)) := by linarith
      refine ⟨mem_corners w c ?_ (.inl hy), mem_ends w (.inr (by rw [b]; simp))⟩
      have e1 : (1 - 1 : ℝ) * p.1 + 1 * (shift w j p).1 = ((shift w j p).1 : ℝ) := by ring
      rw [e1] at hx1 hx2 ⊢
      have : (w.get c).1.1 ≤ (shift w j p).1 ∧ (shift w j p).1 ≤ (w.get c).1.1 + 1 :=
        ⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩
      rcases (by omega : (shift w j p).1 = (w.get c).1.1 ∨
        (shift w j p).1 = (w.get c).1.1 + 1) with h | h <;> simp [h]
    · exfalso
      have hs : shift w j.1 p = p := by
        rcases shift_eq w j.1 p with ⟨d, hd, h⟩ | ⟨h, -⟩
        · obtain rfl : c = d := Fin.ext (by omega)
          exact absurd ⟨heq, by omega⟩ hne
        · exact h
      rw [hs] at hx1 hx2
      have hpl : ((w.get c).1.1 : ℝ) ≤ p.1 := by linarith
      have hpr : (p.1 : ℝ) ≤ (((w.get c).1.1 + 1 : ℕ) : ℝ) := by push_cast; linarith
      have : (w.get c).1.1 ≤ p.1 ∧ p.1 ≤ (w.get c).1.1 + 1 :=
        ⟨by exact_mod_cast hpl, by exact_mod_cast hpr⟩
      exact hne ⟨heq, by omega⟩
    · have hjc : 2 * (c.1 : ℝ) + 1 ≤ j.1 := by exact_mod_cast hgt
      obtain rfl : t = 0 := by linarith
      have hy : -(j.1 : ℝ) - 0 = -(2 * (c.1 : ℝ)) - 1 := by linarith
      refine ⟨mem_corners w c ?_ (.inr hy), mem_ends w (.inl (by rw [a]; simp))⟩
      have e1 : (1 - 0 : ℝ) * p.1 + 0 * (shift w j p).1 = (p.1 : ℝ) := by ring
      rw [e1] at hx1 hx2 ⊢
      have : (w.get c).1.1 ≤ p.1 ∧ p.1 ≤ (w.get c).1.1 + 1 :=
        ⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩
      rcases (by omega : p.1 = (w.get c).1.1 ∨ p.1 = (w.get c).1.1 + 1) with h | h <;> simp [h]
  · exfalso; simp only at h; linarith
  · exfalso; simp only at h; linarith
  · exfalso; simp only at h; linarith
  · exfalso; simp only at h; linarith
  · simp only at hj h h'
    obtain rfl : y = 0 := by linarith
    subst h
    have hc : (c.1 : ℝ) = 0 := by linarith
    refine ⟨mem_corners w c ?_ (.inl (by linarith)), mem_ends w (.inr ?_)⟩
    · have : (w.get c).1.1 ≤ p.1 ∧ p.1 ≤ (w.get c).1.1 + 1 :=
        ⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩
      rcases (by omega : p.1 = (w.get c).1.1 ∨ p.1 = (w.get c).1.1 + 1) with h | h <;> simp [h]
    · have hn : (next w j).1 = 0 := by
        exact next_last w (by omega)
      rw [head, hn, shift_eq_self w (j := j.1) (fun d => by have := d.isLt; omega),
        node_of_le w (Nat.zero_le _)]
      simp

/-- The two crossing segments of a letter cross inside both. -/
theorem crosses (c : Fin w.length) :
    det2 (head w (over w c) - tail w (over w c)) (head w (under w c) - tail w (under w c)) =
        (if (w.get c).2 then 2 else -2) ∧
      (openSegment ℝ (tail w (over w c)) (head w (over w c)) ∩
        openSegment ℝ (tail w (under w c)) (head w (under w c))).Nonempty := by
  obtain ⟨a, b⟩ := ends_fromLeft w c
  obtain ⟨a', b'⟩ := ends_fromRight w c
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨?_, ((((w.get c).1.1 : ℝ) + 1 / 2, -(2 * (c.1 : ℝ)) - 1 / 2)),
    ⟨1 / 2, 1 / 2, h2, h2, by norm_num, ?_⟩, ⟨1 / 2, 1 / 2, h2, h2, by norm_num, ?_⟩⟩
  all_goals cases h : (w.get c).2 <;>
    simp only [over, under, h, det2, a, b, a', b', if_true, if_false, Bool.false_eq_true] <;>
    simp <;> (try constructor) <;> ring

/-- The drawn diagram of the closure of the braid word `w`, of colour one. -/
noncomputable def diagram : DrawnDiagram where
  numEdges := turn w * m
  tail e := tail w (finProdFinEquiv.symm e)
  head e := head w (finProdFinEquiv.symm e)
  colour _ := 1
  colour_pos _ := Nat.one_pos
  tail_ne_head e h := by
    have h' := congrArg Fin.val (node_inj w h).1
    have := (finProdFinEquiv.symm e).1.isLt
    simp only [next] at h'
    split_ifs at h' with h'' <;> simp only [turn] at * <;> omega
  existsUnique_next e := by
    refine ⟨finProdFinEquiv (succ w (finProdFinEquiv.symm e)),
      by simp only [Equiv.symm_apply_apply]; rfl, fun e' h => ?_⟩
    rw [← (tail_eq_head_iff w).1 h, Equiv.apply_symm_apply]
  existsUnique_prev e := by
    obtain ⟨x, hx⟩ := (succ_bijective w).2 (finProdFinEquiv.symm e)
    refine ⟨finProdFinEquiv x, by simp only [Equiv.symm_apply_apply]; rw [← hx]; rfl,
      fun e' h => ?_⟩
    have h' := ((tail_eq_head_iff w).1 h.symm).symm
    rw [← hx] at h'
    rw [← (succ_bijective w).1 h', Equiv.apply_symm_apply]
  colour_next _ _ _ := rfl
  numCrossings := w.length
  overEdge c := finProdFinEquiv (over w c)
  underEdge c := finProdFinEquiv (under w c)
  crossing_injective := by
    have hmem : ∀ x, Sum.elim (over w) (under w) x = fromLeft w (Sum.elim id id x) ∨
        Sum.elim (over w) (under w) x = fromRight w (Sum.elim id id x) := by
      rintro (c | c) <;> rcases over_under w c with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']
    intro x y h
    have h' : Sum.elim (over w) (under w) x = Sum.elim (over w) (under w) y :=
      finProdFinEquiv.injective (by cases x <;> cases y <;> exact h)
    have hc : Sum.elim id id x = Sum.elim id id y := Fin.ext (by
      have := congrArg (fun e : Edge w => e.1.1) h'
      rcases hmem x with hx | hx <;> rcases hmem y with hy | hy <;>
        simp [hx, hy, fromLeft, fromRight] at this <;> omega)
    have hne : ∀ c, fromLeft w c ≠ fromRight w c := fun c h => by
      simpa [fromLeft, fromRight] using congrArg (fun e : Edge w => e.2.1) h
    rcases x with x | x <;> rcases y with y | y <;>
      simp only [Sum.elim_inl, Sum.elim_inr, id] at hc h' <;> subst hc <;>
      first
        | rfl
        | (rcases over_under w x with ⟨ho, hu⟩ | ⟨ho, hu⟩ <;> rw [ho, hu] at h' <;>
            first
              | exact absurd h' (hne x)
              | exact absurd h'.symm (hne x))
  crosses c := by
    simp only [Equiv.symm_apply_apply]
    refine ⟨?_, (crosses w c).2⟩
    rw [(crosses w c).1]
    split_ifs <;> norm_num
  meet e e' hne hx := by
    refine meet w (fun h => hne (finProdFinEquiv.symm.injective h)) fun c => ?_
    have := hx c
    rcases over_under w c with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      simp only [h, h', ← Equiv.eq_symm_apply] at this <;>
      exact ⟨fun k => by simp [k.1, k.2] at this, fun k => by simp [k.1, k.2] at this⟩
  quad_edge c e h₁ h₂ := by
    simp only [Equiv.symm_apply_apply]
    exact quad_edge w c _ (fun h => h₁ (by rw [← h, Equiv.apply_symm_apply]))
      (fun h => h₂ (by rw [← h, Equiv.apply_symm_apply]))
  quad_quad c c' hne := by
    simp only [Equiv.symm_apply_apply]
    rintro z ⟨h, h'⟩
    have h1 := (hull_subset w c h).2
    have h2 := (hull_subset w c' h').2
    simp only [Set.mem_Icc] at h1 h2
    rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e) : c.1 ≠ c'.1) with hlt | hlt
    · have : (c.1 : ℝ) + 1 ≤ c'.1 := by exact_mod_cast hlt
      linarith
    · have : (c'.1 : ℝ) + 1 ≤ c.1 := by exact_mod_cast hlt
      linarith

end BraidDrawing

end GlFoam
