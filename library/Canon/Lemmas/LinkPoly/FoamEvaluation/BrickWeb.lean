/-
Webs on the brick grid given by height functions.
-/
import Canon.LinkPoly.FoamEvaluation.Web
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Brick webs

The plane is cut into bricks: the brick `p = (i, j)` is the rectangle `[i, i + 1] × [y - 1, y + 1]`
with `y = i + 2 j`, a hexagon with two straight angles.  Every corner has degree three.  A finitely
supported height on the bricks gives a web: a segment of the grid is present when the heights on
its two sides differ, with the difference as thickness, and runs with the higher side on its left.

The segments are indexed by a brick `p` and a number: `0` is the bottom of `p`, from left to right,
`1` and `2` are the lower and the upper half of its left side, upwards.

## Main definitions

* `GlFoam.Brick.Segment`, `GlFoam.Brick.jump`: the segments and the differences of height.
* `GlFoam.Brick.web`: the web of a height.

## Main results

* `GlFoam.Brick.web_zero`: the height zero gives the empty web.
-/

namespace GlFoam

namespace Brick

/-- A half side of a brick: its bottom, or one of the two halves of its left side. -/
abbrev Segment : Type := (ℤ × ℤ) × Fin 3

/-- The brick on the left of a segment. -/
def leftBrick : Segment → ℤ × ℤ
  | (p, 0) => p
  | (p, 1) => (p.1 - 1, p.2)
  | (p, _) => (p.1 - 1, p.2 + 1)

/-- The brick on the right of a segment. -/
def rightBrick : Segment → ℤ × ℤ
  | (p, 0) => (p.1, p.2 - 1)
  | (p, _) => p

/-- The grid point at which a segment starts. -/
def start : Segment → ℤ × ℤ
  | (p, 0) => (p.1, p.1 + 2 * p.2 - 1)
  | (p, 1) => (p.1, p.1 + 2 * p.2 - 1)
  | (p, _) => (p.1, p.1 + 2 * p.2)

/-- The grid point at which a segment ends. -/
def finish : Segment → ℤ × ℤ
  | (p, 0) => (p.1 + 1, p.1 + 2 * p.2 - 1)
  | (p, 1) => (p.1, p.1 + 2 * p.2)
  | (p, _) => (p.1, p.1 + 2 * p.2 + 1)

/-- A grid point in the plane. -/
def point (c : ℤ × ℤ) : ℝ × ℝ := ((c.1 : ℝ), (c.2 : ℝ))

/-- The height on the left of a segment less that on its right. -/
def jump (H : ℤ × ℤ →₀ ℤ) (s : Segment) : ℤ := H (leftBrick s) - H (rightBrick s)

/-- The segments across which a height changes. -/
def segments (H : ℤ × ℤ →₀ ℤ) : Finset Segment :=
  ((H.support ×ˢ (Finset.univ : Finset (Fin 3))) ∪
    H.support.biUnion fun p => {((p.1, p.2 + 1), (0 : Fin 3)), ((p.1 + 1, p.2), 1),
      ((p.1 + 1, p.2 - 1), 2)}).filter fun s => jump H s ≠ 0

/-- A segment is present exactly when the height changes across it. -/
@[simp]
theorem mem_segments {H : ℤ × ℤ →₀ ℤ} {s : Segment} : s ∈ segments H ↔ jump H s ≠ 0 := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
  obtain ⟨p, k⟩ := s
  have hor : H (leftBrick (p, k)) ≠ 0 ∨ H (rightBrick (p, k)) ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    exact h (by rw [jump, hc.1, hc.2, sub_self])
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_biUnion,
    Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
  fin_cases k <;> simp only [leftBrick, rightBrick] at hor <;> rcases hor with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨_, h', Or.inl (by simp)⟩
  · exact Or.inr ⟨_, h', Or.inr (Or.inl (by simp))⟩
  · exact Or.inl h'
  · exact Or.inr ⟨_, h', Or.inr (Or.inr (by simp))⟩
  · exact Or.inl h'

/-- Different grid points are different points of the plane. -/
theorem point_injective : Function.Injective point := fun a b h => by
  simp only [point, Prod.mk.injEq, Int.cast_inj] at h
  exact Prod.ext h.1 h.2

/-- The two ends of a segment differ. -/
theorem start_ne_finish (s : Segment) : start s ≠ finish s := by
  obtain ⟨p, k⟩ := s
  fin_cases k <;> simp [start, finish, Prod.ext_iff]

/-- A segment is determined by its ends. -/
theorem segment_ext {s t : Segment} (h₁ : start s = start t) (h₂ : finish s = finish t) :
    s = t := by
  obtain ⟨⟨i, j⟩, k⟩ := s
  obtain ⟨⟨i', j'⟩, k'⟩ := t
  fin_cases k <;> fin_cases k' <;> simp [start, finish, Prod.ext_iff] at h₁ h₂ ⊢ <;> omega

/-- A point of a segment lies between its ends, on the line through them. -/
theorem mem_segment_bounds {s : Segment} {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (point (start s)) (point (finish s))) :
    (((start s).1 : ℝ) ≤ z.1 ∧ z.1 ≤ ((finish s).1 : ℝ)) ∧
      (((start s).2 : ℝ) ≤ z.2 ∧ z.2 ≤ ((finish s).2 : ℝ)) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  obtain rfl : a = 1 - b := eq_sub_iff_add_eq.2 hab
  obtain ⟨p, k⟩ := s
  fin_cases k <;> simp [start, finish, point] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- A grid point on a segment is an end of it. -/
theorem eq_end_of_point_mem {s : Segment} {c : ℤ × ℤ}
    (h : point c ∈ segment ℝ (point (start s)) (point (finish s))) :
    c = start s ∨ c = finish s := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := mem_segment_bounds h
  simp only [point, Int.cast_le] at h₁ h₂ h₃ h₄
  obtain ⟨p, k⟩ := s
  fin_cases k <;> simp [start, finish, Prod.ext_iff] at h₁ h₂ h₃ h₄ ⊢ <;> omega

/-- Two segments meet only in a common end. -/
theorem segment_inter {s t : Segment} (hne : s ≠ t) :
    segment ℝ (point (start s)) (point (finish s)) ∩ segment ℝ (point (start t)) (point (finish t)) ⊆
      ({point (start s), point (finish s)} : Set (ℝ × ℝ)) ∩ {point (start t), point (finish t)} := by
  rintro z ⟨hz, hz'⟩
  have hb := mem_segment_bounds hz
  have hb' := mem_segment_bounds hz'
  suffices h : ∃ c, z = point c by
    obtain ⟨c, rfl⟩ := h
    exact ⟨(eq_end_of_point_mem hz).imp (congrArg point) (congrArg point),
      (eq_end_of_point_mem hz').imp (congrArg point) (congrArg point)⟩
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hb
  obtain ⟨⟨h₁', h₂'⟩, h₃', h₄'⟩ := hb'
  have hx : (start s).1 ≤ (finish t).1 ∧ (start t).1 ≤ (finish s).1 :=
    ⟨Int.cast_le.1 (h₁.trans h₂'), Int.cast_le.1 (h₁'.trans h₂)⟩
  have hy : (start s).2 ≤ (finish t).2 ∧ (start t).2 ≤ (finish s).2 :=
    ⟨Int.cast_le.1 (h₃.trans h₄'), Int.cast_le.1 (h₃'.trans h₄)⟩
  have key : (max (start s).1 (start t).1 = min (finish s).1 (finish t).1) ∧
      (max (start s).2 (start t).2 = min (finish s).2 (finish t).2) := by
    obtain ⟨⟨i, j⟩, k⟩ := s
    obtain ⟨⟨i', j'⟩, k'⟩ := t
    fin_cases k <;> fin_cases k' <;> simp [start, finish, Prod.ext_iff] at hx hy hne ⊢ <;> omega
  refine ⟨(max (start s).1 (start t).1, max (start s).2 (start t).2), Prod.ext ?_ ?_⟩ <;>
    simp only [point] <;> apply le_antisymm
  · rw [key.1, Int.cast_min]; exact le_min h₂ h₂'
  · rw [Int.cast_max]; exact max_le h₁ h₁'
  · rw [key.2, Int.cast_min]; exact le_min h₄ h₄'
  · rw [Int.cast_max]; exact max_le h₃ h₃'

/-- The segments at a grid point. -/
def segmentsAt (c : ℤ × ℤ) : Finset Segment :=
  if 2 ∣ c.2 - c.1 then
    let p : ℤ × ℤ := (c.1, (c.2 - c.1) / 2)
    {(p, 1), (p, 2), ((p.1 - 1, p.2 + 1), 0)}
  else
    let p : ℤ × ℤ := (c.1, (c.2 - c.1 + 1) / 2)
    {(p, 0), (p, 1), ((p.1, p.2 - 1), 2)}

/-- The segments at a grid point are those that start or end there. -/
theorem mem_segmentsAt {c : ℤ × ℤ} {s : Segment} :
    s ∈ segmentsAt c ↔ start s = c ∨ finish s = c := by
  obtain ⟨⟨i, j⟩, k⟩ := s
  obtain ⟨x, y⟩ := c
  unfold segmentsAt
  split_ifs with h <;> fin_cases k <;>
    simp [start, finish, Prod.ext_iff] at h ⊢ <;> omega

/-- The jumps at a grid point balance. -/
theorem sum_jump_at (H : ℤ × ℤ →₀ ℤ) (c : ℤ × ℤ) :
    ∑ s ∈ segmentsAt c, jump H s * ((if finish s = c then 1 else 0) - if start s = c then 1 else 0) =
      0 := by
  obtain ⟨x, y⟩ := c
  unfold segmentsAt
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    have hj' : (y - x) / 2 = j := by omega
    simp only at hj
    simp only [hj', Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Fin.reduceEq, and_false, or_false, not_false_iff]
    simp [jump, leftBrick, rightBrick, start, finish, show y = x + 2 * j by omega]
    grind
  · obtain ⟨j, hj⟩ : 2 ∣ y - x + 1 := by simp only at h; omega
    have hj' : (y - x + 1) / 2 = j := by omega
    simp only [hj', Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Fin.reduceEq, and_false, or_false, not_false_iff]
    simp [jump, leftBrick, rightBrick, start, finish, show y = x + 2 * j - 1 by omega]
    grind

/-- The segment with a given number in the web of a height. -/
noncomputable def segmentOf (H : ℤ × ℤ →₀ ℤ) (e : Fin (segments H).card) : Segment :=
  ((segments H).equivFin.symm e).1

/-- Different numbers name different segments. -/
theorem segmentOf_injective (H : ℤ × ℤ →₀ ℤ) : Function.Injective (segmentOf H) :=
  Subtype.val_injective.comp (segments H).equivFin.symm.injective

/-- The height changes across every segment of the web. -/
theorem jump_segmentOf_ne (H : ℤ × ℤ →₀ ℤ) (e : Fin (segments H).card) :
    jump H (segmentOf H e) ≠ 0 :=
  mem_segments.1 ((segments H).equivFin.symm e).2

/-- Every segment across which the height changes is one of the web. -/
theorem exists_segmentOf_eq {H : ℤ × ℤ →₀ ℤ} {s : Segment} (hs : jump H s ≠ 0) :
    ∃ e, segmentOf H e = s :=
  ⟨(segments H).equivFin ⟨s, mem_segments.2 hs⟩, by simp [segmentOf]⟩

/-- A sum over the segments of a web is a sum over the segments across which the height changes. -/
theorem sum_segmentOf {M : Type*} [AddCommMonoid M] (H : ℤ × ℤ →₀ ℤ) (f : Segment → M) :
    ∑ e, f (segmentOf H e) = ∑ s ∈ segments H, f s := by
  rw [← Finset.sum_coe_sort (segments H) f]
  exact (segments H).equivFin.symm.sum_comp fun s => f s.1

/-- Where a segment of the web begins: the higher side is on its left. -/
def source (H : ℤ × ℤ →₀ ℤ) (s : Segment) : ℤ × ℤ := if 0 < jump H s then start s else finish s

/-- Where a segment of the web ends. -/
def target (H : ℤ × ℤ →₀ ℤ) (s : Segment) : ℤ × ℤ := if 0 < jump H s then finish s else start s

/-- A segment of the web is at a grid point exactly when the grid segment is. -/
theorem source_or_target {H : ℤ × ℤ →₀ ℤ} {s : Segment} {c : ℤ × ℤ} :
    source H s = c ∨ target H s = c ↔ s ∈ segmentsAt c := by
  rw [mem_segmentsAt, source, target]
  split_ifs <;> tauto

/-- The balance of a height at a grid point, read on the directed segments. -/
theorem natAbs_jump_sub (H : ℤ × ℤ →₀ ℤ) (s : Segment) (c : ℤ × ℤ) :
    ((if target H s = c then (jump H s).natAbs else 0 : ℕ) : ℤ) -
        (if source H s = c then (jump H s).natAbs else 0 : ℕ) =
      jump H s * ((if finish s = c then 1 else 0) - if start s = c then 1 else 0) := by
  unfold source target
  rcases Int.natAbs_eq (jump H s) with hj | hj <;> by_cases h : 0 < jump H s <;>
    simp only [h, if_true, if_false] <;> generalize (jump H s).natAbs = n at hj ⊢ <;>
    rw [hj] at h ⊢ <;> split_ifs <;> push_cast <;> linarith

/-- What comes in at a grid point goes out of it. -/
theorem sum_natAbs_jump (H : ℤ × ℤ →₀ ℤ) (c : ℤ × ℤ) :
    ∑ s ∈ segments H, (if target H s = c then (jump H s).natAbs else 0) =
      ∑ s ∈ segments H, if source H s = c then (jump H s).natAbs else 0 := by
  rw [← Int.ofNat_inj, Nat.cast_sum, Nat.cast_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun s _ => natAbs_jump_sub H s c]
  refine Eq.trans ?_ (sum_jump_at H c)
  refine Finset.sum_congr_of_eq_on_inter (fun s _ hs => ?_) (fun s _ hs => ?_) fun _ _ _ => rfl
  · have := mt mem_segmentsAt.2 hs
    simp only [not_or] at this
    simp [this.1, this.2]
  · simp [not_not.1 (mt mem_segments.2 hs)]

/-- The number of segments of the web at a grid point is two or three. -/
theorem card_segments_at (H : ℤ × ℤ →₀ ℤ) {c : ℤ × ℤ} {s : Segment} (hs : s ∈ segments H)
    (hc : s ∈ segmentsAt c) :
    ((segments H).filter fun t => t ∈ segmentsAt c).card ∈ ({2, 3} : Finset ℕ) := by
  have hle : (segmentsAt c).card ≤ 3 := by
    unfold segmentsAt
    split_ifs <;> exact Finset.card_le_three
  have h₁ : ((segments H).filter fun t => t ∈ segmentsAt c).card ≤ 3 :=
    (Finset.card_le_card fun t ht => (Finset.mem_filter.1 ht).2).trans hle
  have h₀ : 0 < ((segments H).filter fun t => t ∈ segmentsAt c).card :=
    Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, hc⟩⟩
  have h2 : ((segments H).filter fun t => t ∈ segmentsAt c).card ≠ 1 := by
    intro h
    obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h
    have hst : s ∈ ({t} : Finset Segment) := ht ▸ Finset.mem_filter.2 ⟨hs, hc⟩
    obtain rfl := Finset.mem_singleton.1 hst
    have hsum := sum_jump_at H c
    rw [Finset.sum_eq_single_of_mem s hc fun u hu hne => ?_] at hsum
    · have hse := mem_segmentsAt.1 hc
      have hne := start_ne_finish s
      have hj := mem_segments.1 hs
      rcases hse with rfl | rfl <;> simp [hne, hne.symm, hj] at hsum
    · have : jump H u = 0 := by
        by_contra hu'
        exact hne (Finset.mem_singleton.1
          (ht ▸ Finset.mem_filter.2 ⟨mem_segments.2 hu', hu⟩))
      simp [this]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

open Classical in
/-- The web of a height on the bricks. -/
noncomputable def web (H : ℤ × ℤ →₀ ℤ) : PlaneWeb where
  numEdges := (segments H).card
  tail e := point (source H (segmentOf H e))
  head e := point (target H (segmentOf H e))
  thickness e := (jump H (segmentOf H e)).natAbs
  thickness_pos e := Int.natAbs_pos.2 (jump_segmentOf_ne H e)
  tail_ne_head e h := by
    have := start_ne_finish (segmentOf H e)
    have h' := point_injective h
    unfold source target at h'
    split_ifs at h' <;> simp_all
  meet e e' he := by
    have h := segment_inter ((segmentOf_injective H).ne he)
    unfold source target
    split_ifs <;>
      simpa only [segment_symm ℝ (point (finish (segmentOf H e))),
        segment_symm ℝ (point (finish (segmentOf H e'))),
        Set.pair_comm (point (finish (segmentOf H e))),
        Set.pair_comm (point (finish (segmentOf H e')))] using h
  degree p hp := by
    obtain ⟨c, rfl⟩ : ∃ c, p = point c := by
      rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> exact ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e, segmentOf H e ∈ segmentsAt c := by
      rcases hp with ⟨e, he⟩ | ⟨e, he⟩
      · exact ⟨e, source_or_target.1 (Or.inl (point_injective he))⟩
      · exact ⟨e, source_or_target.1 (Or.inr (point_injective he))⟩
    have h := card_segments_at H (mem_segments.2 (jump_segmentOf_ne H e)) he
    rw [Finset.card_filter, ← sum_segmentOf, ← Finset.card_filter] at h
    convert h using 3
    simp only [point_injective.eq_iff, source_or_target]
  flow p := by
    by_cases hp : ∃ c, p = point c
    · obtain ⟨c, rfl⟩ := hp
      simp only [Finset.sum_filter, point_injective.eq_iff]
      rw [sum_segmentOf H fun s => if target H s = c then (jump H s).natAbs else 0,
        sum_segmentOf H fun s => if source H s = c then (jump H s).natAbs else 0]
      exact sum_natAbs_jump H c
    · simp only [not_exists] at hp
      simp [fun c => (Ne.symm (hp c))]

/-- A web without segments is the empty web. -/
theorem _root_.GlFoam.PlaneWeb.eq_empty {Γ : PlaneWeb} (h : Γ.numEdges = 0) :
    Γ = PlaneWeb.empty := by
  obtain ⟨n, t, hd, th, _, _, _, _, _⟩ := Γ
  simp only at h
  subst h
  unfold PlaneWeb.empty
  congr <;> funext e <;> exact e.elim0

/-- The height zero gives the empty web. -/
theorem web_zero : web 0 = PlaneWeb.empty :=
  PlaneWeb.eq_empty (by
    show (segments 0).card = 0
    simp [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, jump])

end Brick

end GlFoam
