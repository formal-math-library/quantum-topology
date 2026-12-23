/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.RibbonGraph

/-!
# The places of arcs on the edge of a coupon

The edge of the unit square is run from the middle of one base through the other base and back.  On
this way the places of arcs on a base and the gaps between them follow one another.

## Main definitions

* `FurtherTheory.GraphHQFT.edgePoint`: the way along the edge.
* `FurtherTheory.GraphHQFT.gap`: the middles of the gaps between the places.
* `FurtherTheory.GraphHQFT.along`: the way from the middle of a place to that of the next gap.

## Main results

* `FurtherTheory.GraphHQFT.along_eq_cases`: these ways meet in their ends only.
* `FurtherTheory.GraphHQFT.exists_along_eq`: they cover the way from the first to the last gap.
-/

open Set RibbonGraphB Metric
open FieldTheoryResults.SurgeryHQFT (portPlace)

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The edge of the unit square, run from the middle `u = -3 / 2` of one base through the corners of
the other base `top`, which is at `0 ≤ u ≤ 1`, back to `u = 5 / 2`. -/
def edgePoint (top : Bool) (u : ℝ) : ℝ × ℝ :=
  (max (max (min u (min 1 (3 - u))) 0) (-1 - u),
    level top + outward (!top) * min 1 (max 0 (max (-u) (u - 1))))

section Edge

variable (top : Bool) {u v : ℝ}

theorem continuous_edgePoint : Continuous (edgePoint top) := by
  unfold edgePoint
  fun_prop

theorem edgePoint_eq {a b y : ℝ} (ha : max (max (min u (min 1 (3 - u))) 0) (-1 - u) = a)
    (hb : min 1 (max 0 (max (-u) (u - 1))) = b) (hy : level top + outward (!top) * b = y) :
    edgePoint top u = (a, y) := by
  rw [edgePoint, ha, hb, hy]

theorem level_add_outward : level top + outward (!top) * 1 = level !top := by
  cases top <;> norm_num [level, outward]

theorem edgePoint_of_le_neg_one (h : u ≤ -1) : edgePoint top u = (-1 - u, level !top) :=
  edgePoint_eq top (max_eq_right (max_le ((min_le_left _ _).trans (by linarith)) (by linarith)))
    (min_eq_left ((by linarith : (1 : ℝ) ≤ -u).trans ((le_max_left _ _).trans (le_max_right _ _))))
    (level_add_outward top)

theorem edgePoint_of_le_zero (h : u ∈ Icc (-1 : ℝ) 0) :
    edgePoint top u = (0, level top + outward (!top) * -u) := by
  obtain ⟨h, h₀⟩ := h
  refine edgePoint_eq top ?_ ?_ rfl
  · rw [max_eq_left (le_max_of_le_right (by linarith)), max_eq_right ((min_le_left _ _).trans h₀)]
  · rw [max_eq_left (by linarith : u - 1 ≤ -u), max_eq_right (by linarith),
      min_eq_right (by linarith)]

theorem edgePoint_of_mem (h : u ∈ Icc (0 : ℝ) 1) : edgePoint top u = (u, level top) := by
  obtain ⟨h, h₁⟩ := h
  refine edgePoint_eq top (b := 0) ?_ ?_ (by simp)
  · rw [min_eq_left (le_min h₁ (by linarith)), max_eq_left h, max_eq_left (by linarith)]
  · rw [max_eq_left (max_le (by linarith) (by linarith)), min_eq_right (by norm_num)]

theorem edgePoint_of_one_le (h : u ∈ Icc (1 : ℝ) 2) :
    edgePoint top u = (1, level top + outward (!top) * (u - 1)) := by
  obtain ⟨h, h₂⟩ := h
  refine edgePoint_eq top ?_ ?_ rfl
  · rw [min_eq_left (by linarith : (1 : ℝ) ≤ 3 - u), min_eq_right h, max_eq_left zero_le_one,
      max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith : -u ≤ u - 1), max_eq_right (by linarith),
      min_eq_right (by linarith)]

theorem edgePoint_of_two_le (h : u ∈ Icc (2 : ℝ) (5 / 2)) :
    edgePoint top u = (3 - u, level !top) := by
  obtain ⟨h, h₂⟩ := h
  refine edgePoint_eq top ?_ ?_ (level_add_outward top)
  · rw [min_eq_right (by linarith : 3 - u ≤ 1), min_eq_right (by linarith),
      max_eq_left (by linarith : (0 : ℝ) ≤ 3 - u), max_eq_left (by linarith)]
  · exact min_eq_left ((by linarith : (1 : ℝ) ≤ u - 1).trans ((le_max_right _ _).trans
      (le_max_right _ _)))

/-- The way consists of five straight pieces. -/
theorem edgePoint_cases (hu : u ∈ Icc (-3 / 2 : ℝ) (5 / 2)) :
    (u ≤ -1 ∧ edgePoint top u = (-1 - u, level !top)) ∨
    (u ∈ Icc (-1 : ℝ) 0 ∧ edgePoint top u = (0, level top + outward (!top) * -u)) ∨
    (u ∈ Icc (0 : ℝ) 1 ∧ edgePoint top u = (u, level top)) ∨
    (u ∈ Icc (1 : ℝ) 2 ∧ edgePoint top u = (1, level top + outward (!top) * (u - 1))) ∨
    (2 ≤ u ∧ edgePoint top u = (3 - u, level !top)) := by
  rcases le_total u (-1) with h | h
  · exact .inl ⟨h, edgePoint_of_le_neg_one top h⟩
  rcases le_total u 0 with h₀ | h₀
  · exact .inr (.inl ⟨⟨h, h₀⟩, edgePoint_of_le_zero top ⟨h, h₀⟩⟩)
  rcases le_total u 1 with h₁ | h₁
  · exact .inr (.inr (.inl ⟨⟨h₀, h₁⟩, edgePoint_of_mem top ⟨h₀, h₁⟩⟩))
  rcases le_total u 2 with h₂ | h₂
  · exact .inr (.inr (.inr (.inl ⟨⟨h₁, h₂⟩, edgePoint_of_one_le top ⟨h₁, h₂⟩⟩)))
  · exact .inr (.inr (.inr (.inr ⟨h₂, edgePoint_of_two_le top ⟨h₂, hu.2⟩⟩)))

theorem unitSquare_eq : unitSquare = closedBall ((1 / 2, 1 / 2) : ℝ × ℝ) (1 / 2) := by
  rw [← closedBall_prod_same, Real.closedBall_eq_Icc, unitSquare]
  norm_num

/-- The points are on the edge. -/
theorem dist_edgePoint (hu : u ∈ Icc (-3 / 2 : ℝ) (5 / 2)) :
    dist (edgePoint top u) (1 / 2, 1 / 2) = 1 / 2 := by
  have hl : ∀ t : Bool, |level t - 1 / 2| = 1 / 2 := fun t => by
    cases t <;> norm_num [level, abs_of_pos, abs_of_neg]
  have hm : ∀ v ∈ Icc (0 : ℝ) 1, |level top + outward (!top) * v - 1 / 2| ≤ 1 / 2 := fun v hv => by
    have := hv.1
    have := hv.2
    cases top <;> simp only [level, outward] <;> norm_num <;>
      exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨h₁, h₂⟩ := hu
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases edgePoint_cases top ⟨h₁, h₂⟩ with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;>
    rw [e]
  · rw [hl]
    exact max_eq_right (abs_le.2 ⟨by linarith, by linarith⟩)
  · rw [max_eq_left ((hm _ ⟨by linarith [h.2], by linarith [h.1]⟩).trans_eq (by norm_num))]
    norm_num
  · rw [hl]
    exact max_eq_right (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)
  · rw [max_eq_left ((hm _ ⟨by linarith [h.1], by linarith [h.2]⟩).trans_eq (by norm_num))]
    norm_num
  · rw [hl]
    exact max_eq_right (abs_le.2 ⟨by linarith, by linarith⟩)

variable {top}

/-- On one way round the edge only the two ends agree. -/
theorem edgePoint_injective (hu : u ∈ Icc (-3 / 2 : ℝ) (5 / 2)) (hv : v ∈ Icc (-3 / 2 : ℝ) (5 / 2))
    (h : edgePoint top u = edgePoint top v) :
    u = v ∨ (u = -3 / 2 ∧ v = 5 / 2) ∨ (u = 5 / 2 ∧ v = -3 / 2) := by
  obtain ⟨hu', hu''⟩ := id hu
  obtain ⟨hv', hv''⟩ := id hv
  rcases edgePoint_cases top hu with ⟨h₁, e⟩ | ⟨⟨h₁, h₂⟩, e⟩ | ⟨⟨h₁, h₂⟩, e⟩ | ⟨⟨h₁, h₂⟩, e⟩ |
    ⟨h₁, e⟩ <;>
  rcases edgePoint_cases top hv with ⟨h₃, e'⟩ | ⟨⟨h₃, h₄⟩, e'⟩ | ⟨⟨h₃, h₄⟩, e'⟩ | ⟨⟨h₃, h₄⟩, e'⟩ |
    ⟨h₃, e'⟩ <;>
  rw [e, e', Prod.mk.injEq] at h <;> obtain ⟨h, h'⟩ := h <;>
  cases top <;> simp only [level, outward, Bool.not_true, Bool.not_false, if_true, if_false,
    Bool.false_eq_true] at h' <;>
  first
  | exact .inl (by linarith)
  | exact .inr (.inl ⟨by linarith, by linarith⟩)
  | exact .inr (.inr ⟨by linarith, by linarith⟩)

/-- The ways from the middles of both bases to the middles of the other sides meet there only. -/
theorem edgePoint_eq_not (hu : u ∈ Icc (-1 / 2 : ℝ) (3 / 2)) (hv : v ∈ Icc (-1 / 2 : ℝ) (3 / 2))
    (h : edgePoint top u = edgePoint (!top) v) : u = v ∧ (u = -1 / 2 ∨ u = 3 / 2) := by
  obtain ⟨hu', hu''⟩ := id hu
  obtain ⟨hv', hv''⟩ := id hv
  rcases edgePoint_cases top (u := u) ⟨by linarith, by linarith⟩ with
    ⟨h₁, e⟩ | ⟨⟨h₁, h₂⟩, e⟩ | ⟨⟨h₁, h₂⟩, e⟩ | ⟨⟨h₁, h₂⟩, e⟩ | ⟨h₁, e⟩ <;>
  rcases edgePoint_cases (!top) (u := v) ⟨by linarith, by linarith⟩ with
    ⟨h₃, e'⟩ | ⟨⟨h₃, h₄⟩, e'⟩ | ⟨⟨h₃, h₄⟩, e'⟩ | ⟨⟨h₃, h₄⟩, e'⟩ | ⟨h₃, e'⟩ <;>
  rw [e, e', Prod.mk.injEq] at h <;> obtain ⟨h, h'⟩ := h <;>
  cases top <;> simp only [level, outward, Bool.not_true, Bool.not_false, if_true, if_false,
    Bool.false_eq_true] at h' <;>
  first
  | exact ⟨by linarith, .inl (by linarith)⟩
  | exact ⟨by linarith, .inr (by linarith)⟩

variable (top) in
/-- Every point of the edge is reached. -/
theorem exists_edgePoint {q : ℝ × ℝ} (hq : dist q (1 / 2, 1 / 2) = 1 / 2) :
    ∃ u ∈ Icc (-3 / 2 : ℝ) (5 / 2), edgePoint top u = q ∧
      (|q.2 - level top| ≤ 1 / 2 → u ∈ Icc (-1 / 2 : ℝ) (3 / 2)) := by
  obtain ⟨a, b⟩ := q
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hq
  obtain ⟨w, rfl, hw, hw'⟩ : ∃ w, b = level top + outward (!top) * w ∧ |b - 1 / 2| = |w - 1 / 2| ∧
      |b - level top| = |w| := by
    cases top
    · exact ⟨b, by simp [level, outward], rfl, by simp [level]⟩
    · refine ⟨1 - b, by simp [level, outward], ?_, abs_sub_comm b 1⟩
      rw [← abs_neg]
      congr 1
      ring
  simp only at hq hw'
  rw [hw] at hq
  rw [hw']
  have ha := abs_le.1 ((le_max_left _ _).trans_eq hq)
  have hb := abs_le.1 ((le_max_right _ _).trans_eq hq)
  rcases max_choice |a - 1 / 2| |w - 1 / 2| with h | h <;> rw [h] at hq <;>
    rcases eq_or_eq_neg_of_abs_eq hq with h | h
  · obtain rfl : a = 1 := by linarith
    refine ⟨1 + w, ⟨by linarith, by linarith⟩, ?_, fun h => ?_⟩
    · rw [edgePoint_of_one_le top ⟨by linarith, by linarith⟩, add_sub_cancel_left]
    · exact ⟨by linarith, by linarith [(abs_le.1 h).2]⟩
  · obtain rfl : a = 0 := by linarith
    refine ⟨-w, ⟨by linarith, by linarith⟩, ?_, fun h => ?_⟩
    · rw [edgePoint_of_le_zero top ⟨by linarith, by linarith⟩, neg_neg]
    · exact ⟨by linarith [(abs_le.1 h).2], by linarith⟩
  · obtain rfl : w = 1 := by linarith
    rw [level_add_outward]
    rcases le_total a (1 / 2) with h' | h'
    · exact ⟨-1 - a, ⟨by linarith, by linarith⟩, by
        rw [edgePoint_of_le_neg_one top (by linarith), sub_sub_cancel], fun h => by norm_num at h⟩
    · exact ⟨3 - a, ⟨by linarith, by linarith⟩, by
        rw [edgePoint_of_two_le top ⟨by linarith, by linarith⟩, sub_sub_cancel],
        fun h => by norm_num at h⟩
  · obtain rfl : w = 0 := by linarith
    exact ⟨a, ⟨by linarith, by linarith⟩, by
      rw [edgePoint_of_mem top ⟨by linarith, by linarith⟩, mul_zero, add_zero],
      fun _ => ⟨by linarith, by linarith⟩⟩

end Edge
section Gap

variable (n : Bool → ℕ) (top : Bool)

/-- The middles of the gaps between the places on a base.  The first and the last one are on the
other sides, halfway to the other base if that has places, else in its middle. -/
def gap (i : ℕ) : ℝ :=
  if i = 0 then if n (!top) = 0 then -3 / 2 else -1 / 2
  else if i = n top then if n (!top) = 0 then 5 / 2 else 3 / 2
  else portPlace (n top) i (-3 / 2)

variable {n top} {i : ℕ} (hi : i < n top)

include hi in
theorem one_le_size : (1 : ℝ) ≤ n top := by
  exact_mod_cast (Nat.zero_le i).trans_lt hi

include hi in
theorem portPlace_lt {s t : ℝ} (h : s < t) : portPlace (n top) i s < portPlace (n top) i t := by
  have := one_le_size hi
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

include hi in
theorem gap_lt_portPlace : gap n top i < portPlace (n top) i 0 := by
  have := one_le_size hi
  rw [gap]
  split_ifs with h₀ h₁ h₁
  · exact (by norm_num : (-3 / 2 : ℝ) < 0).trans_le (div_nonneg (by positivity) (by linarith))
  · exact (by norm_num : (-1 / 2 : ℝ) < 0).trans_le (div_nonneg (by positivity) (by linarith))
  · exact absurd h₁ hi.ne
  · exact absurd h₁ hi.ne
  · exact portPlace_lt hi (by norm_num)

include hi in
theorem portPlace_lt_gap : portPlace (n top) i 1 < gap n top (i + 1) := by
  have := one_le_size hi
  have h : ((i + 1 : ℕ) : ℝ) ≤ n top := by exact_mod_cast hi
  push_cast at h
  rw [gap, if_neg i.succ_ne_zero]
  have h₁ : portPlace (n top) i 1 < 3 / 2 := by
    rw [portPlace, div_lt_iff₀ (by linarith)]
    linarith
  split_ifs with h₁ h₂
  · linarith
  · linarith
  · refine div_lt_div_of_pos_right ?_ (by linarith)
    push_cast
    linarith

variable (n top i) in
/-- The way on the edge from the middle of a place to its right or left end at `t = 1` and on to the
middle of the gap at `t = 2`. -/
def along (o : Bool) (t : ℝ) : ℝ :=
  portPlace (n top) i (1 / 2 + outward o * (min t 1 / 2)) +
    max (t - 1) 0 * (gap n top (i + o.toNat) - portPlace (n top) i (level o))

theorem continuous_along (o : Bool) : Continuous (along n top i o) := by
  unfold along portPlace
  fun_prop

theorem along_of_le_one {o : Bool} {t : ℝ} (h : t ≤ 1) :
    along n top i o t = portPlace (n top) i (1 / 2 + outward o * (t / 2)) := by
  rw [along, min_eq_left h, max_eq_right (by linarith), zero_mul, add_zero]

theorem along_two (o : Bool) : along n top i o 2 = gap n top (i + o.toNat) := by
  have h : 1 / 2 + outward o * (1 / 2) = level o := by cases o <;> norm_num [outward, level]
  rw [along, min_eq_right one_le_two, h, max_eq_left (by norm_num)]
  ring

include hi in
theorem strictMono_along (o : Bool) : StrictMono fun t => outward o * along n top i o t := by
  have h₁ : 0 < outward o * (gap n top (i + o.toNat) - portPlace (n top) i (level o)) := by
    cases o
    · simpa [outward, level] using gap_lt_portPlace hi
    · simpa [outward, level] using portPlace_lt_gap hi
  have h₀ := one_le_size hi
  have h₂ : ∀ t, outward o * along n top i o t =
      outward o * (4 * i + 3 / 2) / (4 * n top - 1) + min t 1 / 2 / (4 * n top - 1) +
        max (t - 1) 0 * (outward o * (gap n top (i + o.toNat) - portPlace (n top) i (level o))) :=
    fun t => by
      have : outward o * outward o = 1 := by cases o <;> norm_num [outward]
      rw [along, portPlace]
      linear_combination (min t 1 / 2 / (4 * n top - 1)) * this
  have h₃ : (0 : ℝ) < 4 * n top - 1 := by linarith
  intro s t h
  simp only [h₂]
  rcases lt_or_ge s 1 with h' | h'
  · have : min s 1 / 2 / (4 * n top - 1) < min t 1 / 2 / (4 * n top - 1) := by
      refine div_lt_div_of_pos_right (div_lt_div_of_pos_right ?_ two_pos) h₃
      rw [min_eq_left h'.le]
      exact lt_min h h'
    have := mul_le_mul_of_nonneg_right (max_le_max_right 0 (sub_le_sub_right h.le 1)) h₁.le
    linarith
  · rw [min_eq_right h', min_eq_right (h'.trans h.le), max_eq_left (by linarith),
      max_eq_left (by linarith)]
    have := mul_lt_mul_of_pos_right (sub_lt_sub_right h 1) h₁
    linarith

theorem along_zero (o : Bool) : along n top i o 0 = portPlace (n top) i (1 / 2) := by
  rw [along_of_le_one zero_le_one, zero_div, mul_zero, add_zero]

include hi in
theorem gap_lt_gap_succ : gap n top i < gap n top (i + 1) :=
  (gap_lt_portPlace hi).trans ((portPlace_lt hi zero_lt_one).trans (portPlace_lt_gap hi))

theorem gap_lt_gap {j : ℕ} (hij : i < j) (hj : j ≤ n top) : gap n top i < gap n top j := by
  induction j, hij using Nat.le_induction with
  | base => exact gap_lt_gap_succ hj
  | succ j _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (gap_lt_gap_succ hj)

include hi in
/-- The way stays between two gaps. -/
theorem along_mem {o : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    (gap n top i < along n top i o t ∨ o = false ∧ t = 2) ∧
      (along n top i o t < gap n top (i + 1) ∨ o = true ∧ t = 2) := by
  have h₀ := gap_lt_portPlace hi
  have h₁ := portPlace_lt_gap hi
  have h₂ := portPlace_lt hi (s := 0) (t := 1 / 2) (by norm_num)
  have h₃ := portPlace_lt hi (s := 1 / 2) (t := 1) (by norm_num)
  have hm := (strictMono_along hi o).monotone ht.1
  rcases ht.2.eq_or_lt with rfl | h
  · rw [along_two]
    cases o
    · exact ⟨.inr ⟨rfl, rfl⟩, .inl (gap_lt_gap_succ hi)⟩
    · exact ⟨.inl (gap_lt_gap_succ hi), .inr ⟨rfl, rfl⟩⟩
  · have hm' := strictMono_along hi o h
    simp only [along_zero, along_two] at hm hm'
    cases o <;> simp only [outward, if_true, if_false, Bool.false_eq_true, Bool.toNat_false,
      Bool.toNat_true, add_zero] at hm hm' <;> exact ⟨.inl (by linarith), .inl (by linarith)⟩

/-- The ways on one base meet in the middles of the places and of the gaps only. -/
theorem along_eq_cases {j : ℕ} (hi : i < n top) (hj : j < n top) {o o' : Bool} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 2) (ht : t ∈ Icc (0 : ℝ) 2)
    (h : along n top i o s = along n top j o' t) :
    (i = j ∧ o = o' ∧ s = t) ∨ (i = j ∧ s = 0 ∧ t = 0) ∨
      s = 2 ∧ t = 2 ∧ (o = true ∧ o' = false ∧ j = i + 1 ∨ o = false ∧ o' = true ∧ i = j + 1) := by
  have key : ∀ {i j : ℕ} (hi : i < n top) (hj : j < n top) {o o' : Bool} {s t : ℝ}
      (hs : s ∈ Icc (0 : ℝ) 2) (ht : t ∈ Icc (0 : ℝ) 2)
      (h : along n top i o s = along n top j o' t), i < j →
        s = 2 ∧ t = 2 ∧ o = true ∧ o' = false ∧ j = i + 1 := by
    intro i j hi hj o o' s t hs ht h hij
    have h₁ : along n top i o s ≤ gap n top (i + 1) := by
      rcases (along_mem hi (o := o) hs).2 with h | ⟨rfl, rfl⟩
      exacts [h.le, (along_two true).le]
    have h₂ : gap n top j ≤ along n top j o' t := by
      rcases (along_mem hj (o := o') ht).1 with h | ⟨rfl, rfl⟩
      exacts [h.le, (along_two false).ge]
    rcases (Nat.succ_le_of_lt hij).eq_or_lt with rfl | hij'
    · obtain ⟨ho, hs'⟩ := (along_mem hi (o := o) hs).2.resolve_left (by linarith)
      obtain ⟨ho', ht'⟩ := (along_mem hj (o := o') ht).1.resolve_left (by linarith)
      exact ⟨hs', ht', ho, ho', rfl⟩
    · have := gap_lt_gap hij' hj.le
      linarith
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨hs, ht, h⟩ := key hi hj hs ht h hij
    exact .inr (.inr ⟨hs, ht, .inl h⟩)
  · have key' : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 2 → t ∈ Icc (0 : ℝ) 2 →
        along n top i true s = along n top i false t → s = 0 ∧ t = 0 := by
      intro s t hs ht h
      have h₁ := (strictMono_along hi true).monotone hs.1
      have h₂ := (strictMono_along hi false).monotone ht.1
      simp only [along_zero, outward, if_true, if_false, Bool.false_eq_true] at h₁ h₂
      refine ⟨(strictMono_along hi true).injective ?_, (strictMono_along hi false).injective ?_⟩ <;>
        simp only [along_zero, outward, if_true, if_false, Bool.false_eq_true] <;> linarith
    cases o <;> cases o'
    · exact .inl ⟨rfl, rfl, (strictMono_along hi false).injective (congrArg (_ * ·) h)⟩
    · obtain ⟨ht, hs⟩ := key' ht hs h.symm
      exact .inr (.inl ⟨rfl, hs, ht⟩)
    · obtain ⟨hs, ht⟩ := key' hs ht h
      exact .inr (.inl ⟨rfl, hs, ht⟩)
    · exact .inl ⟨rfl, rfl, (strictMono_along hi true).injective (congrArg (_ * ·) h)⟩
  · obtain ⟨ht, hs, ho', ho, h⟩ := key hj hi ht hs h.symm hij
    exact .inr (.inr ⟨hs, ht, .inr ⟨ho, ho', h⟩⟩)

/-- Every point between the first and the last gap is on a way. -/
theorem exists_along_eq (h : 0 < n top) {u : ℝ} (h₀ : gap n top 0 ≤ u)
    (h₁ : u ≤ gap n top (n top)) :
    ∃ (i : Fin (n top)) (o : Bool), ∃ t ∈ Icc (0 : ℝ) 2, along n top i o t = u := by
  obtain ⟨i, hi, hu, hu'⟩ : ∃ i < n top, gap n top i ≤ u ∧ u ≤ gap n top (i + 1) := by
    by_contra! hn
    have key : ∀ i ≤ n top, gap n top i ≤ u := fun i => by
      induction i with
      | zero => exact fun _ => h₀
      | succ i ih => exact fun hi => (hn i hi (ih (Nat.le_of_succ_le hi))).le
    have := hn (n top - 1) (by omega) (key _ (by omega))
    rw [Nat.sub_add_cancel h] at this
    linarith
  have hc := fun o => (continuous_along (n := n) (top := top) (i := i) o).continuousOn
    (s := Icc (0 : ℝ) 2)
  rcases le_total u (portPlace (n top) i (1 / 2)) with h' | h'
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc' zero_le_two (hc false)
      ⟨(along_two false).le.trans hu, h'.trans (along_zero false).ge⟩
    exact ⟨⟨i, hi⟩, false, t, ht, e⟩
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_two (hc true)
      ⟨(along_zero true).le.trans h', hu'.trans (along_two true).ge⟩
    exact ⟨⟨i, hi⟩, true, t, ht, e⟩

theorem gap_zero : gap n top 0 = if n (!top) = 0 then -3 / 2 else -1 / 2 :=
  if_pos rfl

theorem gap_size (h : 0 < n top) : gap n top (n top) = if n (!top) = 0 then 5 / 2 else 3 / 2 := by
  rw [gap, if_neg h.ne', if_pos rfl]

include hi in
theorem along_mem_Icc {o : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    along n top i o t ∈ Icc (gap n top 0) (gap n top (n top)) := by
  have mono : ∀ {i j : ℕ}, i ≤ j → j ≤ n top → gap n top i ≤ gap n top j := fun h hj =>
    h.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (gap_lt_gap h hj).le
  constructor
  · refine (mono i.zero_le hi.le).trans ?_
    rcases (along_mem hi (o := o) ht).1 with h | ⟨rfl, rfl⟩
    exacts [h.le, (along_two false).ge]
  · refine le_trans ?_ (mono (Nat.succ_le_of_lt hi) le_rfl)
    rcases (along_mem hi (o := o) ht).2 with h | ⟨rfl, rfl⟩
    exacts [h.le, (along_two true).le]

include hi in
theorem along_mem_Icc' {o : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    along n top i o t ∈ Icc (-3 / 2 : ℝ) (5 / 2) := by
  have h := along_mem_Icc hi (o := o) ht
  rw [gap_zero, gap_size ((Nat.zero_le i).trans_lt hi)] at h
  split_ifs at h
  exacts [h, ⟨by linarith [h.1], by linarith [h.2]⟩]

include hi in
/-- The first gap is only on the way to its left. -/
theorem eq_of_along_le {o : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (h : along n top i o t ≤ gap n top 0) : i = 0 ∧ o = false ∧ t = 2 := by
  rcases i.eq_zero_or_pos with rfl | h'
  · exact ⟨rfl, (along_mem hi (o := o) ht).1.resolve_left h.not_gt⟩
  · have := gap_lt_gap h' hi.le
    rcases (along_mem hi (o := o) ht).1 with h | ⟨rfl, rfl⟩
    · linarith
    · rw [along_two] at h
      exact absurd h this.not_ge

include hi in
/-- The last gap is only on the way to its right. -/
theorem eq_of_le_along {o : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (h : gap n top (n top) ≤ along n top i o t) :
    i + 1 = n top ∧ o = true ∧ t = 2 := by
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with h' | h'
  · exact ⟨h', (along_mem hi (o := o) ht).2.resolve_left
      (by rw [show i + 1 = n top from h']; exact h.not_gt)⟩
  · have := gap_lt_gap h' le_rfl
    rcases (along_mem hi (o := o) ht).2 with h | ⟨rfl, rfl⟩
    · linarith
    · rw [along_two] at h
      exact absurd h this.not_ge

end Gap

end FurtherTheory.GraphHQFT

end
