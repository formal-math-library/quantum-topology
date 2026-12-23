/-
Staircases as curves in the plane of the lattice.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Staircase
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Staircases as curves

Write `ℓ (x, y) = α x - β y` and `δ (x, y) = x + ε y`, with `ε` the sign of `α`.  On each line
`δ = n` the staircase `k` passes through the least lattice point with `ℓ ≥ k h`, and it runs
straight between them.  An open cell of the lattice is above, on or below a staircase as a whole.

* `Gauge.SeifertTorsion.interp`: the piecewise linear interpolation of a sequence.
* `Gauge.SeifertTorsion.Slope.stair`: the staircases as functions of `δ`.
* `Gauge.SeifertTorsion.Slope.height`: the height over a staircase, with its signs on the cells.
* `Gauge.SeifertTorsion.Slope.shearHeight`: the interpolation between the staircases.
-/

open Filter Set Topology

noncomputable section

namespace Gauge.SeifertTorsion

/-- The piecewise linear interpolation of a sequence. -/
def interp (f : ℤ → ℝ) (x : ℝ) : ℝ := f ⌊x⌋ + Int.fract x * (f (⌊x⌋ + 1) - f ⌊x⌋)

/-- The interpolation on a unit interval. -/
theorem interp_eq (f : ℤ → ℝ) {n : ℤ} {x : ℝ} (h : x ∈ Icc (n : ℝ) (n + 1)) :
    interp f x = f n + (x - n) * (f (n + 1) - f n) := by
  rcases h.2.lt_or_eq with hlt | heq
  · rw [interp, Int.fract, Int.floor_eq_iff.2 ⟨h.1, hlt⟩]
  · rw [interp, Int.fract, heq, Int.floor_add_one, Int.floor_intCast]
    push_cast
    ring

/-- The interpolation at an integer. -/
theorem interp_intCast (f : ℤ → ℝ) (n : ℤ) : interp f n = f n := by
  rw [interp_eq f (show (n : ℝ) ∈ Icc (n : ℝ) (n + 1) by simp)]
  simp

/-- The interpolation of a shifted sequence. -/
theorem interp_add_int (f : ℤ → ℝ) (x : ℝ) (d : ℤ) :
    interp f (x + d) = interp (fun k => f (k + d)) x := by
  simp only [interp, Int.floor_add_intCast, Int.fract_add_intCast, add_right_comm _ d 1]

/-- The interpolation of a sequence plus a constant. -/
theorem interp_add_const (f : ℤ → ℝ) (C x : ℝ) :
    interp (fun k => f k + C) x = interp f x + C := by
  simp only [interp]
  ring

/-- The interpolation lies between bounds of the two values used. -/
theorem interp_mem_Icc {f : ℤ → ℝ} {x l u : ℝ} (h : f ⌊x⌋ ∈ Icc l u)
    (h' : f (⌊x⌋ + 1) ∈ Icc l u) : interp f x ∈ Icc l u := by
  have h0 := Int.fract_nonneg x
  have h1 := (Int.fract_lt_one x).le
  rw [show interp f x = (1 - Int.fract x) * f ⌊x⌋ + Int.fract x * f (⌊x⌋ + 1) by
    rw [interp]; ring]
  exact (convex_Icc l u) h h' (by linarith) h0 (by ring)

/-- The interpolation of a strictly increasing sequence is strictly increasing. -/
theorem strictMono_interp {f : ℤ → ℝ} (hf : StrictMono f) : StrictMono (interp f) := by
  intro x y hxy
  have hstep : ∀ z, f ⌊z⌋ ≤ interp f z ∧ interp f z < f (⌊z⌋ + 1) := by
    intro z
    have h := hf (lt_add_one ⌊z⌋)
    refine ⟨?_, ?_⟩ <;> rw [interp] <;> nlinarith [Int.fract_nonneg z, Int.fract_lt_one z]
  rcases (Int.floor_le_floor hxy.le).lt_or_eq with hlt | heq
  · exact (hstep x).2.trans_le ((hf.monotone hlt).trans (hstep y).1)
  · rw [interp, interp, ← heq, Int.fract, Int.fract, ← heq]
    nlinarith [hf (lt_add_one ⌊x⌋)]

/-- The interpolation of continuous functions is continuous in both variables. -/
theorem continuous_interp {X : Type*} [TopologicalSpace X] {f : ℤ → X → ℝ}
    (hf : ∀ k, Continuous (f k)) : Continuous fun p : ℝ × X => interp (f · p.2) p.1 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hpiece : ∀ n : ℤ, ContinuousOn (fun q : ℝ × X => interp (f · q.2) q.1)
      (Prod.fst ⁻¹' Icc (n : ℝ) (n + 1)) := by
    intro n
    refine ContinuousOn.congr ?_ fun q hq => interp_eq _ hq
    exact ((hf n).comp continuous_snd).add ((continuous_fst.sub continuous_const).mul
      (((hf (n + 1)).comp continuous_snd).sub ((hf n).comp continuous_snd))) |>.continuousOn
  set n := ⌊p.1⌋ with hn
  have hc : ContinuousOn (fun q : ℝ × X => interp (f · q.2) q.1)
      (Prod.fst ⁻¹' Icc (((n - 1 : ℤ) : ℝ)) ((n - 1 : ℤ) + 1) ∪
        Prod.fst ⁻¹' Icc (n : ℝ) (n + 1)) :=
    (hpiece _).union_of_isClosed (hpiece _) (isClosed_Icc.preimage continuous_fst)
      (isClosed_Icc.preimage continuous_fst)
  refine hc.continuousAt (mem_of_superset ((isOpen_Ioo.preimage continuous_fst).mem_nhds
    (show p.1 ∈ Ioo ((n : ℝ) - 1) (n + 1) from
      ⟨by linarith [Int.floor_le p.1], Int.lt_floor_add_one _⟩)) fun q hq => ?_)
  simp only [Set.mem_preimage, mem_Ioo] at hq
  simp only [mem_union, Set.mem_preimage, mem_Icc]
  push_cast
  rcases le_or_gt (n : ℝ) q.1 with h | h
  · exact Or.inr ⟨h, hq.2.le⟩
  · exact Or.inl ⟨hq.1.le, by linarith⟩

namespace Slope

variable (s : Slope) (h : ℤ)

/-- The sign of `α`. -/
def sgn : ℤ := if 0 ≤ s.α then 1 else -1

/-- The distance of two lattice points on a line `δ = n`. -/
def width : ℤ := |s.α| + s.β

/-- The width in terms of the sign. -/
theorem width_eq : s.width = s.β + s.sgn * s.α := by
  unfold width sgn
  split_ifs with hα
  · rw [abs_of_nonneg hα]; ring
  · rw [abs_of_neg (not_le.1 hα)]; ring

/-- The width is positive. -/
theorem width_pos : 0 < s.width := by
  have := s.β_pos
  have := abs_nonneg s.α
  rw [width]
  omega

/-- The value of `ℓ` of the staircase `k` on the line `δ = n`. -/
def stairValue (k n : ℤ) : ℤ := k * h + (s.α * n - k * h) % s.width

/-- The staircase is at least `k h`. -/
theorem le_stairValue (k n : ℤ) : k * h ≤ s.stairValue h k n :=
  le_add_of_nonneg_right (Int.emod_nonneg _ s.width_pos.ne')

/-- The staircase is less than `k h + width`. -/
theorem stairValue_lt (k n : ℤ) : s.stairValue h k n < k * h + s.width :=
  add_lt_add_right (Int.emod_lt_of_pos _ s.width_pos) _

/-- The staircase has the class of its line. -/
theorem width_dvd_stairValue_sub (k n : ℤ) : s.width ∣ s.stairValue h k n - s.α * n :=
  ⟨-((s.α * n - k * h) / s.width), by
    rw [stairValue, Int.emod_def]
    ring⟩

/-- The staircase on the line of a lattice point. -/
theorem stairValue_spec (k i j : ℤ) :
    (k * h ≤ s.α * i - s.β * j - s.width →
      (s.stairValue h k (i + s.sgn * j) : ℤ) ≤ s.α * i - s.β * j - s.width) ∧
      (s.α * i - s.β * j < k * h → s.α * i - s.β * j + s.width ≤
        s.stairValue h k (i + s.sgn * j)) ∧
      (k * h ≤ s.α * i - s.β * j → s.stairValue h k (i + s.sgn * j) ≤ s.α * i - s.β * j) ∧
      (s.α * i - s.β * j - s.width < k * h →
        s.α * i - s.β * j ≤ s.stairValue h k (i + s.sgn * j)) := by
  obtain ⟨d, hd⟩ := s.width_dvd_stairValue_sub h k (i + s.sgn * j)
  obtain ⟨m, hm⟩ : ∃ m, s.stairValue h k (i + s.sgn * j) = s.α * i - s.β * j + s.width * m :=
    ⟨d + j, by linear_combination hd - j * s.width_eq⟩
  have h1 := s.le_stairValue h k (i + s.sgn * j)
  have h2 := s.stairValue_lt h k (i + s.sgn * j)
  have hw := s.width_pos
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · have : m ≤ -1 := by nlinarith
    nlinarith
  · have : 1 ≤ m := by nlinarith
    nlinarith
  · have : m ≤ 0 := by nlinarith
    nlinarith
  · have : 0 ≤ m := by nlinarith
    nlinarith

/-- The staircase `k` as a function of `δ`. -/
def stair (k : ℤ) (x : ℝ) : ℝ := interp (fun n => (s.stairValue h k n : ℝ)) x

/-- The height of a point over the staircase `k`. -/
def height (k : ℤ) (x : ℝ × ℝ) : ℝ :=
  ((s.α : ℝ) * x.1 - s.β * x.2) - s.stair h k (x.1 + s.sgn * x.2)

/-- The height of a node. -/
theorem height_node (k i j : ℤ) :
    s.height h k ((i : ℝ), (j : ℝ)) =
      ((s.α * i - s.β * j - s.stairValue h k (i + s.sgn * j) : ℤ) : ℝ) := by
  have e : (i : ℝ) + (s.sgn : ℝ) * j = ((i + s.sgn * j : ℤ) : ℝ) := by push_cast; ring
  rw [height, stair]
  simp only [e, interp_intCast]
  push_cast
  ring

/-- Between two lattice points on consecutive lines the height is linear. -/
theorem height_segment (k : ℤ) (x y : ℤ × ℤ)
    (hxy : y.1 + s.sgn * y.2 = x.1 + s.sgn * x.2 + 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    s.height h k ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2) =
      (1 - u) * s.height h k ((x.1 : ℝ), (x.2 : ℝ)) +
        u * s.height h k ((y.1 : ℝ), (y.2 : ℝ)) := by
  have hxy' : (y.1 : ℝ) + s.sgn * y.2 = x.1 + s.sgn * x.2 + 1 := by exact_mod_cast hxy
  have harg : (1 - u) * (x.1 : ℝ) + u * y.1 + s.sgn * ((1 - u) * (x.2 : ℝ) + u * y.2) =
      ((x.1 + s.sgn * x.2 : ℤ) : ℝ) + u := by
    push_cast
    linear_combination u * hxy'
  rw [height_node, height_node, height, stair]
  simp only [harg]
  rw [interp_eq _ (n := x.1 + s.sgn * x.2) ⟨by linarith [hu.1], by linarith [hu.2]⟩, hxy]
  push_cast
  ring

/-- A node is above, on or below a staircase as its threshold. -/
theorem height_node_sign (k i j : ℤ) :
    (k * h ≤ s.α * i - s.β * j - s.width → 0 < s.height h k ((i : ℝ), (j : ℝ))) ∧
      (s.α * i - s.β * j < k * h → s.height h k ((i : ℝ), (j : ℝ)) < 0) ∧
      (s.α * i - s.β * j - s.width < k * h → k * h ≤ s.α * i - s.β * j →
        s.height h k ((i : ℝ), (j : ℝ)) = 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := s.stairValue_spec h k i j
  have hw := s.width_pos
  rw [height_node]
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk hk' => ?_⟩
  · exact Int.cast_pos.2 (by linarith [h1 hk])
  · exact Int.cast_lt_zero.2 (by linarith [h2 hk])
  · rw [le_antisymm (h3 hk') (h4 hk), sub_self, Int.cast_zero]

/-- The sign on an open segment between lattice points on consecutive lines. -/
theorem height_segment_sign (k : ℤ) (x y : ℤ × ℤ)
    (hxy : y.1 + s.sgn * y.2 = x.1 + s.sgn * x.2 + 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (k * h ≤ min (s.α * x.1 - s.β * x.2) (s.α * y.1 - s.β * y.2) →
        k * h + s.width ≤ max (s.α * x.1 - s.β * x.2) (s.α * y.1 - s.β * y.2) →
        0 < s.height h k ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2)) ∧
      (min (s.α * x.1 - s.β * x.2) (s.α * y.1 - s.β * y.2) < k * h →
        max (s.α * x.1 - s.β * x.2) (s.α * y.1 - s.β * y.2) < k * h + s.width →
        s.height h k ((1 - u) * x.1 + u * y.1, (1 - u) * x.2 + u * y.2) < 0) := by
  obtain ⟨a1, a2, a3, a4⟩ := s.stairValue_spec h k x.1 x.2
  obtain ⟨b1, b2, b3, b4⟩ := s.stairValue_spec h k y.1 y.2
  have hw := s.width_pos
  rw [s.height_segment h k x y hxy (Ioo_subset_Icc_self hu), height_node, height_node]
  constructor <;> intro hk hk'
  · obtain ⟨hx, hy⟩ := le_min_iff.1 hk
    rcases le_max_iff.1 hk' with hm | hm
    · have e1 : (0 : ℝ) < ((s.α * x.1 - s.β * x.2 -
          s.stairValue h k (x.1 + s.sgn * x.2) : ℤ) : ℝ) :=
        Int.cast_pos.2 (by linarith [a1 (by omega)])
      have e2 : (0 : ℝ) ≤ ((s.α * y.1 - s.β * y.2 -
          s.stairValue h k (y.1 + s.sgn * y.2) : ℤ) : ℝ) :=
        Int.cast_nonneg_iff.2 (by linarith [b3 hy])
      nlinarith [hu.1, hu.2]
    · have e1 : (0 : ℝ) < ((s.α * y.1 - s.β * y.2 -
          s.stairValue h k (y.1 + s.sgn * y.2) : ℤ) : ℝ) :=
        Int.cast_pos.2 (by linarith [b1 (by omega)])
      have e2 : (0 : ℝ) ≤ ((s.α * x.1 - s.β * x.2 -
          s.stairValue h k (x.1 + s.sgn * x.2) : ℤ) : ℝ) :=
        Int.cast_nonneg_iff.2 (by linarith [a3 hx])
      nlinarith [hu.1, hu.2]
  · obtain ⟨hx, hy⟩ := max_lt_iff.1 hk'
    rcases min_lt_iff.1 hk with hm | hm
    · have e1 : ((s.α * x.1 - s.β * x.2 -
          s.stairValue h k (x.1 + s.sgn * x.2) : ℤ) : ℝ) < 0 :=
        Int.cast_lt_zero.2 (by linarith [a2 hm])
      have e2 : ((s.α * y.1 - s.β * y.2 -
          s.stairValue h k (y.1 + s.sgn * y.2) : ℤ) : ℝ) ≤ 0 :=
        Int.cast_nonpos.2 (by linarith [b4 (by omega)])
      nlinarith [hu.1, hu.2]
    · have e1 : ((s.α * y.1 - s.β * y.2 -
          s.stairValue h k (y.1 + s.sgn * y.2) : ℤ) : ℝ) < 0 :=
        Int.cast_lt_zero.2 (by linarith [b2 hm])
      have e2 : ((s.α * x.1 - s.β * x.2 -
          s.stairValue h k (x.1 + s.sgn * x.2) : ℤ) : ℝ) ≤ 0 :=
        Int.cast_nonpos.2 (by linarith [a4 (by omega)])
      nlinarith [hu.1, hu.2]

/-- An open arc is above, on or below a staircase as a whole. -/
theorem height_arc_sign (k i j : ℤ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (k * h ≤ s.low (i, j) → 0 < s.height h k ((i : ℝ) + u, (j : ℝ))) ∧
      (s.low (i, j - 1) < k * h → s.height h k ((i : ℝ) + u, (j : ℝ)) < 0) ∧
      (s.low (i, j) < k * h → k * h ≤ s.low (i, j - 1) →
        s.height h k ((i : ℝ) + u, (j : ℝ)) = 0) := by
  have hxy : (i + 1) + s.sgn * j = i + s.sgn * j + 1 := by ring
  obtain ⟨h1, h2⟩ := s.height_segment_sign h k (i, j) (i + 1, j) hxy hu
  have e1 := s.height_segment h k (i, j) (i + 1, j) hxy (Ioo_subset_Icc_self hu)
  rw [show ((1 - u) * ((i, j) : ℤ × ℤ).1 + u * ((i + 1, j) : ℤ × ℤ).1,
      (1 - u) * ((i, j) : ℤ × ℤ).2 + u * ((i + 1, j) : ℤ × ℤ).2) = ((i : ℝ) + u, (j : ℝ)) from
    Prod.ext (by push_cast; ring) (by ring)] at h1 h2 e1
  have hw := s.width_pos
  have hβ := s.β_pos
  simp only [low, width, mul_add, mul_one, sub_add_cancel] at *
  refine ⟨fun hk => h1 (le_min ?_ ?_) ?_, fun hk => h2 ?_ (max_lt ?_ ?_), fun hk hk' => ?_⟩
  · omega
  · omega
  · rcases le_or_gt 0 s.α with hα | hα
    · exact le_max_of_le_right (by rw [abs_of_nonneg hα]; omega)
    · exact le_max_of_le_left (by rw [abs_of_neg hα]; omega)
  · rcases le_or_gt 0 s.α with hα | hα
    · exact min_lt_of_left_lt (by omega)
    · exact min_lt_of_right_lt (by omega)
  · rcases le_or_gt 0 s.α with hα | hα
    · rw [abs_of_nonneg hα]; omega
    · rw [abs_of_neg hα]; omega
  · rcases le_or_gt 0 s.α with hα | hα
    · rw [abs_of_nonneg hα]; omega
    · rw [abs_of_neg hα]; omega
  · have hs1 : s.height h k ((i : ℝ), (j : ℝ)) = 0 := by
      refine (s.height_node_sign h k i j).2.2 (show _ - (|s.α| + s.β) < _ from ?_) ?_ <;>
        have := abs_cases s.α <;> omega
    have hs2 : s.height h k (((i + 1 : ℤ) : ℝ), (j : ℝ)) = 0 := by
      refine (s.height_node_sign h k (i + 1) j).2.2 (show _ - (|s.α| + s.β) < _ from ?_) ?_ <;>
        have := abs_cases s.α <;> simp only [mul_add, mul_one] at * <;> omega
    rw [e1, hs1, hs2]
    ring

/-- An open edge along the fibre is above, on or below a staircase as a whole. -/
theorem height_fibre_sign (k i j : ℤ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (k * h ≤ min (s.low (i - 1, j)) (s.low (i, j)) →
        0 < s.height h k ((i : ℝ), (j : ℝ) + u)) ∧
      (max (s.low (i - 1, j)) (s.low (i, j)) < k * h →
        s.height h k ((i : ℝ), (j : ℝ) + u) < 0) ∧
      (min (s.low (i - 1, j)) (s.low (i, j)) < k * h →
        k * h ≤ max (s.low (i - 1, j)) (s.low (i, j)) →
        s.height h k ((i : ℝ), (j : ℝ) + u) = 0) := by
  have hw : s.width = |s.α| + s.β := rfl
  have hβ := s.β_pos
  have habs := abs_cases s.α
  obtain ⟨x, y, t, hxy, ht, hpt, hl⟩ : ∃ (x y : ℤ × ℤ) (t : ℝ),
      y.1 + s.sgn * y.2 = x.1 + s.sgn * x.2 + 1 ∧ t ∈ Ioo (0 : ℝ) 1 ∧
      ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2) = ((i : ℝ), (j : ℝ) + u) ∧
      ((x = (i, j) ∧ y = (i, j + 1)) ∨ (x = (i, j + 1) ∧ y = (i, j))) := by
    by_cases hα : 0 ≤ s.α
    · refine ⟨(i, j), (i, j + 1), u, ?_, hu, Prod.ext (by ring) (by push_cast; ring),
        Or.inl ⟨rfl, rfl⟩⟩
      simp only [sgn, if_pos hα]
      ring
    · refine ⟨(i, j + 1), (i, j), 1 - u, ?_, ⟨by linarith [hu.2], by linarith [hu.1]⟩,
        Prod.ext (by ring) (by push_cast; ring), Or.inr ⟨rfl, rfl⟩⟩
      simp only [sgn, if_neg hα]
      ring
  obtain ⟨h1, h2⟩ := s.height_segment_sign h k x y hxy ht
  have e1 := s.height_segment h k x y hxy (Ioo_subset_Icc_self ht)
  rw [hpt] at h1 h2 e1
  have zero : s.α * i - s.β * j - s.width < k * h → k * h ≤ s.α * i - s.β * (j + 1) →
      s.height h k ((i : ℝ), (j : ℝ)) = 0 ∧ s.height h k ((i : ℝ), ((j + 1 : ℤ) : ℝ)) = 0 :=
    fun hk hk' => ⟨(s.height_node_sign h k i j).2.2 hk (by rw [mul_add, mul_one] at hk'; omega),
      (s.height_node_sign h k i (j + 1)).2.2 (by rw [mul_add, mul_one] at hk' ⊢; omega) hk'⟩
  simp only [low, mul_add, mul_sub, mul_one] at *
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [mul_add, mul_one] at * <;>
    refine ⟨fun hk => h1 (by omega) (by omega), fun hk => h2 (by omega) (by omega),
      fun hk hk' => ?_⟩ <;>
    rw [e1, (zero (by omega) (by omega)).1, (zero (by omega) (by omega)).2] <;> ring

/-- An open square is above or below a staircase as a whole. -/
theorem height_square_sign (k i j : ℤ) {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    (k * h ≤ s.low (i, j) → 0 < s.height h k ((i : ℝ) + u, (j : ℝ) + v)) ∧
      (s.low (i, j) < k * h → s.height h k ((i : ℝ) + u, (j : ℝ) + v) < 0) := by
  have hβ := s.β_pos
  have hwidth : s.width = |s.α| + s.β := rfl
  have hp : (0 : ℝ) < s.width := Int.cast_pos.2 s.width_pos
  have hup := mul_pos hp hu.1
  have hvp := mul_pos hp hv.1
  have hup' := mul_pos hp (sub_pos.2 hu.2)
  have hvp' := mul_pos hp (sub_pos.2 hv.2)
  have up : ∀ (m : ℤ) (x y : ℤ × ℤ) (t : ℝ), m = x.1 + s.sgn * x.2 →
      m + 1 = y.1 + s.sgn * y.2 → (i : ℝ) + u + s.sgn * ((j : ℝ) + v) = m + t →
      t ∈ Icc (0 : ℝ) 1 → k * h ≤ s.α * x.1 - s.β * x.2 → k * h ≤ s.α * y.1 - s.β * y.2 →
      (1 - t) * ((s.α : ℝ) * x.1 - s.β * x.2) + t * ((s.α : ℝ) * y.1 - s.β * y.2) <
        (s.α : ℝ) * (i + u) - s.β * (j + v) →
      0 < s.height h k ((i : ℝ) + u, (j : ℝ) + v) := by
    intro m x y t hx hy harg ht hkx hky hlt
    rw [height, stair]
    simp only [harg]
    rw [interp_eq _ (n := m) ⟨by linarith [ht.1], by linarith [ht.2]⟩, add_sub_cancel_left, hy, hx]
    have a : ((s.stairValue h k (x.1 + s.sgn * x.2) : ℤ) : ℝ) ≤ s.α * x.1 - s.β * x.2 := by
      exact_mod_cast (s.stairValue_spec h k x.1 x.2).2.2.1 hkx
    have b : ((s.stairValue h k (y.1 + s.sgn * y.2) : ℤ) : ℝ) ≤ s.α * y.1 - s.β * y.2 := by
      exact_mod_cast (s.stairValue_spec h k y.1 y.2).2.2.1 hky
    nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left b ht.1]
  have down : ∀ (m : ℤ) (x y : ℤ × ℤ) (t : ℝ), m = x.1 + s.sgn * x.2 →
      m + 1 = y.1 + s.sgn * y.2 → (i : ℝ) + u + s.sgn * ((j : ℝ) + v) = m + t →
      t ∈ Icc (0 : ℝ) 1 → s.α * x.1 - s.β * x.2 < k * h + s.width →
      s.α * y.1 - s.β * y.2 < k * h + s.width →
      (s.α : ℝ) * (i + u) - s.β * (j + v) <
        (1 - t) * ((s.α : ℝ) * x.1 - s.β * x.2) + t * ((s.α : ℝ) * y.1 - s.β * y.2) →
      s.height h k ((i : ℝ) + u, (j : ℝ) + v) < 0 := by
    intro m x y t hx hy harg ht hkx hky hlt
    rw [height, stair]
    simp only [harg]
    rw [interp_eq _ (n := m) ⟨by linarith [ht.1], by linarith [ht.2]⟩, add_sub_cancel_left, hy, hx]
    have a : (s.α : ℝ) * x.1 - s.β * x.2 ≤ (s.stairValue h k (x.1 + s.sgn * x.2) : ℤ) := by
      exact_mod_cast (s.stairValue_spec h k x.1 x.2).2.2.2 (by linarith)
    have b : (s.α : ℝ) * y.1 - s.β * y.2 ≤ (s.stairValue h k (y.1 + s.sgn * y.2) : ℤ) := by
      exact_mod_cast (s.stairValue_spec h k y.1 y.2).2.2.2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left b ht.1]
  by_cases hα : 0 ≤ s.α
  · have he : s.sgn = 1 := if_pos hα
    have hwe : (s.width : ℝ) = s.α + s.β := by
      rw [hwidth, abs_of_nonneg hα]
      push_cast
      rfl
    rw [hwe] at hup hvp hup' hvp'
    rw [abs_of_nonneg hα] at hwidth
    simp only [he, one_mul, Int.cast_one] at up down
    simp only [low, min_eq_right hα, add_zero, mul_add, mul_one]
    constructor <;> intro hk <;> rcases le_or_gt (u + v) 1 with ht | ht
    · refine up (i + j) (i, j) (i, j + 1) (u + v) rfl (by ring) (by push_cast; ring)
        ⟨by linarith [hu.1, hv.1], ht⟩ ?_ ?_ ?_
      · linarith
      · simp only [mul_add, mul_one]; linarith
      · push_cast; nlinarith
    · refine up (i + j + 1) (i, j + 1) (i + 1, j + 1) (u + v - 1) (by ring) (by ring)
        (by push_cast; ring) ⟨by linarith, by linarith [hu.2, hv.2]⟩ ?_ ?_ ?_
      · simp only [mul_add, mul_one]; linarith
      · simp only [mul_add, mul_one]; linarith
      · push_cast; nlinarith
    · refine down (i + j) (i, j) (i + 1, j) (u + v) rfl (by ring) (by push_cast; ring)
        ⟨by linarith [hu.1, hv.1], ht⟩ ?_ ?_ ?_
      · linarith
      · simp only [mul_add, mul_one]; linarith
      · push_cast; nlinarith
    · refine down (i + j + 1) (i + 1, j) (i + 1, j + 1) (u + v - 1) (by ring) (by ring)
        (by push_cast; ring) ⟨by linarith, by linarith [hu.2, hv.2]⟩ ?_ ?_ ?_
      · simp only [mul_add, mul_one]; linarith
      · simp only [mul_add, mul_one]; linarith
      · push_cast; nlinarith
  · have he : s.sgn = -1 := if_neg hα
    have hα' := not_le.1 hα
    have hwe : (s.width : ℝ) = s.β - s.α := by
      rw [hwidth, abs_of_neg hα']
      push_cast
      ring
    rw [hwe] at hup hvp hup' hvp'
    rw [abs_of_neg hα'] at hwidth
    simp only [he, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at up down
    simp only [low, min_eq_left hα'.le, mul_add, mul_one]
    constructor <;> intro hk <;> rcases le_or_gt v u with ht | ht
    · refine up (i - j) (i + 1, j + 1) (i + 1, j) (u - v) (by ring) (by ring)
        (by push_cast; ring) ⟨by linarith, by linarith [hu.2, hv.1]⟩ ?_ ?_ ?_
      · simp only [mul_add, mul_one]; linarith
      · simp only [mul_add, mul_one]; linarith
      · push_cast; nlinarith
    · refine up (i - j - 1) (i, j + 1) (i + 1, j + 1) (1 + u - v) (by ring) (by ring)
        (by push_cast; ring) ⟨by linarith [hu.1, hv.2], by linarith⟩ ?_ ?_ ?_
      · simp only [mul_add, mul_one]; linarith
      · simp only [mul_add, mul_one]; linarith
      · push_cast; nlinarith
    · refine down (i - j) (i, j) (i + 1, j) (u - v) (by ring) (by ring)
        (by push_cast; ring) ⟨by linarith, by linarith [hu.2, hv.1]⟩ ?_ ?_ ?_
      · linarith
      · simp only [mul_add, mul_one]; linarith
      · push_cast; nlinarith
    · refine down (i - j - 1) (i, j + 1) (i, j) (1 + u - v) (by ring) (by ring)
        (by push_cast; ring) ⟨by linarith [hu.1, hv.2], by linarith⟩ ?_ ?_ ?_
      · simp only [mul_add, mul_one]; linarith
      · linarith
      · push_cast; nlinarith

/-- The interpolation between the staircases. -/
def shearHeight (x : ℝ × ℝ) : ℝ := interp (fun k => s.stair h k x.2) x.1

/-- The staircases are continuous. -/
theorem continuous_stair (k : ℤ) : Continuous (s.stair h k) := by
  have hc := (continuous_interp (X := Unit) (f := fun n _ => (s.stairValue h k n : ℝ))
    fun _ => continuous_const).comp (continuous_id.prodMk (continuous_const (y := ())))
  simp only [Function.comp_def, id] at hc
  unfold stair
  exact hc

/-- The interpolation between the staircases is continuous. -/
theorem continuous_shearHeight : Continuous (s.shearHeight h) :=
  continuous_interp fun k => s.continuous_stair h k

/-- The interpolation takes the value of the staircase `k` at `k`. -/
theorem shearHeight_intCast (k : ℤ) (x : ℝ) : s.shearHeight h ((k : ℝ), x) = s.stair h k x :=
  interp_intCast _ k

/-- A staircase keeps within `[k h, k h + width - 1]`. -/
theorem stair_mem_Icc (k : ℤ) (x : ℝ) :
    s.stair h k x ∈ Icc ((k * h : ℤ) : ℝ) ((k * h + s.width - 1 : ℤ) : ℝ) :=
  interp_mem_Icc ⟨Int.cast_le.2 (s.le_stairValue h k _),
    Int.cast_le.2 (by linarith [s.stairValue_lt h k ⌊x⌋])⟩
    ⟨Int.cast_le.2 (s.le_stairValue h k _),
      Int.cast_le.2 (by linarith [s.stairValue_lt h k (⌊x⌋ + 1)])⟩

/-- The interpolation is strictly increasing when the staircases are apart. -/
theorem strictMono_shearHeight (hh : s.width ≤ h) (x : ℝ) :
    StrictMono fun t => s.shearHeight h (t, x) := by
  unfold shearHeight
  refine strictMono_interp (f := fun k => s.stair h k x) (strictMono_int_of_lt_succ fun k => ?_)
  have h1 := (s.stair_mem_Icc h k x).2
  have h2 := (s.stair_mem_Icc h (k + 1) x).1
  have h3 : ((k * h + s.width - 1 : ℤ) : ℝ) < ((k + 1) * h : ℤ) :=
    Int.cast_lt.2 (by linarith)
  linarith

/-- The interpolation stays near `t h`. -/
theorem abs_shearHeight_sub_le (hh : s.width ≤ h) (t x : ℝ) :
    |s.shearHeight h (t, x) - t * h| ≤ 3 * h := by
  have hm : ∀ k : ℤ, k = ⌊t⌋ ∨ k = ⌊t⌋ + 1 →
      s.stair h k x ∈ Icc ((⌊t⌋ : ℝ) * h) (((⌊t⌋ : ℝ) + 2) * h) := by
    intro k hk
    have h1 := s.stair_mem_Icc h k x
    have hw := s.width_pos
    constructor
    · refine le_trans ?_ h1.1
      rcases hk with rfl | rfl <;> push_cast <;>
        nlinarith [show (0 : ℝ) ≤ h from Int.cast_nonneg_iff.2 (by omega)]
    · refine h1.2.trans ?_
      rcases hk with rfl | rfl <;> push_cast <;>
        nlinarith [show (s.width : ℝ) ≤ h from Int.cast_le.2 hh,
          show (0 : ℝ) < s.width from Int.cast_pos.2 hw]
  obtain ⟨h1, h2⟩ := interp_mem_Icc (f := fun k => s.stair h k x) (hm _ (Or.inl rfl))
    (hm _ (Or.inr rfl))
  have hh0 : (0 : ℝ) ≤ h := Int.cast_nonneg_iff.2 (by linarith [s.width_pos])
  have h3 := Int.floor_le t
  have h4 := Int.lt_floor_add_one t
  rw [abs_le, shearHeight]
  constructor <;> nlinarith

/-- The staircases after a translation of the lattice by `(2 h, 0)` or `(0, 2 h)`. -/
theorem shearHeight_translate (t x : ℝ) :
    s.shearHeight h (t + 2, x + (2 * h * (s.b + s.sgn * s.a) : ℤ)) =
        s.shearHeight h (t, x) + (2 * h : ℤ) ∧
      s.shearHeight h (t, x + (2 * h * s.width : ℤ)) = s.shearHeight h (t, x) := by
  have e1 : ∀ k n, s.stairValue h (k + 2) (n + 2 * h * (s.b + s.sgn * s.a)) =
      s.stairValue h k n + 2 * h := by
    intro k n
    rw [stairValue, stairValue, show s.α * (n + 2 * h * (s.b + s.sgn * s.a)) - (k + 2) * h =
      s.α * n - k * h + s.width * (2 * h * s.a) by
        linear_combination (2 * h) * s.det - (2 * h * s.a) * s.width_eq,
      Int.add_mul_emod_self_left]
    ring
  have e2 : ∀ k n, s.stairValue h k (n + 2 * h * s.width) = s.stairValue h k n := by
    intro k n
    rw [stairValue, stairValue, show s.α * (n + 2 * h * s.width) - k * h =
      s.α * n - k * h + s.width * (2 * h * s.α) by ring, Int.add_mul_emod_self_left]
  constructor
  · rw [shearHeight, shearHeight, show t + 2 = t + ((2 : ℤ) : ℝ) by norm_num, interp_add_int,
      ← interp_add_const]
    congr 1
    funext k
    rw [stair, stair, interp_add_int, ← interp_add_const]
    simp only [e1, Int.cast_add]
  · rw [shearHeight, shearHeight]
    congr 1
    funext k
    simp only [stair, interp_add_int, e2]

end Slope

end Gauge.SeifertTorsion
