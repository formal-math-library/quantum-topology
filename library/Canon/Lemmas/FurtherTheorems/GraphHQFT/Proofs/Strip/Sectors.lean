/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Bend
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Edge

/-!
# The half-sectors of a coupon

The square of a coupon is cut along the ways from its middle to the places of the arcs, where they
arrive straight, and along a line in every gap between two neighbouring places.  A piece has one of
the places on its left or on its right side.

## Main definitions

* `FurtherTheory.GraphHQFT.nextSide`: the piece on the other side of a gap.
* `FurtherTheory.GraphHQFT.Sectors`: the pieces with coordinates.

## Main results

* `FurtherTheory.GraphHQFT.nonempty_sectors`: every coupon with an arc is cut in this way.
-/

open Set RibbonGraphB Metric
open FurtherTheorems.GraphHQFT.Slide (size bend bend_apply bend_of_one_le size_bend_le_one_iff)
open FieldTheoryResults.SurgeryHQFT (portPlace)

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The places of arcs on the bottom and the top base of a coupon with `n false` and `n true`
arcs. -/
abbrev Port (n : Bool → ℕ) : Type :=
  Σ top, Fin (n top)

variable {n : Bool → ℕ}

/-- The side of a place across the gap next to the place `l` on its right (`true`) or left side. -/
def nextSide : Port n × Bool → Port n × Bool
  | (⟨top, i⟩, true) =>
    if h : (i : ℕ) + 1 < n top then (⟨top, i + 1, h⟩, false)
    else if h : 0 < n (!top) then (⟨!top, n (!top) - 1, by omega⟩, true)
    else (⟨top, 0, i.pos⟩, false)
  | (⟨top, i⟩, false) =>
    if 0 < (i : ℕ) then (⟨top, i - 1, by omega⟩, true)
    else if h : 0 < n (!top) then (⟨!top, 0, h⟩, false)
    else (⟨top, n top - 1, by have := i.pos; omega⟩, true)

/-- The way on the edge of the square from the middle of a place to the middle of the gap on its
right or left side. -/
def way (a : Port n × Bool) (t : ℝ) : ℝ × ℝ :=
  edgePoint a.1.1 (along n a.1.1 a.1.2 a.2 t)

theorem continuous_way (a : Port n × Bool) : Continuous (way a) :=
  (continuous_edgePoint _).comp (continuous_along _)

/-- **The ways meet in the middles of the places and of the gaps only.** -/
theorem way_eq_cases (a b : Port n × Bool) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 2)
    (ht : t ∈ Icc (0 : ℝ) 2) (h : way a s = way b t) :
    (a = b ∧ s = t) ∨ (s = 0 ∧ t = 0 ∧ a.1 = b.1) ∨ (s = 2 ∧ t = 2 ∧ b = nextSide a) := by
  obtain ⟨⟨top, i, hi⟩, o⟩ := a
  obtain ⟨⟨top', j, hj⟩, o'⟩ := b
  have h₀ := (Nat.zero_le i).trans_lt hi
  have h₀' := (Nat.zero_le j).trans_lt hj
  simp only [way] at h
  obtain rfl | rfl : top' = top ∨ top' = !top := by cases top <;> cases top' <;> simp
  · rcases edgePoint_injective (along_mem_Icc' hi hs) (along_mem_Icc' hj ht) h with
      h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rcases along_eq_cases hi hj hs ht h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
      · refine .inr (.inr ⟨rfl, rfl, ?_⟩)
        simp [nextSide, hj]
      · refine .inr (.inr ⟨rfl, rfl, ?_⟩)
        simp [nextSide]
    · have hn : n (!top') = 0 := by
        by_contra hn
        have := (along_mem_Icc hi (o := o) hs).1
        rw [gap_zero, if_neg hn] at this
        linarith
      obtain ⟨rfl, rfl, rfl⟩ := eq_of_along_le hi hs (by rw [h, gap_zero, if_pos hn])
      obtain ⟨hj', rfl, rfl⟩ := eq_of_le_along hj ht (by rw [h', gap_size h₀, if_pos hn])
      refine .inr (.inr ⟨rfl, rfl, ?_⟩)
      simp [nextSide, hn, ← hj']
    · have hn : n (!top') = 0 := by
        by_contra hn
        have := (along_mem_Icc hj (o := o') ht).1
        rw [gap_zero, if_neg hn] at this
        linarith
      obtain ⟨hi', rfl, rfl⟩ := eq_of_le_along hi hs (by rw [h, gap_size h₀, if_pos hn])
      obtain ⟨rfl, rfl, rfl⟩ := eq_of_along_le hj ht (by rw [h', gap_zero, if_pos hn])
      refine .inr (.inr ⟨rfl, rfl, ?_⟩)
      simp [nextSide, hn, hi']
  · have hu := along_mem_Icc hi (o := o) hs
    have hv := along_mem_Icc hj (o := o') ht
    rw [gap_zero, gap_size h₀, if_neg h₀'.ne', if_neg h₀'.ne'] at hu
    rw [gap_zero, gap_size h₀', Bool.not_not, if_neg h₀.ne', if_neg h₀.ne'] at hv
    obtain ⟨h, h' | h'⟩ := edgePoint_eq_not hu hv h
    · obtain ⟨rfl, rfl, rfl⟩ := eq_of_along_le hi hs (by rw [h', gap_zero, if_neg h₀'.ne'])
      obtain ⟨rfl, rfl, rfl⟩ := eq_of_along_le hj ht (by
        rw [← h, h', gap_zero, Bool.not_not, if_neg h₀.ne'])
      refine .inr (.inr ⟨rfl, rfl, ?_⟩)
      simp [nextSide, h₀']
    · obtain ⟨hi', rfl, rfl⟩ := eq_of_le_along hi hs (by rw [h', gap_size h₀, if_neg h₀'.ne'])
      obtain ⟨hj', rfl, rfl⟩ := eq_of_le_along hj ht (by
        rw [← h, h', gap_size h₀', Bool.not_not, if_neg h₀.ne'])
      refine .inr (.inr ⟨rfl, rfl, ?_⟩)
      simp [nextSide, hi', ← hj']

/-- Two neighbours share a gap. -/
theorem way_nextSide (a : Port n × Bool) : way (nextSide a) 2 = way a 2 := by
  have h₁ : ∀ top, edgePoint top (3 / 2) = (1, 1 / 2) := fun top => by
    rw [edgePoint_of_one_le top (by norm_num)]
    cases top <;> norm_num [level, outward]
  have h₀ : ∀ top, edgePoint top (-1 / 2) = (0, 1 / 2) := fun top => by
    rw [edgePoint_of_le_zero top (by norm_num)]
    cases top <;> norm_num [level, outward]
  have h₂ : ∀ top, edgePoint top (-3 / 2) = edgePoint top (5 / 2) := fun top => by
    rw [edgePoint_of_le_neg_one top (by norm_num), edgePoint_of_two_le top (by norm_num)]
    norm_num
  obtain ⟨⟨top, i, hi⟩, o⟩ := a
  have hn := (Nat.zero_le i).trans_lt hi
  cases o <;> simp only [nextSide] <;> split_ifs with h h' <;>
    simp only [way, along_two, Bool.toNat_false, Bool.toNat_true, add_zero]
  · rw [Nat.sub_add_cancel h]
  · obtain rfl : i = 0 := by omega
    rw [gap_zero, gap_zero, Bool.not_not, if_neg hn.ne', if_neg h'.ne', h₀, h₀]
  · obtain rfl : i = 0 := by omega
    rw [Nat.sub_add_cancel hn, gap_zero, gap_size hn, if_pos (by omega), if_pos (by omega), h₂]
  · obtain hi : i + 1 = n top := by omega
    rw [Nat.sub_add_cancel h', hi, gap_size hn, gap_size h', Bool.not_not, if_neg hn.ne',
      if_neg h'.ne', h₁, h₁]
  · obtain hi : i + 1 = n top := by omega
    rw [hi, gap_zero, gap_size hn, if_pos (by omega), if_pos (by omega), h₂]

/-- Every point of the edge is on a way. -/
theorem exists_way_eq (h : 0 < n false + n true) {q : ℝ × ℝ} (hq : dist q (1 / 2, 1 / 2) = 1 / 2) :
    ∃ a : Port n × Bool, ∃ t ∈ Icc (0 : ℝ) 2, way a t = q := by
  have key : ∀ top, 0 < n top → (n (!top) ≠ 0 → |q.2 - level top| ≤ 1 / 2) →
      ∃ a : Port n × Bool, ∃ t ∈ Icc (0 : ℝ) 2, way a t = q := by
    intro top hn h
    obtain ⟨u, hu, rfl, hu'⟩ := exists_edgePoint top hq
    have hu : u ∈ Icc (gap n top 0) (gap n top (n top)) := by
      rw [gap_zero, gap_size hn]
      split_ifs with h'
      exacts [hu, hu' (h h')]
    obtain ⟨i, o, t, ht, rfl⟩ := exists_along_eq hn hu.1 hu.2
    exact ⟨(⟨top, i⟩, o), t, ht, rfl⟩
  have hb : |q.2 - 1 / 2| ≤ 1 / 2 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hq
    exact (le_max_right _ _).trans_eq hq
  obtain ⟨hb, hb'⟩ := abs_le.1 hb
  rcases (n false).eq_zero_or_pos with h₀ | h₀
  · exact key true (by omega) fun h => absurd h₀ h
  rcases (n true).eq_zero_or_pos with h₁ | h₁
  · exact key false h₀ fun h => absurd h₁ h
  rcases le_total q.2 (1 / 2) with h | h
  · exact key false h₀ fun _ => by norm_num [level, abs_le]; constructor <;> linarith
  · exact key true h₁ fun _ => by norm_num [level, abs_le]; constructor <;> linarith

variable (n) in
/-- The square of a coupon cut into **half-sectors**.  The half-sector to the right (`true`) or to
the left of a place has coordinates `(x, y)` in the unit square: the way from the middle of the
coupon to the place is at `y = 0`, half of the place is at `x = 1`, the line in the gap is at
`x = 0` and the rest of the edge of the coupon at `y = 1`. -/
structure Sectors where
  /-- The coordinates. -/
  map : Port n × Bool → ℝ × ℝ → ℝ × ℝ
  continuousOn : ∀ a, ContinuousOn (map a) unitSquare
  mapsTo : ∀ a, MapsTo (map a) unitSquare unitSquare
  map_arm : ∀ a, ∀ x ∈ Icc (0 : ℝ) 1, map a (x, 0) =
    (AffineMap.lineMap (1 / 2) (portPlace (n a.1.1) a.1.2 (1 / 2)) (x * (2 - x)),
      AffineMap.lineMap (1 / 2) (level a.1.1) x)
  map_port : ∀ a, ∀ y ∈ Icc (0 : ℝ) 1, map a (1, y) =
    (portPlace (n a.1.1) a.1.2 (1 / 2 + outward a.2 * (y / 2)), level a.1.1)
  map_gap : ∀ a, ∀ y ∈ Icc (0 : ℝ) 1, map a (0, y) =
    bend (AffineMap.lineMap (1 / 2, 1 / 2) (way a 2) y)
  /-- Half-sectors meet in these sides only. -/
  eq_cases : ∀ a b, ∀ p ∈ unitSquare, ∀ q ∈ unitSquare, map a p = map b q → (a = b ∧ p = q) ∨
    (p.2 = 0 ∧ p = q ∧ a.1 = b.1) ∨ (p.1 = 0 ∧ p = q ∧ b = nextSide a) ∨ (p = 0 ∧ q = 0)
  exists_map_eq : ∀ q ∈ unitSquare, ∃ a, ∃ p ∈ unitSquare, map a p = q
  /-- The edge of the coupon. -/
  edge_iff : ∀ a, ∀ p ∈ unitSquare, map a p ∈ frontier unitSquare ↔ p.1 = 1 ∨ p.2 = 1

/-- Neighbours share the line in the gap between them. -/
theorem Sectors.map_next (S : Sectors n) (a : Port n × Bool) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    S.map (nextSide a) (0, y) = S.map a (0, y) := by
  rw [S.map_gap _ y hy, S.map_gap a y hy, way_nextSide]

/-- The place on the edge over a point of the square of a half-sector: it runs from `y = 0` to
`x = 0` as the distance from the middle stays. -/
def turnOf (p : ℝ × ℝ) : ℝ :=
  1 + (p.2 - p.1) / max p.1 p.2

theorem turnOf_mem {p : ℝ × ℝ} (hp : p ∈ unitSquare) : turnOf p ∈ Icc (0 : ℝ) 2 := by
  obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := hp
  have hm := h₀.trans (le_max_left p.1 p.2)
  have h := le_max_left p.1 p.2
  have h' := le_max_right p.1 p.2
  have hd : |(p.2 - p.1) / max p.1 p.2| ≤ 1 := by
    rw [abs_div, abs_of_nonneg hm]
    exact div_le_one_of_le₀ (abs_le.2 ⟨by linarith, by linarith⟩) hm
  obtain ⟨h, h'⟩ := abs_le.1 hd
  exact ⟨by rw [turnOf]; linarith, by rw [turnOf]; linarith⟩

/-- The half-sector over a way on the edge. -/
def sectorMap (a : Port n × Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  AffineMap.lineMap (1 / 2, 1 / 2) (way a (turnOf p)) (max p.1 p.2)

theorem dist_way (a : Port n × Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    dist (way a t) (1 / 2, 1 / 2) = 1 / 2 :=
  dist_edgePoint _ (along_mem_Icc' a.1.2.2 ht)

theorem dist_sectorMap (a : Port n × Bool) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    dist (sectorMap a p) (1 / 2, 1 / 2) = max p.1 p.2 / 2 := by
  rw [sectorMap, dist_lineMap_left, dist_comm, dist_way a (turnOf_mem hp), Real.norm_of_nonneg
    (hp.1.1.trans (le_max_left _ _))]
  ring

theorem size_sectorMap (a : Port n × Bool) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    size (sectorMap a p) = max p.1 p.2 := by
  rw [size, ← dist_eq_norm]
  exact (congrArg (2 * ·) (dist_sectorMap a hp)).trans (by ring)

theorem mem_unitSquare_iff {q : ℝ × ℝ} : q ∈ unitSquare ↔ size q ≤ 1 := by
  rw [unitSquare_eq, mem_closedBall, size, ← dist_eq_norm, ← le_div_iff₀' two_pos]
  rfl

theorem mem_frontier_iff {q : ℝ × ℝ} : q ∈ frontier unitSquare ↔ size q = 1 := by
  rw [unitSquare_eq, frontier_closedBall _ (by norm_num), mem_sphere, size, ← dist_eq_norm]
  change _ ↔ 2 * dist q (1 / 2, 1 / 2) = 1
  constructor <;> intro h <;> linarith

theorem size_bend_eq_one_iff {q : ℝ × ℝ} : size (bend q) = 1 ↔ size q = 1 :=
  ⟨fun h => by rwa [bend.injective (bend_of_one_le h.ge)] at h, fun h => by
    rwa [bend_of_one_le h.ge]⟩

theorem continuousOn_sectorMap (a : Port n × Bool) : ContinuousOn (sectorMap a) unitSquare := by
  intro p hp
  rcases (hp.1.1.trans (le_max_left p.1 p.2)).eq_or_lt with h | h
  · have h' : sectorMap a p = (1 / 2, 1 / 2) := by
      rw [sectorMap, ← h, AffineMap.lineMap_apply_zero]
    rw [ContinuousWithinAt, h', tendsto_iff_dist_tendsto_zero]
    have hc : Filter.Tendsto (fun q : ℝ × ℝ => max q.1 q.2 / 2) (nhdsWithin p unitSquare)
        (nhds 0) := by
      have : Continuous fun q : ℝ × ℝ => max q.1 q.2 / 2 := by fun_prop
      have h₀ := this.tendsto p
      rw [← h, zero_div] at h₀
      exact h₀.mono_left nhdsWithin_le_nhds
    exact hc.congr' (eventually_mem_nhdsWithin.mono fun q hq => (dist_sectorMap a hq).symm)
  · have hc : ContinuousAt turnOf p := by
      unfold turnOf
      exact continuousAt_const.add ((by fun_prop : ContinuousAt (fun p : ℝ × ℝ => p.2 - p.1) p).div
        (by fun_prop) h.ne')
    have hw : ContinuousAt (fun q => way a (turnOf q)) p :=
      (continuous_way a).continuousAt.comp hc
    refine ContinuousAt.continuousWithinAt ?_
    unfold sectorMap
    simp only [AffineMap.lineMap_apply_module]
    fun_prop

theorem sectorMap_zero (a : Port n × Bool) : sectorMap a 0 = (1 / 2, 1 / 2) := by
  rw [sectorMap, Prod.fst_zero, Prod.snd_zero, max_self, AffineMap.lineMap_apply_zero]

/-- A point is known by its distance from the middle and its place on the edge. -/
theorem eq_of_turnOf {p : ℝ × ℝ} (hp : 0 < max p.1 p.2) {t : ℝ} (h : turnOf p = t) :
    p = (max p.1 p.2 * min 1 (2 - t), max p.1 p.2 * min 1 t) := by
  subst h
  rw [turnOf]
  rcases le_total p.1 p.2 with h | h
  · rw [max_eq_right h] at hp ⊢
    have : 0 ≤ (p.2 - p.1) / p.2 := div_nonneg (by linarith) hp.le
    rw [min_eq_right (by linarith), min_eq_left (by linarith)]
    refine Prod.ext ?_ (mul_one _).symm
    field_simp
    ring
  · rw [max_eq_left h] at hp ⊢
    have : (p.2 - p.1) / p.1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
    rw [min_eq_right (a := 1) (b := 1 + _) (by linarith), min_eq_left (by linarith)]
    refine Prod.ext (mul_one _).symm ?_
    field_simp
    ring

/-- The square of a coupon with at least one arc is cut into half-sectors. -/
theorem nonempty_sectors (h : 0 < n false + n true) : Nonempty (Sectors n) := by
  refine ⟨⟨fun a p => bend (sectorMap a p), fun a =>
    bend.continuous.comp_continuousOn (continuousOn_sectorMap a), fun a p hp => ?_,
    fun a x hx => ?_, fun a y hy => ?_, fun a y hy => congrArg bend ?_,
    fun a b p hp q hq hpq => ?_, fun q hq => ?_, fun a p hp => ?_⟩⟩
  · rw [mem_unitSquare_iff, size_bend_le_one_iff, size_sectorMap a hp]
    exact max_le hp.1.2 hp.2.2
  · have e : sectorMap a (x, 0) = AffineMap.lineMap (1 / 2, 1 / 2)
        (portPlace (n a.1.1) a.1.2 (1 / 2), level a.1.1) x := by
      rcases hx.1.eq_or_lt with rfl | h₀
      · rw [AffineMap.lineMap_apply_zero]
        exact sectorMap_zero a
      · have ht : turnOf (x, 0) = 0 := by
          rw [turnOf, max_eq_left hx.1]
          field_simp
          ring
        rw [sectorMap, ht, max_eq_left hx.1, way, along_zero,
          edgePoint_of_mem _ (RibbonGraph.portPlace_mem a.1.2 (by norm_num))]
    rw [bend_apply, size_sectorMap a ⟨hx, by norm_num⟩, max_eq_left hx.1, min_eq_right hx.2, e]
    refine Prod.ext ?_ ?_
    · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul, Prod.fst_add,
        Prod.smul_fst, Prod.fst_sub]
      ring
    · simp [AffineMap.lineMap_apply]
  · have ht : turnOf (1, y) = y := by
      rw [turnOf, max_eq_left hy.2]
      ring
    have hs : 1 / 2 + outward a.2 * (y / 2) ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨h₀, h₁⟩ := hy
      cases a.2 <;> simp only [outward] <;> constructor <;> norm_num <;> linarith
    rw [bend_of_one_le (by
      rw [size_sectorMap a ⟨by norm_num, hy⟩]
      exact le_max_left 1 y), sectorMap, ht, max_eq_left hy.2, way, along_of_le_one hy.2,
      AffineMap.lineMap_apply_one, edgePoint_of_mem _ (RibbonGraph.portPlace_mem a.1.2 hs)]
  · rcases hy.1.eq_or_lt with rfl | h₀
    · rw [AffineMap.lineMap_apply_zero]
      exact sectorMap_zero _
    · have ht : turnOf (0, y) = 2 := by
        rw [turnOf, max_eq_right hy.1]
        field_simp
        ring
      rw [sectorMap, ht, max_eq_right hy.1]
  · have hpq := bend.injective hpq
    have hm : max p.1 p.2 = max q.1 q.2 := by
      have := dist_sectorMap a hp
      rw [hpq, dist_sectorMap b hq] at this
      linarith
    rcases (hp.1.1.trans (le_max_left p.1 p.2)).eq_or_lt with h₀ | h₀
    · have key : ∀ {p : ℝ × ℝ}, p ∈ unitSquare → 0 = max p.1 p.2 → p = 0 := fun hp h =>
        Prod.ext (le_antisymm ((le_max_left _ _).trans h.ge) hp.1.1)
          (le_antisymm ((le_max_right _ _).trans h.ge) hp.2.1)
      exact .inr (.inr (.inr ⟨key hp h₀, key hq (h₀.trans hm)⟩))
    · have hw : way a (turnOf p) = way b (turnOf q) := by
        rw [sectorMap, sectorMap, ← hm] at hpq
        simp only [AffineMap.lineMap_apply_module'] at hpq
        exact sub_left_injective (smul_right_injective _ h₀.ne' (add_right_cancel hpq))
      have hp' := eq_of_turnOf h₀ rfl
      have hq' := eq_of_turnOf (hm ▸ h₀) rfl
      rcases way_eq_cases a b (turnOf_mem hp) (turnOf_mem hq) hw with
        ⟨hab, ht⟩ | ⟨h₁, h₂, hab⟩ | ⟨h₁, h₂, hab⟩
      · exact .inl ⟨hab, by rw [hp', hq', ht, hm]⟩
      · rw [h₁] at hp'
        rw [h₂] at hq'
        exact .inr (.inl ⟨by rw [hp']; simp, by rw [hp', hq', hm], hab⟩)
      · rw [h₁] at hp'
        rw [h₂] at hq'
        exact .inr (.inr (.inl ⟨by rw [hp']; simp, by rw [hp', hq', hm], hab⟩))
  · obtain ⟨q, rfl⟩ := bend.surjective q
    simp only [bend.injective.eq_iff]
    rw [mem_unitSquare_iff, size_bend_le_one_iff, ← mem_unitSquare_iff, unitSquare_eq,
      mem_closedBall] at hq
    rcases (dist_nonneg (x := q) (y := (1 / 2, 1 / 2))).eq_or_lt with h₀ | h₀
    · obtain ⟨a, -⟩ := exists_way_eq h (q := (1 / 2, 0)) (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        norm_num)
      exact ⟨a, 0, ⟨by norm_num, by norm_num⟩,
        (sectorMap_zero a).trans (dist_eq_zero.1 h₀.symm).symm⟩
    · set r := 2 * dist q (1 / 2, 1 / 2) with hr
      have hr₀ : 0 < r := by linarith
      obtain ⟨a, t, ht, e⟩ := exists_way_eq h
        (q := AffineMap.lineMap ((1 / 2, 1 / 2) : ℝ × ℝ) q r⁻¹) (by
          rw [dist_lineMap_left, Real.norm_of_nonneg (by positivity), dist_comm, hr]
          field_simp)
      have hm : max (r * min 1 (2 - t)) (r * min 1 t) = r := by
        rcases le_total t 1 with h | h
        · rw [min_eq_left (by linarith), min_eq_right h, mul_one]
          exact max_eq_left (by nlinarith)
        · rw [min_eq_right (by linarith), min_eq_left h, mul_one]
          exact max_eq_right (by nlinarith)
      have ht' : turnOf (r * min 1 (2 - t), r * min 1 t) = t := by
        rw [turnOf, hm, ← mul_sub, mul_div_cancel_left₀ _ hr₀.ne']
        rcases le_total t 1 with h | h
        · rw [min_eq_right h, min_eq_left (by linarith)]
          ring
        · rw [min_eq_left h, min_eq_right (by linarith)]
          ring
      refine ⟨a, (r * min 1 (2 - t), r * min 1 t), ?_, ?_⟩
      · have h₁ : 0 ≤ min 1 (2 - t) := le_min zero_le_one (by linarith [ht.2])
        have h₂ : 0 ≤ min 1 t := le_min zero_le_one ht.1
        exact ⟨⟨by positivity, ((le_max_left _ _).trans_eq hm).trans (by linarith)⟩, by positivity,
          ((le_max_right _ _).trans_eq hm).trans (by linarith)⟩
      · rw [sectorMap, ht', e, hm]
        simp only [AffineMap.lineMap_apply_module', add_sub_cancel_right]
        rw [smul_inv_smul₀ hr₀.ne', sub_add_cancel]
  · rw [mem_frontier_iff, size_bend_eq_one_iff, size_sectorMap a hp]
    constructor
    · intro h
      rcases max_choice p.1 p.2 with h' | h' <;> rw [h'] at h
      exacts [.inl h, .inr h]
    · rintro (h | h)
      · rw [max_eq_left (h ▸ hp.2.2), h]
      · rw [max_eq_right (h ▸ hp.1.2), h]

end FurtherTheory.GraphHQFT

end
