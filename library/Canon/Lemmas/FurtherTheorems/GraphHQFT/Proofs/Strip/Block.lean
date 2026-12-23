/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Sectors
import Canon.FurtherTheorems.GraphHQFT.Plexus

/-!
# Blocks of a thickened graph

The boxes of a ribbon graph are cut into blocks.  There are two of them, on its left and on its
right side, for the half of an arc next to each of its ends, up to the middle of the coupon.  A
block has coordinates `(s, y, z)`: from the middle of the arc to the middle of the coupon or the
boundary, from the strip of the graph to the side of the boxes, and along the framing.

The edge of the thickened graph between the front and the back of a strip is a sheet.  It is cut
into two triangles.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.block`: the blocks.
* `FurtherTheory.GraphHQFT.RibbonGraph.sheet`: the sheets.
* `FurtherTheory.GraphHQFT.RibbonGraph.sheetFace`: the triangles of the sheets.
-/

open Set RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box portPlace)

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- A choice of half-sectors for every coupon with arcs. -/
def Sectors.some {n : Bool → ℕ} (l : Port n) : Sectors n :=
  Classical.choice (nonempty_sectors (by
    obtain ⟨top, i⟩ := l
    have := i.pos
    cases top <;> omega))

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The sides of the halves of arcs.  The half next to an end is seen from the left for `true`,
looking from this end along the arc with the framing pointing towards the viewer. -/
abbrev Flank : Type :=
  (Fin Γ.arcs × Bool) × Bool

variable {Γ}

/-- The half-sectors of the coupon at a place. -/
def Leg.sectors (l : Γ.Leg) : Sectors fun top => (Γ.legs l.1 top).length :=
  .some l.2

/-- The part of a block in the box of the arc. -/
def armBlock (a : Γ.Flank) (p : ℝ × ℝ × ℝ) : W.W :=
  Γ.arc a.1.1 (1 / 2 + outward (a.2 == a.1.2) * (p.2.1 / 2),
    AffineMap.lineMap (1 / 2) (level a.1.2) p.1, p.2.2)

/-- The part of a block in the box of the coupon. -/
def seatBlock (l : Γ.Leg) (o : Bool) (p : ℝ × ℝ × ℝ) : W.W :=
  let q := l.sectors.map (l.2, o != l.2.1) (1 - p.1, p.2.1)
  Γ.coupon l.1 (q.1, q.2, p.2.2)

open scoped Classical in
/-- **The blocks** of the thickened graph. -/
def block (a : Γ.Flank) (p : ℝ × ℝ × ℝ) : W.W :=
  if h : ∃ l : Γ.Leg, l.tip = a.1 then
    if p.1 ≤ 1 / 2 then armBlock a (2 * p.1, p.2) else seatBlock h.choose a.2 (2 * p.1 - 1, p.2)
  else armBlock a p

theorem arm_mem_box (a : Γ.Flank) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    ((1 / 2 + outward (a.2 == a.1.2) * (p.2.1 / 2), AffineMap.lineMap (1 / 2) (level a.1.2) p.1,
      p.2.2) : ℝ × ℝ × ℝ) ∈ box := by
  obtain ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩, h⟩ := hp
  refine ⟨?_, (convex_Icc (0 : ℝ) 1).lineMap_mem (by norm_num) (level_mem _) ⟨h₀, h₁⟩, h⟩
  cases (a.2 == a.1.2) <;> simp only [outward] <;> constructor <;> norm_num <;> linarith

theorem continuousOn_armBlock (a : Γ.Flank) : ContinuousOn (armBlock a) box := by
  refine (Γ.continuousOn_thick (.inl a.1.1)).comp (Continuous.continuousOn ?_) fun p hp =>
    arm_mem_box a hp
  simp only [AffineMap.lineMap_apply]
  fun_prop

theorem seat_mem {n : Bool → ℕ} (S : Sectors n) (b) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    (1 - p.1, p.2.1) ∈ unitSquare ∧ ((S.map b (1 - p.1, p.2.1)).1,
      (S.map b (1 - p.1, p.2.1)).2, p.2.2) ∈ box := by
  have h : ((1 - p.1, p.2.1) : ℝ × ℝ) ∈ unitSquare :=
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2.1⟩
  exact ⟨h, (S.mapsTo b h).1, (S.mapsTo b h).2, hp.2.2⟩

theorem continuousOn_seatBlock (l : Γ.Leg) (o : Bool) : ContinuousOn (seatBlock l o) box := by
  refine (Γ.continuousOn_thick (.inr l.1)).comp ?_ fun p hp => (seat_mem _ _ hp).2
  have h := (l.sectors.continuousOn (l.2, o != l.2.1)).comp
    (f := fun p : ℝ × ℝ × ℝ => (1 - p.1, p.2.1)) (Continuous.continuousOn (by fun_prop))
      fun p hp => (seat_mem l.sectors (l.2, o != l.2.1) hp).1
  exact h.fst.prodMk (h.snd.prodMk (by fun_prop))

theorem joint_half_add (n i : ℕ) (e top o : Bool) (y z : ℝ) :
    joint n i e top (1 / 2 + outward (o == e) * (y / 2)) 0 z =
      (portPlace n i (1 / 2 + outward (o != top) * (y / 2)), level top, z) := by
  unfold joint
  cases e <;> cases top <;> cases o <;> norm_num [outward, ← sub_eq_add_neg] <;> congr 1 <;> ring

/-- The two parts of a block meet at the end of the arc. -/
theorem armBlock_eq_seatBlock (l : Γ.Leg) (o : Bool) {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) : armBlock (l.tip, o) (1, y, z) = seatBlock l o (0, y, z) := by
  have hs : 1 / 2 + outward (o == l.tip.2) * (y / 2) ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨h₂, h₃⟩ := hy
    cases (o == l.tip.2) <;> simp only [outward] <;> constructor <;> norm_num <;> linarith
  have h := Γ.arc_level l.1 l.2.1 l.2.2 hs hz
  rw [joint_half_add] at h
  simp only [armBlock, seatBlock, AffineMap.lineMap_apply_one, sub_zero]
  rw [Sectors.map_port _ _ _ hy]
  exact h

theorem continuousOn_block (a : Γ.Flank) : ContinuousOn (block a) box := by
  by_cases h : ∃ l : Γ.Leg, l.tip = a.1
  · have hb : block a = fun p => if p.1 ≤ 1 / 2 then armBlock a (2 * p.1, p.2) else
        seatBlock h.choose a.2 (2 * p.1 - 1, p.2) := funext fun p => dif_pos h
    rw [hb]
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro ⟨s, y, z⟩ ⟨hp, hs⟩
      obtain rfl : s = 1 / 2 := by
        have := frontier_le_subset_eq (f := fun p : ℝ × ℝ × ℝ => p.1) (g := fun _ => 1 / 2)
          continuous_fst continuous_const hs
        exact this
      have := armBlock_eq_seatBlock h.choose a.2 hp.2.1 hp.2.2
      rw [h.choose_spec] at this
      norm_num
      exact this
    · refine (continuousOn_armBlock a).comp (Continuous.continuousOn (by fun_prop)) ?_
      rintro p ⟨hp, hs⟩
      have : p.1 ≤ 1 / 2 := by
        rwa [(isClosed_le continuous_fst continuous_const).closure_eq] at hs
      exact ⟨⟨by linarith [hp.1.1], by linarith⟩, hp.2⟩
    · refine (continuousOn_seatBlock h.choose a.2).comp (Continuous.continuousOn (by fun_prop)) ?_
      rintro p ⟨hp, hs⟩
      have : 1 / 2 ≤ p.1 := by
        have h' : {p : ℝ × ℝ × ℝ | ¬ p.1 ≤ 1 / 2} ⊆ {p | 1 / 2 ≤ p.1} := fun p hp =>
          (not_le.1 hp).le
        exact closure_minimal h' (isClosed_le continuous_const continuous_fst) hs
      exact ⟨⟨by linarith, by linarith [hp.1.2]⟩, hp.2⟩
  · have hb : block a = armBlock a := funext fun p => dif_neg h
    rw [hb]
    exact continuousOn_armBlock a

/-- **The sheets**: the surfaces on the edge of the thickened graph that run along the strips, from
the back `z = -1` to the front `z = 1`. -/
def sheet (a : Γ.Flank) (p : ℝ × ℝ) : W.W :=
  block a (p.1, min 1 (2 - 2 * |p.2|), max (-1) (min 1 (2 * p.2)))

/-- The corners of the triangle of a strip next to the coupon (`near`) or to the middle of the arc,
where the diagonal of the strip rises from behind the coupon or falls.  A corner is on the side of
the coupon or not, and in front or behind. -/
def cornerBit (rises near : Bool) : Fin 3 → Bool × Bool :=
  match rises, near with
  | true, true => ![(true, false), (false, true), (true, true)]
  | false, true => ![(true, false), (false, false), (true, true)]
  | true, false => ![(true, false), (false, false), (false, true)]
  | false, false => ![(false, false), (false, true), (true, true)]

/-- The corners of the triangles of a strip in its coordinates. -/
def corner (rises near : Bool) (i : Fin 3) : ℝ × ℝ :=
  (level (cornerBit rises near i).1, outward (cornerBit rises near i).2)

theorem corner_mem (rises near : Bool) (i : Fin 3) :
    corner rises near i ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  refine ⟨level_mem _, ?_⟩
  show outward (cornerBit rises near i).2 ∈ Icc (-1 : ℝ) 1
  cases (cornerBit rises near i).2 <;> norm_num [outward]

theorem continuousOn_sheet (a : Γ.Flank) :
    ContinuousOn (sheet a) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  refine (continuousOn_block a).comp (Continuous.continuousOn (by fun_prop)) fun p hp => ?_
  refine ⟨hp.1, ⟨le_min zero_le_one ?_, min_le_left _ _⟩, le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩
  linarith [abs_le.2 hp.2]

/-- **The triangles of the sheets.** -/
def sheetFace (a : Γ.Flank) (rises near : Bool) : C(stdSimplex ℝ (Fin 3), W.W) where
  toFun q := sheet a (∑ i, q i • corner rises near i)
  continuous_toFun := (continuousOn_sheet a).comp_continuous
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
      continuous_subtype_val).smul continuous_const) fun q =>
        ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem (fun i _ => q.2.1 i) q.2.2
          fun i _ => corner_mem rises near i

variable (Γ) in
/-- The strips of the graph. -/
def core : Set W.W :=
  ⋃ a : Γ.Flank, block a '' (Icc 0 1 ×ˢ {0} ×ˢ Icc (-1) 1)

end RibbonGraph

end FurtherTheory.GraphHQFT

end
