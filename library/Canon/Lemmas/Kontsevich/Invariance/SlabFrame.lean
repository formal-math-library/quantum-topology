/-
Frames of slabs: families of pictures that differ by pushes of one edge in disjoint slabs.
-/
import Canon.Lemmas.Kontsevich.Invariance.Picture
import Canon.Lemmas.Vassiliev.Cube

/-!
# Frames of slabs

The knots at the corners of a resolution of a singular knot by horizontal push-offs have one
height function and differ in disjoint slabs of heights: in the slab of a double point one of the
two branches is pushed to one side or to the other. A frame of slabs records the pictures of all
the corners at once.

## Main definitions

* `Kontsevich.Invariance.SlabFrame`: a frame of `k` slabs, a bare record.
* `Kontsevich.Invariance.SlabFrame.pic`: the picture at a corner of the cube.
* `Kontsevich.Invariance.SlabFrame.pair`, `Kontsevich.Invariance.SlabFrame.word`: the pair of
  edges of the crossing of a slab, and the word of these pairs from the top.
* `Kontsevich.Invariance.SlabFrame.jump`: the difference of the forms of a pair of edges between
  the two extreme corners.
* `Kontsevich.Invariance.SlabFrame.IsAdmissible`: the conditions on a frame.
-/

open scoped ContDiff
open MeasureTheory ChordDiagram Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-- A frame of `k` slabs: edges with directions and intervals of heights, a base position of
every edge, and for each slab `l` a bump on every edge, a sign, an interval `[bot l, top l]` of
heights, two edges `fst l` and `snd l` and a level; the slabs are listed from the top by
`ord`.  The record carries no condition. -/
structure SlabFrame (k : ℕ) where
  /-- The number of edges. -/
  c : ℕ
  /-- Whether the edge is ascending. -/
  up : Fin c → Bool
  /-- The lower end of the interval of heights of the edge. -/
  lo : Fin c → ℝ
  /-- The upper end of the interval of heights of the edge. -/
  hi : Fin c → ℝ
  /-- The base position of the point of the edge at a given height. -/
  base : Fin c → ℝ → ℂ
  /-- The size of the push of the slab on the point of the edge at a given height. -/
  bump : Fin k → Fin c → ℝ → ℝ
  /-- The direction of the pushes. -/
  dir : ℂ
  /-- The truth value for which the push of the slab is in the direction `dir`. -/
  sg : Fin k → Bool
  /-- The lower end of the slab. -/
  bot : Fin k → ℝ
  /-- The upper end of the slab. -/
  top : Fin k → ℝ
  /-- The edge that the slab pushes. -/
  fst : Fin k → Fin c
  /-- The edge that the pushed edge crosses in the slab. -/
  snd : Fin k → Fin c
  /-- The level of the crossing. -/
  level : Fin k → ℝ
  /-- The slabs from the top to the bottom. -/
  ord : Fin k → Fin k

namespace SlabFrame

variable {k : ℕ} (F : SlabFrame k)

/-- The picture of the frame at the corner `ε`: every edge at its base position, pushed in each
slab by its bump in the direction `dir` if `ε l = sg l` and in the opposite direction
otherwise. -/
def pic (ε : Fin k → Bool) : Picture where
  c := F.c
  up := F.up
  lo := F.lo
  hi := F.hi
  pos g t := F.base g t +
    ((∑ l, (if ε l = F.sg l then (1 : ℝ) else -1) * F.bump l g t : ℝ) : ℂ) * F.dir

/-- The pair of the two edges of the crossing of the slab `l`, the smaller edge first. -/
def pair (l : Fin k) : Fin F.c × Fin F.c := (min (F.fst l) (F.snd l), max (F.fst l) (F.snd l))

/-- The word of the crossings of the slabs, from the top. -/
def word : Fin k → Fin F.c × Fin F.c := fun j => F.pair (F.ord j)

open Classical in
/-- The difference, between the corners all true and all false, of the forms of a pair of edges
at a height; zero unless the height is a height of both edges. -/
def jump (q : Fin F.c × Fin F.c) (t : ℝ) : ℂ :=
  if F.lo q.1 < t ∧ t < F.hi q.1 ∧ F.lo q.2 < t ∧ t < F.hi q.2 then
    (F.pic fun _ => true).form q t - (F.pic fun _ => false).form q t
  else 0

/-- The conditions on a frame of slabs: positions are continuously differentiable on the
intervals of heights; the bump of a slab is nonnegative and lives on its pushed edge, at heights
strictly inside the slab; the slabs are pairwise disjoint, listed from the top, and contain no
end of an interval of heights; the two edges of a crossing are different and live on the whole
slab; in a slab the pushed edge meets no other edge, except the second edge of the crossing at
the level of the crossing, where the bump is positive and the two edges cross at a nonzero
speed across the direction of the push, to the side given by the sign of the slab and the
directions of the two edges; and where the bump is not zero no other edge is on the line
through the pushed edge in the direction of the push. -/
structure IsAdmissible : Prop where
  /-- The direction is not zero. -/
  dir_ne : F.dir ≠ 0
  /-- The base positions are continuously differentiable. -/
  base_smooth : ∀ g, ContDiffOn ℝ 1 (F.base g) (Ioo (F.lo g) (F.hi g))
  /-- The bumps are continuously differentiable. -/
  bump_smooth : ∀ l g, ContDiffOn ℝ 1 (F.bump l g) (Ioo (F.lo g) (F.hi g))
  /-- The bumps are nonnegative. -/
  bump_nonneg : ∀ l g t, 0 ≤ F.bump l g t
  /-- A bump lives on the pushed edge of its slab, strictly inside the slab. -/
  bump_supp : ∀ l g t, F.lo g < t → t < F.hi g → F.bump l g t ≠ 0 →
    g = F.fst l ∧ t ∈ Ioo (F.bot l) (F.top l)
  /-- The level of a crossing is strictly inside its slab. -/
  level_mem : ∀ l, F.level l ∈ Ioo (F.bot l) (F.top l)
  /-- The list of the slabs from the top is a bijection. -/
  ord_bijective : Function.Bijective F.ord
  /-- An earlier slab of the list lies above a later one. -/
  ord_anti : ∀ i j, i < j → F.top (F.ord j) < F.bot (F.ord i)
  /-- No interval of heights begins in a slab. -/
  lo_notMem : ∀ l g, F.lo g ∉ Icc (F.bot l) (F.top l)
  /-- No interval of heights ends in a slab. -/
  hi_notMem : ∀ l g, F.hi g ∉ Icc (F.bot l) (F.top l)
  /-- The pushed edge lives on the whole slab. -/
  fst_alive : ∀ l, F.lo (F.fst l) < F.bot l ∧ F.top l < F.hi (F.fst l)
  /-- The second edge of the crossing lives on the whole slab. -/
  snd_alive : ∀ l, F.lo (F.snd l) < F.bot l ∧ F.top l < F.hi (F.snd l)
  /-- The two edges of a crossing are different. -/
  fst_ne_snd : ∀ l, F.fst l ≠ F.snd l
  /-- In its slab the pushed edge meets no other edge, except the second edge of the crossing
  at the level of the crossing. -/
  base_ne : ∀ l g t, g ≠ F.fst l → t ∈ Icc (F.bot l) (F.top l) → F.lo g < t → t < F.hi g →
    (g = F.snd l → t ≠ F.level l) → F.base (F.fst l) t ≠ F.base g t
  /-- Where the bump is not zero, no other edge is on the line through the pushed edge in the
  direction of the push, except the second edge of the crossing at the level of the crossing. -/
  im_ne : ∀ l g t, g ≠ F.fst l → t ∈ Icc (F.bot l) (F.top l) → F.lo g < t → t < F.hi g →
    (g = F.snd l → t ≠ F.level l) → F.bump l (F.fst l) t ≠ 0 →
    ((F.base (F.fst l) t - F.base g t) / F.dir).im ≠ 0
  /-- The two edges of a crossing meet at its level. -/
  base_level : ∀ l, F.base (F.fst l) (F.level l) = F.base (F.snd l) (F.level l)
  /-- The bump is positive at the level of the crossing. -/
  bump_level : ∀ l, 0 < F.bump l (F.fst l) (F.level l)
  /-- The side to which the pushed edge crosses the second edge. -/
  sign : ∀ l, 0 < (if F.sg l then (1 : ℝ) else -1) * (if F.up (F.fst l) then 1 else -1) *
    (if F.up (F.snd l) then 1 else -1) *
    ((deriv (F.base (F.fst l)) (F.level l) - deriv (F.base (F.snd l)) (F.level l)) / F.dir).im

end SlabFrame

end Invariance

end Kontsevich

end
