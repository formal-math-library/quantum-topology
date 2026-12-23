/-
The gaps in the two hexagons at a vertex dual to a tetrahedron.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualGraphTables

/-!
# The gaps at a vertex dual to a tetrahedron

The points cut the sides of the two hexagons at a vertex into gaps. The surface cut along the
chords falls at each vertex into four pieces, one for each vertex of the tetrahedron: a table
gives this vertex for every gap, and a rank that falls along adjacent gaps to the root of each
piece shows that the pieces are connected.

## Main definitions

* `LatticeConjectures.DualCellulation.gapCorner`: the vertex of the tetrahedron of a gap.
* `LatticeConjectures.DualCellulation.LocalGapAdj`: adjacency at one vertex.

## Main results

* `LatticeConjectures.DualCellulation.exists_localGapAdj_depth_lt`: the pieces are connected.
-/

namespace LatticeConjectures.DualCellulation

/-- The gaps on the hexagons at one vertex. -/
abbrev LocalGap : Type :=
  Σ k : Fin 3, Σ c : Bool, Σ top : Bool, Fin (sideCount k c top + 1)

/-- The vertex of the tetrahedron of a gap at the lower vertex. -/
def gapTable (pos : Bool) : LocalGap → Fin 4
  | ⟨k, true, _, i⟩ => ![![1, 1], ![1, 2], ![2, 2]] k (Fin.ofNat 2 i)
  | ⟨k, false, true, i⟩ => ![![2, 1], ![1, 1], ![2, 2]] k (Fin.ofNat 2 i)
  | ⟨k, false, false, i⟩ =>
    (bif pos then ![![2, 3, 0, 1], ![1, 0, 2, 1], ![2, 0, 3, 2]]
      else ![![2, 3, 0, 1], ![1, 0, 3, 1], ![2, 1, 3, 2]]) k (Fin.ofNat 4 i)

/-- The vertex of the tetrahedron of a gap. At the upper vertex the table is reversed. -/
def gapCorner (pos s : Bool) (g : LocalGap) : Fin 4 :=
  bif s then (gapTable pos g).rev else gapTable pos g

/-- The distance of a gap from the root of its piece at the vertex. -/
def gapDepth (pos : Bool) : LocalGap → ℕ
  | ⟨_, true, top, _⟩ => bif top then 1 else 2
  | ⟨k, false, true, _⟩ => ![0, 2, 2] k
  | ⟨k, false, false, i⟩ =>
    (bif pos then ![![3, 0, 0, 3], ![3, 1, 3, 3], ![3, 1, 1, 3]]
      else ![![3, 0, 0, 3], ![3, 1, 1, 3], ![3, 3, 1, 3]]) k (Fin.ofNat 4 i)

/-- The root of the piece of a vertex of the tetrahedron, on the inner edge. -/
def gapRoot (s : Bool) (v : Fin 4) : LocalGap :=
  (![⟨0, false, false, ⟨2, by decide⟩⟩, ⟨0, false, true, ⟨1, by decide⟩⟩,
    ⟨0, false, true, ⟨0, by decide⟩⟩, ⟨0, false, false, ⟨1, by decide⟩⟩] : Fin 4 → LocalGap)
      (bif s then v.rev else v)

/-- The gap on the other side of a gap of a corner. -/
def cornerAcross : LocalGap → LocalGap
  | ⟨k, true, top, i⟩ => ⟨k, true, !top, i⟩
  | g => g

/-- Two gaps at one vertex are adjacent: round an end of a side, across a corner or beside a
chord. -/
def LocalGapAdj (pos : Bool) (a b : LocalGap) : Prop :=
  (∃ k top, a = ⟨k, false, top, Fin.last _⟩ ∧ b = ⟨k, true, top, 0⟩) ∨
    (∃ k top, a = ⟨k, true, top, Fin.last _⟩ ∧ b = ⟨k + 1, false, top, 0⟩) ∨
    (a.2.1 = true ∧ b = cornerAcross a) ∨
    ∃ x : LocalPoint, a = ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.succ⟩ ∧
      b = ⟨(localChord pos x).1, (localChord pos x).2.1, (localChord pos x).2.2.1,
        (localChord pos x).2.2.2.castSucc⟩

instance (pos : Bool) (a b : LocalGap) : Decidable (LocalGapAdj pos a b) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- Adjacent gaps at a vertex have one vertex of the tetrahedron. -/
theorem gapCorner_adj : ∀ pos s (a b : LocalGap), LocalGapAdj pos a b →
    gapCorner pos s a = gapCorner pos s b := by
  decide +kernel

/-- A gap that is not a root is next to one nearer the root. -/
theorem exists_localGapAdj_depth_lt : ∀ pos (a : LocalGap), gapDepth pos a ≠ 0 →
    ∃ b, (LocalGapAdj pos a b ∨ LocalGapAdj pos b a) ∧ gapDepth pos b < gapDepth pos a := by
  decide +kernel

/-- A gap at distance zero is a root. -/
theorem eq_gapRoot_of_depth_eq_zero : ∀ pos s (a : LocalGap), gapDepth pos a = 0 →
    a = gapRoot s (gapCorner pos s a) := by
  decide +kernel

/-- The root of the piece of a vertex has this vertex. -/
theorem gapCorner_gapRoot : ∀ pos s v, gapCorner pos s (gapRoot s v) = v := by
  decide +kernel

/-- Across the inner edge the vertices of the tetrahedron are kept. -/
theorem gapCorner_inner : ∀ pos s top (i : Fin (sideCount 0 false top + 1)),
    gapCorner pos (!s) ⟨0, false, top, i.rev⟩ = gapCorner pos s ⟨0, false, top, i⟩ := by
  decide +kernel

/-- The root of a piece is seen from the other end of the inner edge as the root there. -/
theorem gapRoot_inner : ∀ s v, ∃ (top : Bool) (i : Fin (sideCount 0 false top + 1)),
    gapRoot s v = ⟨0, false, top, i⟩ ∧ gapRoot (!s) v = ⟨0, false, top, i.rev⟩ := by
  decide +kernel

/-- The vertex of the face `r` of a gap on a leg. -/
theorem exists_gapCorner_leg : ∀ pos s (k : Fin 3), k ≠ 0 → ∀ top
    (i : Fin (sideCount k false top + 1)), ∃ r : Fin 3,
      gapCorner pos s ⟨k, false, top, i⟩ = (legFace pos s k).succAbove r := by
  decide +kernel

/-- Every face of the tetrahedron is the face of a leg. -/
theorem exists_legFace_eq : ∀ pos j, ∃ (s : Bool) (k : Fin 3), k ≠ 0 ∧ legFace pos s k = j := by
  decide +kernel

/-- Every vertex of the face of a leg is the vertex of a gap on the leg. -/
theorem exists_gap_leg : ∀ pos s (k : Fin 3), k ≠ 0 → ∀ r : Fin 3,
    ∃ i : Fin (sideCount k false false + 1),
      gapCorner pos s ⟨k, false, false, i⟩ = (legFace pos s k).succAbove r := by
  decide +kernel

/-- Across a triangle the vertex of a gap is the same vertex of the triangle: it depends only on
the place of the gap on the leg, as seen from the tetrahedron that it leaves. -/
theorem gapCorner_across : ∀ pos pos' s (k k' : Fin 3), k ≠ 0 → k' ≠ 0 → ∀ top
    (i : Fin (sideCount k false top + 1)) (i' : Fin (sideCount k' false top + 1)),
      (i' : ℕ) = sideCount k false top - (i : ℕ) → ∀ r : Fin 3,
      gapCorner pos s ⟨k, false, top, i⟩ = (legFace pos s k).succAbove r →
      gapCorner pos' (!s) ⟨k', false, top, i'⟩ = (legFace pos' (!s) k').succAbove r := by
  decide +kernel

end LatticeConjectures.DualCellulation
