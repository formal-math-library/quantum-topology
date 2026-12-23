/-
Drawings of a thickened trivalent ribbon graph in space.
-/
import Canon.LatticeConjectures.PlaquetteCurves
import Canon.RibbonGraph.Diagram

/-!
# A thickened ribbon graph drawn in space

A thickened trivalent ribbon graph is drawn in space by one chart for each vertex and one for each
edge. All three legs of a vertex leave its chart in the direction of the second coordinate, from
right to left in their cyclic order, the third coordinate pointing to the top sheet; the chart of
an edge meets those of its two ends in affine overlaps. Nothing is said about the knotting of the
edges.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph`: the drawings.
* `LatticeConjectures.Skein.ThickGraph.region`: the open set that is drawn.
* `LatticeConjectures.Skein.ThickGraph.pointAcross`: where the points of plaquette curves lie
  across the legs and the corners of a vertex chart.

## Main results

* `LatticeConjectures.Skein.ThickGraph.ncard_legs_le`: only vertices with at most three legs are
  drawn.
-/

open CombinatorialMapB Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

universe u

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}

/-- The chart domain of a vertex: the body lies at `y ≤ 1`, the legs at `1 < y`. -/
def vertexDom : Set (ℝ × ℝ × ℝ) :=
  Ioo (-2) 2 ×ˢ Ioo (-1) 2 ×ˢ Ioo (-1) 1

/-- The chart domain of an edge, with the length first and the coordinate to the left second. -/
def bandDom : Set (ℝ × ℝ × ℝ) :=
  Ioo 0 1 ×ˢ Ioo (-1) 1 ×ˢ Ioo (-1) 1

/-- A smooth injective map of an open set of space that keeps the standard orientation. -/
structure IsPositiveMap (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (N : Set (ℝ × ℝ × ℝ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ g N
  injOn : InjOn g N
  det_pos : ∀ p ∈ N, 0 <
    det3 (fderiv ℝ g p (1, 0, 0)) (fderiv ℝ g p (0, 1, 0)) (fderiv ℝ g p (0, 0, 1))

/-- The first coordinate of the leg of the dart `d` in the chart of its vertex, for the choice
`base` of a first leg at each vertex. The chart has room for the three legs of a trivalent vertex:
the first one is at `1`, the next one at `0` and the last one at `-1`. At a vertex with more legs
all those after the second would be at `-1`, so such a vertex cannot be drawn
(`ThickGraph.ncard_legs_le`). -/
def legPosition (Γ : CombinatorialMapB D V E F) (base : V → D) (d : D) : ℝ :=
  if d = base (Γ.vert d) then 1 else if d = Γ.rot (base (Γ.vert d)) then 0 else -1

/-- A leg of a vertex lies between `-1` and `1`. -/
theorem legPosition_mem (Γ : CombinatorialMapB D V E F) (base : V → D) (d : D) :
    legPosition Γ base d ∈ Icc (-1 : ℝ) 1 := by
  unfold legPosition
  split_ifs <;> norm_num

/-- A drawing in space of the thickened ribbon graph `Γ`, no vertex of which has more than three
legs. -/
structure ThickGraph (Γ : CombinatorialMapB D V E F) where
  /-- The first leg of a vertex, the rightmost one. -/
  base : V → D
  /-- The dart at which the chart of an edge starts. -/
  tail : E → D
  /-- The chart of a vertex. -/
  vertexMap : V → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The chart of an edge. -/
  bandMap : E → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  vert_base : ∀ v, Γ.vert (base v) = v
  edge_tail : ∀ e, Γ.edge (tail e) = e
  vertexMap_positive : ∀ v, IsPositiveMap (vertexMap v) vertexDom
  bandMap_positive : ∀ e, IsPositiveMap (bandMap e) bandDom
  bandMap_start : ∀ e, ∀ q ∈ bandDom, q.1 < 1 / 4 →
    bandMap e q = vertexMap (Γ.vert (tail e))
      (legPosition Γ base (tail e) - q.2.1 / 4, 1 + 4 * q.1, q.2.2)
  bandMap_end : ∀ e, ∀ q ∈ bandDom, 3 / 4 < q.1 →
    bandMap e q = vertexMap (Γ.vert (Γ.flip (tail e)))
      (legPosition Γ base (Γ.flip (tail e)) + q.2.1 / 4, 1 + 4 * (1 - q.1), q.2.2)
  vertexMap_disjoint : Pairwise fun v w =>
    Disjoint (vertexMap v '' vertexDom) (vertexMap w '' vertexDom)
  bandMap_disjoint : Pairwise fun e e' =>
    Disjoint (bandMap e '' bandDom) (bandMap e' '' bandDom)
  overlap : ∀ e, ∀ q ∈ bandDom, ∀ v, ∀ p ∈ vertexDom, bandMap e q = vertexMap v p →
    q.1 < 1 / 4 ∧ v = Γ.vert (tail e) ∨ 3 / 4 < q.1 ∧ v = Γ.vert (Γ.flip (tail e))

namespace ThickGraph

variable {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ)

/-- Near its vertex the leg of a dart is an end of the chart of its edge. -/
theorem exists_bandMap_eq (d : D) :
    ∃ q ∈ bandDom, G.bandMap (Γ.edge d) q =
      G.vertexMap (Γ.vert d) (legPosition Γ G.base d, 3 / 2, 0) ∧
        (q.1 < 1 / 2 ↔ d = G.tail (Γ.edge d)) := by
  rcases (Γ.edge_eq_iff _ _).1 (G.edge_tail (Γ.edge d)) with h | h
  · refine ⟨(1 / 8, 0, 0), by norm_num [bandDom], ?_, iff_of_true (by norm_num) h⟩
    rw [G.bandMap_start _ _ (by norm_num [bandDom]) (by norm_num), ← h]
    norm_num
  · have hne : d ≠ G.tail (Γ.edge d) := fun h' => Γ.flip_ne _ (h.symm.trans h')
    refine ⟨(7 / 8, 0, 0), by norm_num [bandDom], ?_, iff_of_false (by norm_num) hne⟩
    rw [G.bandMap_end _ _ (by norm_num [bandDom]) (by norm_num), ← h]
    norm_num

/-- The legs of a vertex have different positions. -/
theorem eq_of_legPosition_eq {d d' : D} (hv : Γ.vert d = Γ.vert d')
    (h : legPosition Γ G.base d = legPosition Γ G.base d') : d = d' := by
  obtain ⟨q, hq, hqd, hqt⟩ := G.exists_bandMap_eq d
  obtain ⟨q', hq', hqd', hqt'⟩ := G.exists_bandMap_eq d'
  rw [← hv, ← h, ← hqd] at hqd'
  have he : Γ.edge d = Γ.edge d' := by
    by_contra hne
    exact Set.disjoint_left.1 (G.bandMap_disjoint hne) ⟨q, hq, rfl⟩ ⟨q', hq', hqd'⟩
  rw [← he] at hqd' hqt'
  rw [(G.bandMap_positive _).injOn hq' hq hqd'] at hqt'
  have hiff := hqt.symm.trans hqt'
  rcases (Γ.edge_eq_iff _ _).1 (G.edge_tail (Γ.edge d)) with h₁ | h₁
  · exact h₁.trans (hiff.1 h₁).symm
  · have hne : d ≠ G.tail (Γ.edge d) := fun h₂ => Γ.flip_ne _ (h₁.symm.trans h₂)
    rcases (Γ.edge_eq_iff _ _).1 ((G.edge_tail (Γ.edge d)).trans he) with h₂ | h₂
    · exact absurd (hiff.2 h₂) hne
    · exact h₁.trans h₂.symm

include G in
/-- A vertex that is drawn has at most three legs. -/
theorem ncard_legs_le (v : V) : {d | Γ.vert d = v}.ncard ≤ 3 := by
  have h := ncard_le_ncard_of_injOn (s := {d | Γ.vert d = v})
    (t := (({1, 0, -1} : Finset ℝ) : Set ℝ)) (legPosition Γ G.base)
    (fun d _ => by unfold legPosition; split_ifs <;> simp)
    (fun d hd d' hd' h => G.eq_of_legPosition_eq (Eq.trans hd (Eq.symm hd')) h)
    (Finset.finite_toSet _)
  rw [ncard_coe_finset] at h
  exact h.trans Finset.card_le_three

/-- The open set of space that a drawing fills. -/
def region : Set (ℝ × ℝ × ℝ) :=
  (⋃ v, G.vertexMap v '' vertexDom) ∪ ⋃ e, G.bandMap e '' bandDom

/-- The chart of a vertex lands in the region. -/
theorem vertexMap_mem_region {v : V} {p : ℝ × ℝ × ℝ} (hp : p ∈ vertexDom) :
    G.vertexMap v p ∈ G.region :=
  Or.inl (mem_iUnion.2 ⟨v, mem_image_of_mem _ hp⟩)

/-- The chart of an edge lands in the region. -/
theorem bandMap_mem_region {e : E} {q : ℝ × ℝ × ℝ} (hq : q ∈ bandDom) :
    G.bandMap e q ∈ G.region :=
  Or.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ hq⟩)

section Points

variable {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- The first coordinate, in the chart of its vertex, of a point on the middle of an edge
(`c = false`) or on a corner (`c = true`) of a hexagon, the points being counted from the right.
The points of a leg lie in the middle half of the leg, those of a corner between two legs or,
after the last leg, left of it. -/
def pointAcross (x : Γ.SidePoint mid corner) : ℝ :=
  let r : ℝ := ((x.2.2.2 : ℕ) + 1) / ((Γ.sidePoints mid corner x.1 x.2.1 x.2.2.1 : ℕ) + 1)
  if x.2.1 then legPosition Γ G.base x.1 - 1 / 4 - r / 2
  else legPosition Γ G.base x.1 + 1 / 8 - r / 4

end Points

end ThickGraph

end LatticeConjectures.Skein
