/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Layout
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimSegment

/-!
# Patterns of triangles on a surface less tiles

A tile is an embedded rectangle `[0, 1] × [-1, 1]` in a surface, the place where a ribbon ends.
A surface less finitely many open tiles is covered by ordered triangles, glued in pairs along
their edges but for two edges at every tile.  These go along the two halves of its boundary, as
the sides of a slit go along the halves of the circle about a slot.

## Main definitions

* `FurtherTheorems.GraphHQFT.tileEdge`: half of the boundary of a tile.
* `FurtherTheorems.GraphHQFT.GlueStep`: a point of an edge and the same point on the glued edge.
* `FurtherTheorems.GraphHQFT.IsTilePattern`: the patterns.
-/

open Set
open Relation (EqvGen)
open FieldTheoryResults.CutExterior (squared slitOffset)

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- Half of the boundary of a tile, as the side `κ` of a slit. -/
def tileEdge {X : Type} (f : ℝ × ℝ → X) (κ : Bool) (u : stdSimplex ℝ (Fin 2)) : X :=
  f (1 / 2 + 4 * (squared (slitOffset κ u)).re, -8 * (squared (slitOffset κ u)).im)

/-- A point of an edge and the same point on the glued edge. -/
def GlueStep {T : Type} (mate : T × Fin 3 → Option (T × Fin 3))
    (z z' : T × stdSimplex ℝ (Fin 3)) : Prop :=
  ∃ k k' q, mate (z.1, k) = some (z'.1, k') ∧ z.2 = stdSimplex.map (Fin.succAbove k) q ∧
    z'.2 = stdSimplex.map (Fin.succAbove k') q

/-- **A pattern on a surface less tiles**: ordered triangles that cover the surface less the open
tiles and are glued in pairs along their edges, keeping the orders and respecting the signs, but
for the two sides of every tile; nothing else is identified. -/
structure IsTilePattern {X ι T : Type} [TopologicalSpace X] (τ : ι → ℝ × ℝ → X) (ε : ι → Bool)
    (tri : T → C(stdSimplex ℝ (Fin 3), X)) (positive : T → Bool)
    (mate : T × Fin 3 → Option (T × Fin 3)) (side : ι × Bool → T × Fin 3) : Prop where
  /-- The gluing is mutual. -/
  mate_symm : ∀ a b, mate a = some b → mate b = some a
  /-- No edge is glued to itself. -/
  mate_ne : ∀ a, mate a ≠ some a
  /-- The edges that are not glued are the sides of the tiles. -/
  mate_eq_none : ∀ a, mate a = none ↔ a ∈ range side
  /-- The sides of the tiles are different edges. -/
  side_injective : Function.Injective side
  /-- Glued edges agree, end by end. -/
  tri_edge : ∀ a b, mate a = some b → ∀ q : stdSimplex ℝ (Fin 2),
    tri a.1 (stdSimplex.map a.2.succAbove q) = tri b.1 (stdSimplex.map b.2.succAbove q)
  /-- Glued edges are run through in opposite senses. -/
  direction : ∀ a b, mate a = some b →
    (positive a.1 == decide (a.2 = 1)) = !(positive b.1 == decide (b.2 = 1))
  /-- Equal points are identified by the gluing. -/
  glued : ∀ z z', tri z.1 z.2 = tri z'.1 z'.2 → EqvGen (GlueStep mate) z z'
  /-- The triangles cover the surface less the open tiles. -/
  iUnion_range : ⋃ t, range (tri t) = (⋃ i, τ i '' Ioo 0 1 ×ˢ Ioo (-1) 1)ᶜ
  /-- The sides go along the boundaries of the tiles. -/
  tri_side : ∀ i κ u,
    tri (side (i, κ)).1 (stdSimplex.map (side (i, κ)).2.succAbove u) = tileEdge (τ i) κ u
  /-- They are run through as the orientation of the tile tells. -/
  direction_side : ∀ i κ,
    (positive (side (i, κ)).1 == decide ((side (i, κ)).2 = 1)) = (ε i == κ)

end FurtherTheorems.GraphHQFT

end
