/-
The disc between the two edges of a fork and the rim.
-/
import Canon.Skein.StripGraph

/-!
# Fork discs

The surface `0 ≤ ρ` contains a banded graph with two edges which run from a trivalent vertex to two
univalent ones on the rim `ρ = 0`.  These edges, the disc of the vertex and the part of the surface
between them and the rim make up a closed disc.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsRimArc`: a smooth arc on the rim.
* `FurtherTheorems.GraphLikeBasis.IsForkDisc`: the closed disc.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ}

/-- The closed strip of the edge `e`. -/
abbrev edgeStrip (G : Skein.StripGraph F nV nE) (e : Fin nE) : Set F :=
  G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)

/-- The end of the strip of an edge at the half-edge `h`. -/
abbrev stripEnd (G : Skein.StripGraph F nV nE) (h : Fin nE × Bool) : Set F :=
  (fun s => G.strip h.1 (if h.2 then 1 else 0, s)) '' Icc (-1) 1

/-- The curve `c` runs along the rim `ρ = 0` with nowhere vanishing velocity, and embeds the
interval `[-2, 2]`. -/
structure IsRimArc (ρ : F → ℝ) (c : ℝ → F) : Prop where
  /-- The curve is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c
  /-- Its velocity vanishes nowhere. -/
  mfderiv_ne_zero : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t ≠ 0
  /-- It lies on the rim. -/
  eq_zero : ∀ t, ρ (c t) = 0
  /-- It is embedded on a long interval. -/
  injOn : InjOn c (Icc (-2) 2)

/-- The set `B` is a **fork disc** in the surface `0 ≤ ρ`: a closed disc which contains the disc of
the vertex of the half-edges `h₁`, `h₂`, `h₃` and the strips of `h₁` and `h₂`, which end at the rim.
It meets the rest of the graph in the end of the strip of `h₃` only, and the rim in the piece
`[-1, 1]` of the arc `c`, which runs from the end of `h₁` to that of `h₂`. -/
structure IsForkDisc (G : Skein.StripGraph F nV nE) (h₁ h₂ h₃ : Fin nE × Bool) (ρ : F → ℝ)
    (c : ℝ → F) (B : Set F) : Prop where
  /-- The set is a closed disc. -/
  homeomorph : Nonempty (B ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  /-- It lies in the surface. -/
  nonneg : ∀ x ∈ B, 0 ≤ ρ x
  /-- It contains the disc of the vertex. -/
  vertex : G.disc (G.ends h₃.1 h₃.2) ⊆ B
  /-- It contains the first strip. -/
  left : edgeStrip G h₁.1 ⊆ B
  /-- It contains the second strip. -/
  right : edgeStrip G h₂.1 ⊆ B
  /-- It meets the third strip in its end at the vertex. -/
  stick : B ∩ edgeStrip G h₃.1 = stripEnd G h₃
  /-- It does not meet the other strips. -/
  strips : ∀ e, e ≠ h₁.1 → e ≠ h₂.1 → e ≠ h₃.1 → Disjoint B (edgeStrip G e)
  /-- It does not meet the discs of the other vertices, up to univalent ones. -/
  discs : ∀ v, (G.halfEdges v).card ≠ 1 → v ≠ G.ends h₃.1 h₃.2 → Disjoint B (G.disc v)
  /-- The curve runs along the rim. -/
  isRimArc : IsRimArc ρ c
  /-- The disc meets the rim in a piece of the arc. -/
  rim : B ∩ {x | ρ x = 0} = c '' Icc (-1) 1
  /-- This piece begins with the end of the first strip and ends with that of the second. -/
  ends : ∃ a b, -1 < a ∧ a < b ∧ b < 1 ∧ stripEnd G (h₁.1, !h₁.2) = c '' Icc (-1) a ∧
    stripEnd G (h₂.1, !h₂.2) = c '' Icc b 1
  /-- The other univalent vertices are not on the arc. -/
  off : ∀ h ∈ G.pointEnds, h.1 ≠ h₁.1 → h.1 ≠ h₂.1 → Disjoint (c '' Icc (-2) 2) (stripEnd G h)
  /-- The disc is a neighbourhood of the inner points of the piece. -/
  mem_nhdsWithin : ∀ t ∈ Ioo (-1 : ℝ) 1, B ∈ 𝓝[{x | 0 ≤ ρ x}] c t

end FurtherTheorems.GraphLikeBasis
