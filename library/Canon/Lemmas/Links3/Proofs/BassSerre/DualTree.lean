/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links3.BassSerre.DualTree
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CutPieceTree

/-!
# The tree of a marked cut by discs

A cut of a space is a compact set with a collar, and `Canon.TwoSidedCut.graph` is the tree of its
pieces.  `LowDimensionalTopology.CutMarking.toPieceTree` marks this tree by vertices and by subgroups of the
fundamental group.

## Main results

* `Published3.Links.DualTree.graph_adj_iff`: the tree of a cut is the official dual tree of the set.
* `Published3.Links.DualTree.exists_toPieceTree_iso`: so is the tree of a marked cut by discs.  The
  isomorphism respects the fundamental group, and it takes the marked vertices to the components of
  the marked points.
-/

open Path.Homotopic.Quotient renaming mk → qmk
open Published3.BassSerre (dualTree dualTree_surface)
open Set Topology

namespace Published3.Links.DualTree

section Cut

variable {M : Type*} [TopologicalSpace M] {x₀ : M}

/-- The pieces over a set of the proof and those of the official tree are the same classes of
paths. -/
def pieceEquiv (x₀ : M) (W : Set M) : Canon.Piece x₀ W ≃ Port.Piece x₀ W :=
  .refl _

/-- The identification of the pieces respects the fundamental group. -/
theorem pieceEquiv_smul {W : Set M} (g : FundamentalGroup M x₀) (v : Canon.Piece x₀ W) :
    pieceEquiv x₀ W (g • v) = g • pieceEquiv x₀ W v := by
  obtain ⟨x, hx, p, rfl⟩ := v.exists_of
  rfl

variable (C : Canon.TwoSidedCut M)

/-- A compact set with a collar, in the form for which the official dual tree has its lemmas. -/
abbrev toPort : Port.TwoSidedCut M where
  surface := C.surface
  collar := C.collar
  isCompact := C.isCompact
  isOpenEmbedding := C.isOpenEmbedding
  collar_zero := C.collar_zero

/-- The two ends of an edge. -/
theorem pieceEquiv_side {a : ℝ} (ha : a ≠ 0) (e : Canon.Piece x₀ C.surface) :
    pieceEquiv x₀ C.surfaceᶜ (C.side ha e) = (toPort C).side ha (pieceEquiv x₀ C.surface e) := by
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  rfl

/-- The oriented edges. -/
theorem isPositive_iff (u v : Canon.Piece x₀ C.surfaceᶜ) :
    C.IsPositive u v ↔
      (toPort C).IsPositive (pieceEquiv x₀ C.surfaceᶜ u) (pieceEquiv x₀ C.surfaceᶜ v) := by
  refine (pieceEquiv x₀ C.surface).exists_congr fun e => ?_
  rw [Port.TwoSidedCut.minus, Port.TwoSidedCut.plus, ← pieceEquiv_side, ← pieceEquiv_side,
    Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]

/-- **The tree of a cut** is the official dual tree of the set. -/
theorem graph_adj_iff (u v : Canon.Piece x₀ C.surfaceᶜ) :
    (C.graph x₀).Adj u v ↔
      (dualTree x₀ C.surface).Adj (pieceEquiv x₀ C.surfaceᶜ u) (pieceEquiv x₀ C.surfaceᶜ v) := by
  have h : dualTree x₀ C.surface = (toPort C).graph x₀ := dualTree_surface (toPort C)
  rw [h, Canon.TwoSidedCut.graph, Port.TwoSidedCut.graph, SimpleGraph.fromRel_adj,
    SimpleGraph.fromRel_adj, isPositive_iff, isPositive_iff,
    (pieceEquiv x₀ C.surfaceᶜ).injective.ne_iff]

end Cut

variable {M : Type} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] {x₀ : M} {C : Canon.TwoSidedCut M} {ι : Type*} {J : ι → Type*}
  {κ : Type*} (K : LowDimensionalTopology.CutMarking C x₀ ι J κ)

/-- **The tree of a marked cut by discs** is the official dual tree of the set, with its action of
the fundamental group, and the vertex of a piece is the component of the point of the piece. -/
theorem exists_toPieceTree_iso
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
    (hsc : ∀ (z w : M) (η ζ : Path z w), (∀ t, η t ∈ C.surface) → (∀ t, ζ t ∈ C.surface) →
      η.Homotopic ζ) :
    ∃ φ : (K.toPieceTree hloc hsc).graph ≃g dualTree x₀ C.surface,
      (∀ (g : FundamentalGroup M x₀) v, φ (g • v) = g • φ v) ∧
        ∀ i, φ ((K.toPieceTree hloc hsc).vertex i) = .of (K.point_mem i) (qmk (K.path i)) :=
  ⟨⟨pieceEquiv x₀ C.surfaceᶜ, (graph_adj_iff C _ _).symm⟩, pieceEquiv_smul, fun _ => rfl⟩

end Published3.Links.DualTree
