/-
Common bends of two smooth splittings of a three-manifold.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Bridge.Proofs.Heegaard.Stable.BendStabilisation
import Canon.Bridge.Proofs.Heegaard.Stable.Confluence

/-!
# Common bends of two smooth splittings

The first halves of two smooth Heegaard splittings of a closed connected three-manifold have
bends which are moved into one another by flows: the ordered form of the theorem of Reidemeister
and Singer, with the moves at the end.

## Main results

* `HandleCalculus.PieceSplitting.exists_bends_of_splittings`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.PieceSplitting

open Bridge Bridge.Stable Canon Manifold3

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {g g' : ℕ}
  {H₁ H₂ H₁' H₂' : Set M.carrier}

/-- The interior of the first half of a smooth splitting is the lower side of a node. -/
theorem exists_node_lowSide_eq_interior (h : IsSmoothHeegaardSplitting g H₁ H₂) :
    ∃ N : SplittingNode M, N.genus = g ∧ N.middle.lowSide = interior H₁ := by
  obtain ⟨N, hg, h₁, -⟩ := exists_node_of_isSmoothHeegaardSplitting h
  exact ⟨N, hg, by rw [← h₁, (isFlatSide_lowSide N).interior_closure]⟩

/-- The interior of the first half of a smooth splitting is a flat side. -/
theorem isFlatSide_interior (h : IsSmoothHeegaardSplitting g H₁ H₂) :
    IsFlatSide (interior H₁) := by
  obtain ⟨N, -, hN⟩ := exists_node_lowSide_eq_interior h
  exact hN ▸ isFlatSide_lowSide N

/-- The first halves of two smooth splittings have bends which flows move into one another. -/
theorem exists_bends_of_splittings (h : IsSmoothHeegaardSplitting g H₁ H₂)
    (h' : IsSmoothHeegaardSplitting g' H₁' H₂') :
    ∃ W W', Relation.ReflTransGen IsBend (interior H₁) W ∧
      Relation.ReflTransGen IsBend (interior H₁') W' ∧ IsFlowMovable 3 W W' := by
  obtain ⟨N, -, hN⟩ := exists_node_lowSide_eq_interior h
  obtain ⟨N', -, hN'⟩ := exists_node_lowSide_eq_interior h'
  obtain ⟨W, W', hW, hW', hm⟩ := exists_bends_isFlowMovable N N'
  exact ⟨W, W', hN ▸ hW, hN' ▸ hW', hm⟩

end HandleCalculus.PieceSplitting

end
