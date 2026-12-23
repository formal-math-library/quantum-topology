import Canon.Lemmas.FiniteGauge.StateSpaceTensor

/-!
# Phases on a disjoint union

A singular chain of a disjoint union is a pair of chains, and a path transport is a pair of path
transports.  The phases of the cochains of a path transport are the products of the phases of the
two parts.
-/

namespace Published2.FiniteGauge

open _root_.FiniteGauge AlgebraicTopology BordismB

variable {G : Type*} [Group G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}

section Phase

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

/-- The phase of a gauge transformation of a disjoint union is the product of the phases of its
restrictions, on the two parts of a chain. -/
theorem chainPhase_prism_sum (τ : PathTransport (X ⊕ X') G) (h : X ⊕ X' → G)
    (y : singularChain X d) (y' : singularChain X' d) :
    chainPhase (τ.prism α h) (sumChainEquiv d (y, y')) =
      chainPhase ((τ.comap ContinuousMap.sumInl).prism α (h ∘ Sum.inl)) y *
        chainPhase ((τ.comap ContinuousMap.sumInr).prism α (h ∘ Sum.inr)) y' := by
  change chainPhase _ (sumChainMap d (y, y')) = _
  rw [sumChainMap_apply, chainPhase_add_right, chainPhase_singularChainPush,
    chainPhase_singularChainPush]
  rfl

/-- The phase of a path transport of a disjoint union is the product of the phases of its
restrictions, on the two parts of a chain. -/
theorem chainPhase_cochain_sum (τ : PathTransport (X ⊕ X') G) (a : singularChain X (d + 1))
    (a' : singularChain X' (d + 1)) :
    chainPhase (τ.cochain α) (sumChainEquiv (d + 1) (a, a')) =
      chainPhase ((τ.comap ContinuousMap.sumInl).cochain α) a *
        chainPhase ((τ.comap ContinuousMap.sumInr).cochain α) a' := by
  change chainPhase _ (sumChainMap (d + 1) (a, a')) = _
  rw [sumChainMap_apply, chainPhase_add_right, chainPhase_singularChainPush,
    chainPhase_singularChainPush]
  rfl

/-- The two parts of a boundary are the boundaries of the two parts. -/
theorem singularChainBoundary_sumChainEquiv (a : singularChain X (d + 1))
    (a' : singularChain X' (d + 1)) :
    singularChainBoundary (X ⊕ X') (d + 1) (sumChainEquiv (d + 1) (a, a')) =
      sumChainEquiv d (singularChainBoundary X (d + 1) a, singularChainBoundary X' (d + 1) a') := by
  change singularChainBoundary _ (d + 1) (sumChainMap (d + 1) (a, a')) = sumChainMap d (_, _)
  rw [sumChainMap_apply, map_add, singularChainBoundary_singularChainPush,
    singularChainBoundary_singularChainPush]
  exact (sumChainMap_apply d _ _).symm

end Phase

variable {Y Y' : ClosedOrientedManifold d}

/-- A pair of chains is a fundamental cycle of a disjoint union exactly when both are fundamental
cycles. -/
theorem isFundamentalCycle_sumChainEquiv {y : singularChain Y.carrier d}
    {y' : singularChain Y'.carrier d} :
    Manifold.IsFundamentalCycle (Y.sum Y').orientation (sumChainEquiv d (y, y')) ↔
      Manifold.IsFundamentalCycle Y.orientation y ∧ Manifold.IsFundamentalCycle Y'.orientation y' :=
  Manifold.isFundamentalCycle_sum_iff

end Published2.FiniteGauge
