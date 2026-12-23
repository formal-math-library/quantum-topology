/-
Irreducible three-manifolds with incompressible boundary have a least family of tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Side

/-!
# Cutting an irreducible manifold along a least family of tori

## Main results

* `UniversalPairing.exists_isTorusSide`: the cut, for any arcs to the components of the boundary.
-/

open BordismB Function Set FieldTheoryResults.UniversalPairing
open Canon (TwoSidedCut)

namespace UniversalPairing

/-- **An irreducible three-manifold with incompressible boundary** and a group that is not
commutative is cut along a least family of tori. -/
theorem exists_isTorusSide {S : ClosedOrientedManifold 2} [Nonempty S.carrier] {A : SigmaManifold S}
    [ConnectedSpace A.carrier] (hA : Manifold3.IsIrreducible A.carrier)
    (hAi : ∀ x, Injective (FundamentalGroup.map (boundaryInclusion A) x)) {a : A.carrier}
    (hcomm : ∃ x y : FundamentalGroup A.carrier a, ¬ Commute x y)
    (g : ∀ k : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out k))) :
    ∃ C : TwoSidedCut A.carrier, IsTorusSide C g := by
  have := secondCountableTopology_carrier A
  obtain ⟨C, hC⟩ := exists_isLeastCut ⟨A.orientation⟩ hA IsTorusSide.nonempty_boundary
  exact ⟨C, hC, hA, fun s => ⟨.mk s, ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq _).symm⟩,
    fun k => hAi _, hcomm⟩

end UniversalPairing
