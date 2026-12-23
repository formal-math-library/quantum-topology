import Canon.Bridge.Proofs.CharacterVariety.Tree

/-!
# Surfaces whose pieces fix vertices and edges of the tree of `SL₂`

`Canon.CharacterVariety.PiecesFixVerticesAndEdges O ρ S` is a second version of
`Manifold3.HasFixedVerticesAndEdges` for the tree of `SL₂` over a field with a discrete valuation
ring `O`.  It leaves out that `S` is a properly embedded surface in a 3-manifold, and agrees with
the other for such surfaces.

## Main results

* `Published3.Links.AssociatedSurface.hasFixedVerticesAndEdges_iff`
* `Published3.Links.AssociatedSurface.piecesFixVerticesAndEdges_iff`
-/

open scoped MatrixGroups

namespace Published3.Links.AssociatedSurface

variable {M F : Type*} [TopologicalSpace M] [Field F] {O : ValuationSubring F}
  [IsDiscreteValuationRing O] {x₀ : M} {ρ : FundamentalGroup M x₀ →* SL(2, F)} {S : Set M}

/-- For a properly embedded surface `S` in a 3-manifold and a discrete valuation ring `O` of `F`,
the pieces of the manifold cut along `S` and the components of `S` fix vertices and edges in the
sense of `Canon.CharacterVariety.PiecesFixVerticesAndEdges` exactly when `S` has fixed vertices and
edges for the action on the Bruhat–Tits tree. -/
theorem piecesFixVerticesAndEdges_iff (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) :
    Canon.CharacterVariety.PiecesFixVerticesAndEdges O ρ S ↔
      Manifold3.HasFixedVerticesAndEdges (BruhatTitsB.tree O F) x₀ ρ S :=
  (Manifold3.hasFixedVerticesAndEdges_iff_piecesFixVerticesAndEdges (e := RingEquiv.refl F)
    (fun _ => Iff.rfl) (fun _ => rfl) hM hS).symm

/-- A set has fixed vertices and edges for the action on the Bruhat–Tits tree exactly when it is a
properly embedded surface in a 3-manifold and satisfies
`Canon.CharacterVariety.PiecesFixVerticesAndEdges`. -/
theorem hasFixedVerticesAndEdges_iff :
    Manifold3.HasFixedVerticesAndEdges (BruhatTitsB.tree O F) x₀ ρ S ↔
      TopManifold.IsTopologicalManifold 3 M ∧ TopManifold.IsProperSubmanifold 3 2 S ∧
        Canon.CharacterVariety.PiecesFixVerticesAndEdges O ρ S :=
  ⟨fun h => ⟨h.1, h.2.1, (piecesFixVerticesAndEdges_iff h.1 h.2.1).2 h⟩,
    fun h => (piecesFixVerticesAndEdges_iff h.1 h.2.1).1 h.2.2⟩

end Published3.Links.AssociatedSurface
