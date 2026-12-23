/-
The vertices of hyperbolic pieces are cusp vertices.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FibreKinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.CuspVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.OuterVertex

/-!
# Lattice vertices are cusp vertices

At a vertex of a tree of tori whose group is a lattice in the isometries of hyperbolic space, the
groups of the edges are the free abelian subgroups of rank two.

## Main results

* `UniversalPairing.IsLatticeVertex.isCuspVertex`
-/

open Function MulAction

namespace UniversalPairing

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {v : V}

/-- **The edges at a lattice vertex are its cusps.** -/
theorem IsLatticeVertex.isCuspVertex (hT : IsTorusTree X T) (hv : IsLatticeVertex X T v) :
    IsCuspVertex X T v where
  edge := hT.nonempty_subgroupOf
  exists_edge H hH := by
    obtain ⟨ρ, c, -, -, -, -, -, h⟩ := hv
    exact h H hH
  eq_of_smul_eq ha hb hx hxv hxa hxb := hv.eq_of_smul_eq ha hb hx hxv hxa hxb

end UniversalPairing
