/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.RhoInvariant.InfectionCobordism
import Canon.Lemmas.Knot.HalfSolvable.Exterior
import Canon.Lemmas.TopologicalFour.InfiniteRank.Infection.Pieces

/-!
# The cobordism of an infection by a knot

Infection of a closed 3-manifold `M` along a solid torus `η` by a knot `J` of the 3-sphere glues
`M × [0, 1]` to `M_J × [0, 1]`, for the zero surgery `M_J` on `J`, along `η` and the new solid torus
of the surgery.  This solid torus is isotopic to the meridian of `J`, which generates the first
homology of `M_J`, so all signatures of the cobordism vanish.

## Main results

* `FurtherTheory.RhoInvariant.exists_infectionCobordism_zeroSurgery`: the cobordism and its
  signatures.
-/

open AlgebraicTopology TopManifold TopManifold.IsEquivariantL2Signature Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.RhoInvariant

/-- **Infection by a knot.**  The new solid torus of the zero surgery on a knot extends to an open
solid torus, and the cobordism of the infection along it has signature zero over every coefficient
system. -/
theorem exists_infectionCobordism_zeroSurgery {J : Knot.Link (𝓡 3) Knot.CappedTube.Sphere₃ 1}
    (T : Knot.Tube J) (hT : T.IsZeroFramed) :
    ∃ ν : C(Circle × ℂ, T.ZeroSurgerySpace), IsOpenEmbedding ν ∧
      (∀ u v, ∀ h : ‖v‖ ≤ 1, ν (u, v) = T.newTorus (⟨v, mem_closedBall_zero_iff.2 h⟩, u)) ∧
      ∀ {M : Type} [TopologicalSpace M], IsClosedManifold 3 M → ∀ {η : Circle × ℂ → M},
        IsEmbedding η → ∀ {Γ : Type} [Group Γ], Group.IsPolyTorsionFreeAbelian Γ →
          ∀ {a : singularCochain (InfectionCobordism η ν) Γ 1}, IsGroupCocycle a →
            ∀ {z : singularChain (InfectionCobordism η ν) 4},
              singularChainBoundary (InfectionCobordism η ν) 4 z ∈ singularChainsIn
                (InfectionCobordism η ν) (boundary 4 (InfectionCobordism η ν)) 3 →
              IsEquivariantL2Signature a z 0 := by
  have := Knot.HalfSolvable.pathConnectedSpace_zeroSurgerySpace T
  obtain ⟨i⟩ := T.isDehnSurgery_zeroSurgerySpace.nonempty_chartedSpace
  obtain ⟨ν, -, hν, hnew, -, -, hH, -⟩ :=
    TopologicalFour.InfiniteRank.Infection.exists_newTorus T hT
  exact ⟨ν, hν, hnew, fun hM _ hη _ _ hΓ _ ha _ hz => isEquivariantL2Signature_infectionCobordism hM
    .of_chartedSpace hη hν.isEmbedding hH hΓ ha hz⟩

end FurtherTheory.RhoInvariant

end
