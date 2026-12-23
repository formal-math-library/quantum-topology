/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rank.Family.Classes
import Canon.Lemmas.TopologicalTheories.Rho.Solution.RankBound
import Canon.Lemmas.FurtherTheory.RhoInvariant.Independence

/-!
# The signature of a four-manifold from a family of classes

The twisted intersection pairing of a compact four-manifold has rank at most the second Betti
number.  So its `L²`-signature is that of the intersection matrix of any family of that many
classes, if this matrix kills no row.

## Main results

* `FurtherTheory.Rho.isEquivariantL2Signature_of_gram`: the signature.
-/

open AlgebraicTopology GroupRing
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open TopologicalFour.LTwo FarTopology

noncomputable section

namespace FurtherTheory.Rho

variable {Γ : Type} [Group Γ] {W : Type} [MetricSpace W] [CompactSpace W]
  {a : singularCochain W Γ 1} {z : singularChain W 4} {D : ℕ}

/-- **The signature from a family of classes.**  As many relative cocycles as the second Betti
number, whose intersection matrix kills no row, give the `L²`-signature of a compact
four-manifold. -/
theorem isEquivariantL2Signature_of_gram (hW : IsTopologicalManifold 4 W)
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a)
    (hz : singularChainBoundary W 4 z ∈ singularChainsIn W (boundary 4 W) 3)
    (hD : Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) ≤ D)
    {φ : Fin D → singularCochain W (MonoidAlgebra ℂ Γ) 2}
    (hφ : ∀ k, φ k ∈ equivariantCocycles a (boundary 4 W))
    {G : Matrix (Fin D) (Fin D) (MonoidAlgebra ℂ Γ)}
    (hG : Matrix.of (fun k l => equivariantPairing a z (φ k) (φ l)) = G)
    (hker : ∀ d, G.vecMul d = 0 → d = 0) {s : ℝ} (hs : IsL2Signature G s) :
    IsEquivariantL2Signature a z s := by
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  subst hG
  exact (Rho.isEquivariantL2Signature_iff hW hΓ ha hz (Rho.cocyclePairing_symm ha hz)).2
    (Rank.hasPairingSignature_of_orthogonal (hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ)
      (Rho.cocyclePairing_symm ha hz) (r := 0) (Rho.not_rowsIndependent_of_rank_le hW hΓ ha hz hD)
      (fun k => ⟨φ k, hφ k⟩) hker Fin.elim0 (fun _ _ => funext fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) hs)

end FurtherTheory.Rho
