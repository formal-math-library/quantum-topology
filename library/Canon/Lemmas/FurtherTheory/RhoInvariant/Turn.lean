/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.RhoInvariant.Deformation
import Canon.Lemmas.FurtherTheory.RhoInvariant.HalfRank

/-!
# The signature of a 4-manifold that turns

Let a compact 4-manifold turn once, so that a deformation of the identity ends at the identity, and
let the coefficient system take a central value other than `1` on the loop that a point describes.
Then multiplication by this value is homotopic to the identity, so the twisted homology is torsion
and the equivariant signature is zero.  In particular the product of a 3-manifold with a circle has
signature zero over every system that does not vanish on the circle and is central there.

## Main results

* `FurtherTheory.RhoInvariant.isEquivariantL2Signature_zero_of_turn`: the signature is zero.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing MulOpposite SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour.InfiniteRank

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ] {a : singularCochain V Γ 1}
  {z : singularChain V 4} {H : C(ℝ × V, V)}

/-- The end of a full turn changes no simplex. -/
theorem map_deformationEnd_of_turn (h1 : ∀ x, H (1, x) = x) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌) :
    (TopCat.toSSet.map (TopCat.ofHom (deformationEnd H))).app (op ⦋n⦌) σ = σ :=
  ext_toMap fun t => h1 (toMap σ t)

/-- A system with a central value on the loop of one point has this value on the loops of all
points. -/
theorem trackValue_eq_of_turn [PathConnectedSpace V] (ha : IsGroupCocycle a)
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) = x) {x : V}
    (hx : trackValue a H x ∈ Subgroup.center Γ) (y : V) : trackValue a H y = trackValue a H x := by
  let γ : Path x y := PathConnectedSpace.somePath x y
  have h := trackValue_mul ha h0 (ofPath γ)
  have e0 : toMap (ofPath γ) (stdSimplex.vertex 0) = x := by simp [toMap_ofPath]
  have e1 : toMap (ofPath γ) (stdSimplex.vertex 1) = y := by simp [toMap_ofPath]
  rw [pullCochain, map_deformationEnd_of_turn h1, e0, e1, ← Subgroup.mem_center_iff.1 hx] at h
  exact (mul_left_cancel h).symm

/-- **A 4-manifold that turns** along loops with one central value other than `1` has equivariant
signature zero. -/
theorem isEquivariantL2Signature_zero_of_turn [PathConnectedSpace V]
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a)
    (hz : singularChainBoundary V 4 z ∈ singularChainsIn V (boundary 4 V) 3)
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) = x) {x : V}
    (hx : trackValue a H x ∈ Subgroup.center Γ) (hx1 : trackValue a H x ≠ 1) :
    IsEquivariantL2Signature a z 0 := by
  set u := trackValue a H x
  refine isEquivariantL2Signature_zero_of_coboundary hΓ ha hz fun φ hφ =>
    ⟨MonoidAlgebra.single u 1 - 1, fun h => hx1 (MonoidAlgebra.single_left_injective one_ne_zero
      ((sub_eq_zero.1 h).trans MonoidAlgebra.one_def)), prismPull a H φ, ?_⟩
  rw [equivariantCoboundary_prismPull ha h0 hφ.2]
  funext σ
  show gaugePull a H φ σ - φ σ = φ σ * (MonoidAlgebra.single u 1 - 1)
  rw [gaugePull, trackValue_eq_of_turn ha h0 h1 hx, pullCochain, map_deformationEnd_of_turn h1,
    mul_sub, mul_one]
  exact congrArg (· - φ σ) (MonoidAlgebra.single_commute
    (fun g => (Subgroup.mem_center_iff.1 hx g).symm) (fun c => Commute.one_left c) (φ σ)).eq

end FurtherTheory.RhoInvariant

end
