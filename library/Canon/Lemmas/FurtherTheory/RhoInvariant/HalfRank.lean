/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rho.Vanishing

/-!
# Vanishing of the equivariant signature

Let `V` be a 4-manifold over a PTFA group `Γ`.  If the equivariant intersection form has rank at
most `2 r` and vanishes on `r` independent classes, its `L²`-signature is zero.  In particular the
signature is zero if all the twisted second homology of `V` comes from the boundary, up to torsion:
then every relative cocycle is, up to a nonzero factor, the coboundary of an absolute cochain, and
the form vanishes.

## Main results

* `FurtherTheory.RhoInvariant.isEquivariantL2Signature_zero_of_isotropic`: an isotropic half.
* `FurtherTheory.RhoInvariant.isEquivariantL2Signature_zero_of_coboundary`: homology that comes
  from the boundary.
-/

open AlgebraicTopology GroupRing MulOpposite
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open TopologicalFour.LTwo FarTopology.Rho

namespace FurtherTheory.RhoInvariant

variable {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ] {a : singularCochain V Γ 1}
  {z : singularChain V 4}

/-- **Half-rank vanishing.**  The rows of any `2 r + 1` relative cocycles are dependent, and `r`
cocycles with independent rows have no intersection numbers: then the `L²`-signature is zero. -/
theorem isEquivariantL2Signature_zero_of_isotropic (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    (ha : IsGroupCocycle a)
    (hz : singularChainBoundary V 4 z ∈ singularChainsIn V (boundary 4 V) 3) {r : ℕ}
    (hrank : ∀ ψ : Fin (2 * r + 1) → equivariantCocycles a (boundary 4 V),
      ∃ c : Fin (2 * r + 1) → MonoidAlgebra ℂ Γ, c ≠ 0 ∧
        ∀ χ : equivariantCocycles a (boundary 4 V),
          ∑ i, c i * equivariantPairing a z (ψ i).1 χ.1 = 0)
    (φ : Fin r → equivariantCocycles a (boundary 4 V))
    (hφ : ∀ c : Fin r → MonoidAlgebra ℂ Γ, (∀ χ : equivariantCocycles a (boundary 4 V),
      ∑ i, c i * equivariantPairing a z (φ i).1 χ.1 = 0) → c = 0)
    (hiso : ∀ i j, equivariantPairing a z (φ i).1 (φ j).1 = 0) :
    IsEquivariantL2Signature a z 0 := by
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have hB := cocyclePairing_symm (S := boundary 4 V) ha hz
  obtain ⟨k, y, h⟩ := stable_isL2Signature_zero_of_isotropic
    (hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ) hB
    (fun x hx => let ⟨c, hc, h⟩ := hrank x; hc (hx c h)) φ hφ hiso
  refine ⟨hΓ, k, fun i => (y i).1, fun i => (y i).2, fun l ψ hψ => ?_⟩
  refine (congrArg (IsL2Signature · 0) (Matrix.ext fun i j => ?_)).mpr
    (h l fun i => ⟨ψ i, hψ i⟩)
  show _ = equivariantPairing a z _ _
  rw [val_append, val_append]

/-- **Homology that comes from the boundary.**  If every relative cocycle is, up to a nonzero
factor, the coboundary of an absolute cochain, the `L²`-signature is zero. -/
theorem isEquivariantL2Signature_zero_of_coboundary (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    (ha : IsGroupCocycle a)
    (hz : singularChainBoundary V 4 z ∈ singularChainsIn V (boundary 4 V) 3)
    (h : ∀ φ ∈ equivariantCocycles a (boundary 4 V), ∃ t : MonoidAlgebra ℂ Γ, t ≠ 0 ∧
      ∃ w, equivariantCoboundary a w = op t • φ) :
    IsEquivariantL2Signature a z 0 := by
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have h0 : ∀ φ χ : equivariantCocycles a (boundary 4 V),
      equivariantPairing a z φ.1 χ.1 = 0 := fun φ χ => by
    obtain ⟨t, ht, w, hw⟩ := h χ.1 χ.2
    have := cupValue_coboundary_eq_zero ha hz φ.2 w
    rw [hw, map_smul] at this
    exact (mul_eq_zero.1 this).resolve_right ht
  exact isEquivariantL2Signature_zero_of_isotropic hΓ ha hz (r := 0)
    (fun ψ => ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), fun χ => by simp [h0]⟩)
    Fin.elim0 (fun c _ => funext fun i => i.elim0) fun i => i.elim0

end FurtherTheory.RhoInvariant
