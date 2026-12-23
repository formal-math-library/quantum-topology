/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.RhoInvariant.Deformation
import Canon.Lemmas.FurtherTheory.RhoInvariant.HalfRank
import Canon.Lemmas.TopManifold.Closed

/-!
# The signature of a manifold that deforms into its boundary

If a 4-manifold deforms into its boundary, all its twisted homology comes from the boundary and its
equivariant signature is zero, over every coefficient system in a PTFA group.  The product
`M × [0, 1]` of a closed 3-manifold with an interval deforms to its boundary component `M × {0}`.

## Main results

* `FurtherTheory.RhoInvariant.isEquivariantL2Signature_zero_of_deformation`: the signature is zero.
* `FurtherTheory.RhoInvariant.isEquivariantL2Signature_prod_unitInterval`: the case of a product.
-/

open AlgebraicTopology TopManifold TopManifold.IsEquivariantL2Signature

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {Γ : Type} [Group Γ]

/-- **Deformations into the boundary.**  A 4-manifold that deforms into its boundary has signature
zero over every coefficient system. -/
theorem isEquivariantL2Signature_zero_of_deformation {V : Type} [TopologicalSpace V]
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) {a : singularCochain V Γ 1} (ha : IsGroupCocycle a)
    {z : singularChain V 4} (hz : singularChainBoundary V 4 z ∈ singularChainsIn V (boundary 4 V) 3)
    {H : C(ℝ × V, V)} (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) ∈ boundary 4 V) :
    IsEquivariantL2Signature a z 0 := by
  refine isEquivariantL2Signature_zero_of_coboundary hΓ ha hz fun φ hφ =>
    ⟨1, one_ne_zero, ?_⟩
  obtain ⟨w, -, hw⟩ := exists_coboundary_eq_of_deformation ha h0 h1 (T := ∅)
    (fun x hx => hx.elim) hφ.2 hφ.1
  exact ⟨w, by rw [hw, MulOpposite.op_one, one_smul]⟩

variable {M : Type} [TopologicalSpace M]

/-- The deformation of `M × [0, 1]` to `M × {0}`. -/
def pushDown (M : Type) [TopologicalSpace M] : C(ℝ × (M × unitInterval), M × unitInterval) :=
  ⟨fun p => (p.2.1, unitInterval.symm (Set.projIcc 0 1 zero_le_one p.1) * p.2.2), by fun_prop⟩

/-- **Products.**  The product of a closed 3-manifold with an interval has signature zero over every
coefficient system. -/
theorem isEquivariantL2Signature_prod_unitInterval (hM : IsClosedManifold 3 M)
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) {a : singularCochain (M × unitInterval) Γ 1}
    (ha : IsGroupCocycle a) {z : singularChain (M × unitInterval) 4}
    (hz : singularChainBoundary (M × unitInterval) 4 z ∈
      singularChainsIn (M × unitInterval) (boundary 4 (M × unitInterval)) 3) :
    IsEquivariantL2Signature a z 0 :=
  isEquivariantL2Signature_zero_of_deformation hΓ ha hz (H := pushDown M)
    (fun x => by simp [pushDown]) fun x => by
      rw [hM.boundary_prod_unitInterval]
      simp [pushDown]

end FurtherTheory.RhoInvariant

end
