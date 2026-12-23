/-
Closed oriented surfaces with a Lagrangian subgroup as marked surfaces without points.
-/
import Canon.TopologicalTheories.ConformalBlocks.FlatSections

/-!
# Surfaces without marked points

A closed oriented surface with a Lagrangian subgroup is a marked surface without marked points; its
flat sections are compared along a diffeomorphism with no change of the tensors.

## Main definitions

* `LaszloTransport.unmarked`: a surface with a Lagrangian subgroup as a marked surface.

## Main results

* `LaszloTransport.eq_of_isPushforward`: the push-forward of a form is the form.
-/

open BordismB BordismB.MarkedSurface CFT FarTopology.ConformalBlocks LieAlgebra QuantumGroup

noncomputable section

namespace LaszloTransport

/-- A closed oriented surface with a Lagrangian subgroup, without marked points. -/
def unmarked (S : BordismB.ClosedOrientedManifold 2)
    {L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.carrier ℤ 1)}
    (hL : S.IsCupLagrangian L) : MarkedSurface where
  surface := S
  points := ∅
  ray p := absurd p.2 (Finset.notMem_empty _)
  lagrangian := L
  isIntegralLagrangian := hL

instance {S : BordismB.ClosedOrientedManifold 2}
    {L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.carrier ℤ 1)}
    (hL : S.IsCupLagrangian L) : IsEmpty (unmarked S hL).points :=
  Finset.isEmpty_coe_sort.2 rfl

/-- On a surface without marked points the push-forward of a form is the form. -/
theorem eq_of_isPushforward {N K : ℕ} {hN : 2 ≤ N} {S : MarkedSurface} [IsEmpty S.points] {m : ℕ}
    {φ : Morphism.MarkedDiffeo S S} {l : S.points → Weight N K}
    {hl : ∀ p : S.points, l ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = l p}
    {Φ Φ' : Module.Dual ℂ (StateSpace hN l m)} (h : IsPushforward hN φ l l hl Φ Φ') : Φ' = Φ :=
  PiTensorProduct.ext (MultilinearMap.ext fun u => h u u (fun p => isEmptyElim p) fun _ => rfl)

end LaszloTransport

end
