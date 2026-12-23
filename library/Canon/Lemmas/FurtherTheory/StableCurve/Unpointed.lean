/-
There are no stable curves of genus zero without marked points.
-/
import Canon.Geometry.Manifold.RiemannSurface.Moduli

/-!
# No stable curves of genus zero without marked points

The components of a stable curve of genus `g` with `n` marked points have in total at least three
special points for each sphere and one for each torus, while the genus bounds the number of nodes.
For `g = n = 0` this leaves no curve.

## Main results

* `StableNodalCurve.isEmpty_moduli_zero_zero`.
-/

open Topology

namespace StableNodalCurve

/-- There is no stable curve of genus zero without marked points. -/
theorem isEmpty_moduli_zero_zero : IsEmpty (Moduli 0 0) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨C, -⟩ := Quot.exists_rep x
  classical
  have := C.compactSpace
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  let := Fintype.ofFinite (ConnectedComponents C.carrier)
  have hK (K : ConnectedComponents C.carrier) :
      3 ≤ 2 * Surface.genus {x // ConnectedComponents.mk x = K} +
        Nat.card {p : Fin C.nodes × Bool //
          ConnectedComponents.mk (if p.2 then (C.node p.1).2 else (C.node p.1).1) = K} := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    have hx := C.stable x
    rw [Nat.card_of_isEmpty, zero_add] at hx
    have e : connectedComponent x = {y | ConnectedComponents.mk y = ConnectedComponents.mk x} :=
      Set.ext fun y => ConnectedComponents.coe_eq_coe'.symm
    rw [e] at hx
    simp only [Set.mem_ofPred_eq, Set.coe_ofPred] at hx
    omega
  have h := Finset.sum_le_sum fun K (_ : K ∈ Finset.univ) => hK K
  have hcard : ∑ K, Nat.card {p : Fin C.nodes × Bool //
      ConnectedComponents.mk (if p.2 then (C.node p.1).2 else (C.node p.1).1) = K} =
        2 * C.nodes := by
    rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv _)]
    simp [mul_comm]
  have hg := C.genus_eq
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at hg
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcard, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at h
  omega

end StableNodalCurve
