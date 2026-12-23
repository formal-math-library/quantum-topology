/-
The coloured vertex sum of an oriented diagram code as a sum over crossings.
-/
import Canon.Lemmas.ColoredJones.Tail.BandVertexSum

/-!
# The coloured vertex sum as a sum over crossings

The coloured vertex sum `Diagram.PD.vertexSum` of a diagram code weighs a state by one factor for
each crossing and one for each end of an arc.  For an oriented diagram the factors of the ends can
be distributed over the crossings, and the sum has one factor `Diagram.PD.crossingKernel` for each
crossing, which depends on the strands that come in and go out there.

## Main results

* `FurtherNotions.ColouredJones.vertexSum_eq_sum_crossingKernel`: the vertex sum in this form.
-/

open Finset Diagram.PD

namespace FurtherNotions.ColouredJones

variable (D : Diagram.PD) (o : D.Orientation) {R : Type*} [CommRing R] (η A : Rˣ)
  (φ : PowerSeries ℤ →+* R)

/-- **The coloured vertex sum of an oriented diagram code**: a sum over the numbers of strands at
the darts, with one factor for each crossing, one for the turning and one for each free circle. -/
theorem vertexSum_eq_sum_crossingKernel (τ : D.Dart → ℤ) (N : ℕ) :
    D.vertexSum η A φ τ N =
      (∑ m ∈ (Fintype.piFinset fun _ : D.Dart => range (N + 1)).filter
          fun m => ∀ d, m d + m (D.edge d) = N,
        ((η ^ ∑ d, τ d * (m d : ℤ) : Rˣ) : R) *
          ∏ c, crossingKernel η A φ (D.crossingKind o c) N N (m (D.inUnder o c)) (m (D.inOver o c))
            (m (D.outUnder o c)) (m (D.outOver o c))) * loopWeight η N ^ D.loops := by
  have hsub : D.vertexStates N = ((Fintype.piFinset fun _ : D.Dart => range (N + 1)).filter
      fun m => ∀ d, m d + m (D.edge d) = N).filter
        fun m => ∀ c, ∑ i : ZMod 4, m (c, i) = 2 * N ∧ N ≤ D.underSum m c := by
    rw [vertexStates, filter_filter]
    refine filter_congr fun m _ => ?_
    exact ⟨fun h => ⟨h.1, fun c => ⟨h.2.1 c, h.2.2 c⟩⟩,
      fun h => ⟨h.1, fun c => (h.2 c).1, fun c => (h.2 c).2⟩⟩
  rw [vertexSum, hsub, sum_filter]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  have he := (mem_filter.1 hm).2
  simp only [D.crossingKernel_eq_localFactor o η A φ he]
  rw [Fintype.prod_ite_zero]
  split_ifs with h
  · have hG : ∏ c : D.Crossing, ((∏ i : ZMod 4, D.endSymbol o φ N m (c, i) : Rˣ) : R) = 1 := by
      rw [← Units.coe_prod, ← Fintype.prod_prod_type (f := D.endSymbol o φ N m),
        D.prod_endSymbol o φ he, Units.val_one]
    rw [prod_mul_distrib, hG, mul_one, prod_localFactor, vertexWeight, weightTurnExponent,
      zpow_add, ← mul_assoc]
    simp only [Units.val_mul]
    ring
  · rw [mul_zero]

end FurtherNotions.ColouredJones
