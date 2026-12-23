/-
The value at one of the vertex variable is a sum of formal series.
-/
import Canon.FieldTheoryResults.BVBFV.VertexSum
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# The value at one as a sum of formal series

Setting the vertex variable to one adds up the terms of the vertex numbers as formal series in `ħ`.

## Main results

* `FieldTheoryResults.BVBFV.isValueAtOne_iff_hasSum`: the value at one is the sum in the topology of
  coefficients.
-/

open BVBFV

namespace FieldTheoryResults.BVBFV

variable {W : GradedSpace} {F : List W.Point → StateRing} {F' : List W.Point → LaurentSeries ℂ}

/-- A functional has the value `F'` at one exactly if on every list its terms, one for each vertex
number, add up to `F'` as formal series in `ħ`: in the topology of coefficients, each of them
discrete. -/
theorem isValueAtOne_iff_hasSum :
    IsValueAtOne F F' ↔ ∀ l,
      @HasSum (ℤ → ℂ) ℕ _ (@Pi.topologicalSpace ℤ (fun _ => ℂ) fun _ => ⊥)
        (fun K e => (PowerSeries.coeff K (F l)).coeff e) (F' l).coeff (.unconditional ℕ) := by
  let : TopologicalSpace ℂ := ⊥
  have : DiscreteTopology ℂ := ⟨rfl⟩
  refine forall_congr' fun l =>
    (Pi.hasSum.trans (forall_congr' fun e => ⟨fun h => ?_, fun h => ?_⟩)).symm
  · have hf := h.summable.hasFiniteSupport_of_discreteTopology
    exact ⟨hf, h.tsum_eq.symm.trans (tsum_eq_finsum hf)⟩
  · rw [h.2, ← tsum_eq_finsum (L := .unconditional ℕ) h.1]
    exact (summable_of_hasFiniteSupport h.1).hasSum

end FieldTheoryResults.BVBFV
