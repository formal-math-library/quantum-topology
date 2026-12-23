/-
The two bimodules of a minimum agree up to homotopy.
-/
import Canon.BorderedKnot.Minimum.Reduced

/-!
# The two bimodules of a minimum

The bimodule `Min^c` of a minimum is the iterated product `BorderedKnot.minimum`, and
`BorderedKnot.reducedMinimum` is its model on partial Kauffman states.  They are homotopy equivalent
at every place `c` and for all directions of the strands.

## Main results

* `FurtherNotions.reducedMinimum_homotopyEquivalent`: the two bimodules are homotopy equivalent.
-/

namespace FurtherNotions

open BorderedKnot FurtherTheory

/-- Let `S` be any set of upward points below a minimum at `c`; the upward points above it are those
of `S`, moved, and one of the two ends of the minimum.  Its model on partial Kauffman states is
homotopy equivalent to its bimodule `Min^c`, the iterated product. -/
theorem reducedMinimum_homotopyEquivalent {m c : ℕ} (k : ℕ) (hc : 1 ≤ c) (hm : c ≤ m + 1)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 m) (leftUp : Bool) :
    DAHomotopyEquivalent (reducedMinimum (m + 2) (k + 1) c (maximumPoints c leftUp S))
      (minimum (m + 2) (k + 1) c (maximumPoints c leftUp S)) := by
  have hs : ∀ t ∈ S, (shiftUp c t ≠ c ∧ shiftUp c t ≠ c + 1) ∧
      1 ≤ shiftUp c t ∧ shiftUp c t ≤ m + 2 := fun t ht => by
    have := Finset.mem_Icc.1 (hS ht)
    unfold shiftUp; split <;> omega
  refine minimum_homotopyEquivalent c hc (by omega) _ (fun a ha => Finset.mem_Icc.2 ?_) ?_
  · obtain rfl | ha := Finset.mem_insert.1 ha
    · split <;> omega
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ha
      exact (hs t ht).2
  · have h : c ∉ S.image (shiftUp c) ∧ c + 1 ∉ S.image (shiftUp c) := by
      simp only [Finset.mem_image, not_exists, not_and]
      exact ⟨fun t ht => (hs t ht).1.1, fun t ht => (hs t ht).1.2⟩
    cases leftUp <;> simp [maximumPoints, h.1, h.2]

end FurtherNotions
