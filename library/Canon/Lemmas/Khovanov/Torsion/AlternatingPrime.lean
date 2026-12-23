/-
Two-torsion for prime alternating codes with at least three crossings.
-/
import Canon.Lemmas.Diagram.PrimeAlternating
import Canon.Lemmas.Khovanov.Torsion.CycleTorsion
import Canon.Lemmas.Khovanov.MergeSplit

/-!
# Two-torsion for prime alternating codes

A prime alternating code with at least three crossings is adequate, and one of its two Tait graphs
has a cycle of length at least three through distinct circles.  Such a cycle gives a pairing modulo
four.

* `KhovanovB.exists_hasTwoTorsionPairing_of_isPrime`: the pairing.
-/

namespace KhovanovB

open Diagram

/-- **A prime alternating code with at least three crossings has two-torsion.**  It has a pairing
modulo four in some bidegree. -/
theorem exists_hasTwoTorsionPairing_of_isPrime {D : PD} (hP : D.IsPrime) (h : D.IsAlternating)
    (h3 : 3 ≤ D.numCrossings) : ∃ i j : ℤ, HasTwoTorsionPairing D i j := by
  have hAd := (hP.isReduced h (by omega)).isAdequate_of_isAlternating h
  obtain ⟨b, m, v, e, hm, hv, -, hl⟩ := hP.exists_cycle_stateGraph h h3
  refine exists_hasTwoTorsionPairing_of_stateGraph_cycle (isMergeSplit_of_isPlanar D.isPlanar) b
    ?_ v e hm hv hl
  cases b with
  | false => exact D.isAAdequate_iff_dartCircle_ne.1 hAd.1
  | true => exact D.isBAdequate_iff_dartCircle_ne.1 hAd.2

end KhovanovB
