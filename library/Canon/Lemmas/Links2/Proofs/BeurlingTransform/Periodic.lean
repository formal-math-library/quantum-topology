/-
The Fourier multiplier in the proofs about the periodic Beltrami equation.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.PeriodicEquation
import Canon.Published2.BeurlingTransform

/-!
# The multiplier of the periodic Beltrami equation

For periodic functions of several real variables, two of which form a complex variable, the proofs
use the factor by which the Fourier coefficient at a frequency is multiplied.  It is the official
multiplier of the Beurling–Ahlfors transform at the two entries of the frequency that belong to the
complex variable.

## Main results

* `Published2.Links.BeurlingTransform.multiplier_eq`: the two multipliers are equal.
-/

namespace Published2.Links.BeurlingTransform

/-- The multiplier at the frequency `n` is the official one at `n i` and `n j`. -/
theorem multiplier_eq {d : ℕ} (i j : Fin d) (n : Fin d → ℤ) :
    FloerAnalysis.Beltrami.multiplier i j n =
      Published2.BeurlingTransform.multiplier (n i) (n j) := by
  rw [FloerAnalysis.Beltrami.multiplier, Published2.BeurlingTransform.multiplier]
  split_ifs with h
  · simp [h.1, h.2]
  · simp

end Published2.Links.BeurlingTransform
