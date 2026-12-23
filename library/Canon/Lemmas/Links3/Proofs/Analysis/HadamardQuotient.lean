import Canon.Other.Proofs.Lemmas.Analysis.ParametricIntegral
import Canon.Published3.Analysis.HadamardQuotient

/-!
# The quotient of Hadamard's lemma

`Canon.hadamardSlope` and the official `Published3.hadamardQuotient` are the same extension of the
difference quotient of a map along a segment. The second is stated for maps with values in a Banach
space; for an incomplete space the first is zero, the value of all integrals there.

## Main results

* `Published3.Links.hadamardSlope_eq_hadamardQuotient`: the two functions are equal.
* `Published3.Links.hadamardSlope_eq_zero`: the first function for incomplete spaces.
-/

namespace Published3.Links

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (f : E → F) (a : E)

/-- The extended difference quotients of a map with values in a Banach space are equal. -/
theorem hadamardSlope_eq_hadamardQuotient [CompleteSpace F] :
    Canon.hadamardSlope f a = hadamardQuotient f a :=
  rfl

/-- In an incomplete space all integrals are zero by convention, so that `Canon.hadamardSlope` is
zero. -/
theorem hadamardSlope_eq_zero (hF : ¬ CompleteSpace F) : Canon.hadamardSlope f a = 0 := by
  ext q
  simp [Canon.hadamardSlope, intervalIntegral, MeasureTheory.integral, hF]

end Published3.Links
