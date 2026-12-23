import Canon.Lemmas.Khovanov.Odd.ArrowVectors
import Canon.Published3.Khovanov.OddArrow

/-!
# The vectors of the arrows of a resolution

Some proofs on odd Khovanov homology use for each crossing the vector `KhovanovOdd.arrowVec` of its
arrow in a resolution. It is the value of the official boundary map on the generator of the
crossing, with integers as coefficients.
-/

open Diagram OddKhovanov

namespace Published3.Links

/-- **The vector of an arrow** is the value of the official boundary map of the resolution on the
generator of the crossing. -/
theorem arrowBoundary_single {D : PD} (a : Arrows D) (s : D.State) (c : D.Crossing) :
    OddKhovanov.arrowBoundary ℤ a s (Finsupp.single c 1) = KhovanovOdd.arrowVec a s c :=
  (Finsupp.linearCombination_single ℤ 1 c).trans (one_smul ℤ _)

/-- The official boundary map is determined by these vectors, as they are its values on a basis. -/
theorem arrowBoundary_eq {D : PD} (a : Arrows D) (s : D.State) :
    OddKhovanov.arrowBoundary ℤ a s = Finsupp.linearCombination ℤ (KhovanovOdd.arrowVec a s) :=
  rfl

end Published3.Links
