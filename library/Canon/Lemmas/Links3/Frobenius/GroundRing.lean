/-
The Frobenius structures on the ground ring.
-/
import Canon.Published2.FrobeniusAlgebra
import Canon.Published3.Frobenius.Structures

/-!
# The Frobenius structures on the ground ring

## Main statement

* `Published3.Frobenius.groundRing_one`: the Frobenius structure `S_l` of the ground ring with the
  unit `l = 1` is the one with the identity as counit.
-/

namespace Published3.Frobenius

/-- The Frobenius structure `S_1` on the ground ring is the one whose counit is the identity. -/
theorem groundRing_one (k : Type*) [CommRing k] :
    groundRing (1 : kˣ) = Published2.FrobeniusAlgebra.ground k := by
  simp [groundRing, Published2.FrobeniusAlgebra.ground]

end Published3.Frobenius
