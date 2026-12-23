/-
The ring isomorphism of the proof between the arc algebra on no points and the integers is the
canonical one.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.ArcAlgebraZero
import Mathlib.Data.Int.Cast.Lemmas

/-!
# The arc algebra `H⁰`

The arc algebra on no points is the ring of integers: its isomorphism with `ℤ` in the proofs is the
inverse of Mathlib's homomorphism from the integers to a ring.
-/

namespace Published3.Links.ArcAlgebra

/-- The isomorphism `H⁰ ≅ ℤ` of the proofs is the inverse of the canonical homomorphism. -/
theorem arcAlgebraZeroEquiv_eq :
    (KhovanovArc.arcAlgebraZeroEquiv.symm : ℤ →+* KhovanovArc.ArcAlgebra 0) =
      Int.castRingHom (KhovanovArc.ArcAlgebra 0) :=
  RingHom.ext_int _ _

end Published3.Links.ArcAlgebra
