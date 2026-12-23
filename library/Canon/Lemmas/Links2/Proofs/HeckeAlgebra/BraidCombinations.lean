import Canon.Lemmas.LMOV.Congruence.YoungElement
import Canon.Lemmas.Links2.Proofs.HeckeAlgebra.Crossings

/-!
# Combinations of braids in the Hecke algebra

The proof of the integrality theorem of Labastida, Mariño, Ooguri and Vafa maps linear combinations
of braids to the Hecke algebra.

* `Published2.Links.HeckeCrossing.crossClass_eq`: this map extends the official homomorphism from
  the braid group.
-/

open LMOV.Congruence Published2.HeckeA

namespace Published2.Links.HeckeCrossing

/-- **The class of a combination of braids** is its image under the linear extension of the official
homomorphism from the braid group to the Hecke algebra with `x = 1`, for every unit `s` and every
number of strands. -/
theorem crossClass_eq {R : Type*} [CommRing R] (s : Rˣ) (n : ℕ) :
    crossClass s n =
      MonoidAlgebra.lift R _ _ ((Units.coeHom (Hk s n)).comp (crossingHom s 1 n)) := by
  rw [crossClass, crossHom_eq]

end Published2.Links.HeckeCrossing
