/-
The Chebyshev polynomials `S_n` over any nontrivial commutative ring: monic of degree `n`.
-/
import Canon.Lemmas.LinkPoly.ChebyshevCoeff

/-!
# Degrees of the Chebyshev polynomials `S_n` over a commutative ring

Over the integers `S_n` is monic of degree `n` (`LinkPoly.monic_chebyshevS`,
`LinkPoly.natDegree_chebyshevS`). Here the same is stated over any commutative ring, by base
change; over a nontrivial ring the polynomials `S_0, S_1, …` therefore have the degrees
`0, 1, …`.
-/

open Polynomial

namespace LinkPoly

variable (R : Type*) [CommRing R]

/-- Over any commutative ring the Chebyshev polynomial `S_n` is monic. -/
theorem monic_chebyshevS_map (n : ℕ) : (Chebyshev.S R (n : ℤ)).Monic := by
  rw [← Chebyshev.map_S (Int.castRingHom R)]
  exact (monic_chebyshevS n).map _

/-- Over a nontrivial commutative ring the Chebyshev polynomial `S_n` has degree `n`. -/
theorem degree_chebyshevS_map [Nontrivial R] (n : ℕ) : (Chebyshev.S R (n : ℤ)).degree = n := by
  rw [← Chebyshev.map_S (Int.castRingHom R), (monic_chebyshevS n).degree_map,
    degree_eq_natDegree (monic_chebyshevS n).ne_zero, natDegree_chebyshevS]

end LinkPoly
