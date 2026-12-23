/-
The top coefficients of the Chebyshev polynomials `S_n` over a commutative ring, and the bracket
of a polynomial in a diagram with one component.
-/
import Canon.LinkPoly.ColoredJones
import Canon.Lemmas.LinkPoly.ChebyshevCoeff

/-!
# The top coefficients of `S_n` and the cables of a diagram with one component

The Chebyshev polynomial `S_{n+2}` begins `X ^ (n + 2) - (n + 1) X ^ n`, over every commutative
ring: its coefficients are the images of the integer coefficients
(`LinkPoly.coeff_chebyshevS_eq_intCast`), of which the two below the leading one are computed
here (`LinkPoly.coeff_chebyshevS_succ`, `LinkPoly.coeff_chebyshevS_add_two`).  On a diagram with
one component the bracket of the combination of cables that a polynomial prescribes is the sum of
its coefficients times the brackets of the cables
(`LinkPoly.polynomialBracketAt_eq_sum_support`).
-/

open Polynomial

namespace LinkPoly

/-- The coefficient of `X ^ n` in the Chebyshev polynomial `S_{n+1}` is `0`. -/
theorem coeff_chebyshevS_succ (n : ℕ) : (Chebyshev.S ℤ ((n + 1 : ℕ) : ℤ)).coeff n = 0 :=
  coeff_chebyshevS_eq_zero_of_odd (n + 1) n ⟨n, by omega⟩

/-- The coefficient of `X ^ n` in the Chebyshev polynomial `S_{n+2}` is `-(n + 1)`. -/
theorem coeff_chebyshevS_add_two : ∀ n : ℕ,
    (Chebyshev.S ℤ ((n + 2 : ℕ) : ℤ)).coeff n = -((n : ℤ) + 1)
  | 0 => by
      rw [show ((0 + 2 : ℕ) : ℤ) = 2 by norm_num, Chebyshev.S_two, coeff_sub, coeff_X_pow,
        coeff_one, if_neg (by omega), if_pos rfl, Nat.cast_zero]
      ring
  | n + 1 => by
      rw [chebyshevS_natCast_add_two, coeff_sub, coeff_X_mul, coeff_chebyshevS_add_two n,
        coeff_chebyshevS_self (n + 1)]
      push_cast
      ring

/-- The coefficients of the Chebyshev polynomial `S_n` over a commutative ring are the images of
its coefficients over the integers. -/
theorem coeff_chebyshevS_eq_intCast (R : Type*) [CommRing R] (n : ℤ) (j : ℕ) :
    (Chebyshev.S R n).coeff j = (((Chebyshev.S ℤ n).coeff j : ℤ) : R) := by
  rw [← Chebyshev.map_S (Int.castRingHom R), coeff_map, eq_intCast]

variable {R : Type*} [CommRing R]

open Diagram

/-- On a diagram with one component the bracket of the combination of cables prescribed by a
polynomial `p` is the sum of the coefficients of `p` times the brackets of the cables. -/
theorem polynomialBracketAt_eq_sum_support (A : Rˣ) (D : PD) (c : D.Component)
    (hc : ∀ i : D.Component, i = c) (p : Polynomial R) :
    polynomialBracketAt A D p = ∑ j ∈ p.support, p.coeff j * cableBracketAt A D fun _ => j := by
  unfold polynomialBracketAt
  refine Finset.sum_nbij' (fun m => m c) (fun j _ => j) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    exact (Fintype.mem_piFinset.1 hm) c
  · intro j hj
    exact Fintype.mem_piFinset.2 fun _ => hj
  · intro m _
    funext i
    rw [hc i]
  · intro j _
    rfl
  · intro m _
    have hm : m = fun _ => m c := funext fun i => by rw [hc i]
    rw [Fintype.prod_eq_single c fun i hi => absurd (hc i) hi, ← hm]

end LinkPoly
