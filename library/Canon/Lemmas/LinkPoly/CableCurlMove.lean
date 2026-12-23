import Canon.Lemmas.LinkPoly.CableCurl
import Canon.Lemmas.LinkPoly.CableCurlCircle
import Canon.Lemmas.LinkPoly.CurlFactor

/-!
# The first Reidemeister move for a knot cabled by a Chebyshev polynomial

The bracket of a planar knot diagram whose single component is coloured by the `N`-th Chebyshev
polynomial `S_N` changes under a first Reidemeister move by the twist factor
`(-1) ^ N * A ^ (N ^ 2 + 2 * N)` or its inverse.

* `LinkPoly.multiBracket_chebyshevS_kinkCode_mul`: the cabled brackets of the two one-crossing
  diagrams multiply to the square of the one of the circle, as soon as some circle with a
  positive and then a negative curl added has the cabled bracket of the circle.
* `LinkPoly.multiBracket_chebyshevS_of_addsCurl`: given that product formula, a curl added to a
  planar knot diagram multiplies the cabled bracket by the twist factor.
* `LinkPoly.multiBracketAt_chebyshevS_of_addsCurl`: the same at a unit of a commutative ring.

The proofs put together the connected sum formula for a diagram with a curl
(`LinkPoly.multiBracket_chebyshevS_mul_eval_of_addsCurl`), the circle with a curl
(`LinkPoly.multiBracket_eq_kink_of_addsCurl`) and the value on the one-crossing diagrams
(`LinkPoly.multiBracket_kinkCode_chebyshevS`).
-/

namespace LinkPoly

open Diagram LaurentPolynomial Polynomial

/-- **The two curls cancel.**  Let `U` be a planar diagram obtained from a diagram `C` with one
component and no crossing by adding a positive curl, and `U'` the diagram `U` with a negative
curl added.  If the bracket of `U'` cabled by the `N`-th Chebyshev polynomial is that of the
circle, then the product of the cabled brackets of the two one-crossing diagrams is the square
of the one of the circle. -/
theorem multiBracket_chebyshevS_kinkCode_mul {C U U' : PD} (hC1 : C.numComponentsB = 1)
    (hC0 : C.numCrossings = 0) (hU : U.IsPlanar) (h : PD.AddsCurl true C U)
    (h' : PD.AddsCurl false U U') (N : ℕ)
    (hU' : multiBracket U' (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue) :
    multiBracket (Example.kinkCode true) (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) *
        multiBracket (Example.kinkCode false) (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue ^ 2 := by
  have hU1 : U.numComponentsB = 1 := h.numComponents_eq.symm.trans hC1
  have hU0 : 0 < U.numCrossings := by
    obtain ⟨d, -⟩ := h
    exact Fin.pos d.1
  have key := multiBracket_chebyshevS_mul_eval_of_addsCurl hU hU1 hU0 h' N
  rw [hU', multiBracket_eq_kink_of_addsCurl h hC1 hC0] at key
  rw [sq]
  exact key.symm

/-- **The first Reidemeister move for the bracket of a knot cabled by a Chebyshev polynomial.**
Adding a positive curl to a planar knot diagram multiplies its bracket cabled by the `N`-th
Chebyshev polynomial by `(-1) ^ N * A ^ (N ^ 2 + 2 * N)`, and adding a negative curl by
`(-1) ^ N * A ^ (-(N ^ 2 + 2 * N))`, provided the two curls cancel: the product of the cabled
brackets of the two one-crossing diagrams is the square of the one of the circle. -/
theorem multiBracket_chebyshevS_of_addsCurl {b : Bool} {D D' : PD} (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (h : PD.AddsCurl b D D') (N : ℕ)
    (hmul : multiBracket (Example.kinkCode true) (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) *
        multiBracket (Example.kinkCode false) (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue ^ 2) :
    multiBracket D' (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      (-1) ^ N * T (if b then (N : ℤ) ^ 2 + 2 * N else -((N : ℤ) ^ 2 + 2 * N)) *
        multiBracket D (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) := by
  obtain ⟨hpos, hneg⟩ := multiBracket_kinkCode_chebyshevS N hmul
  have hs : (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue ≠ 0 :=
    eval_chebyshevS_loop_ne_zero N
  have hK : multiBracket (Example.kinkCode b) (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      (-1) ^ N * T (if b then (N : ℤ) ^ 2 + 2 * N else -((N : ℤ) ^ 2 + 2 * N)) *
        (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue := by
    cases b
    · exact hneg
    · exact hpos
  rcases Nat.eq_zero_or_pos D.numCrossings with h0 | h0
  · rw [multiBracket_eq_kink_of_addsCurl h h1 h0, hK,
      multiBracket_eq_eval_of_numCrossings_eq_zero D h0 h1]
  · have key := multiBracket_chebyshevS_mul_eval_of_addsCurl hD h1 h0 h N
    rw [hK] at key
    refine mul_right_cancel₀ hs (key.trans ?_)
    ring

/-- **The first Reidemeister move for the bracket of a knot cabled by a Chebyshev polynomial,
at a unit of a commutative ring.**  Adding a positive curl to a planar knot diagram multiplies
its bracket at `A` cabled by the `n`-th Chebyshev polynomial by `(-1) ^ n * A ^ (n * (n + 2))`,
and adding a negative curl by the inverse, provided the two curls cancel over the Laurent
polynomials. -/
theorem multiBracketAt_chebyshevS_of_addsCurl {R : Type*} [CommRing R] (A : Rˣ) {b : Bool}
    {D D' : PD} (hD : D.IsPlanar) (h1 : D.numComponentsB = 1) (h : PD.AddsCurl b D D') (n : ℕ)
    (hmul : multiBracket (Example.kinkCode true) (fun _ => Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)) *
        multiBracket (Example.kinkCode false) (fun _ => Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)) =
      (Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)).eval StateSum.loopValue ^ 2) :
    multiBracketAt A D' (fun _ => Chebyshev.S R n) =
      ((((-1) ^ n * A ^ (n * (n + 2))) ^ (if b then (1 : ℤ) else -1) : Rˣ) : R) *
        multiBracketAt A D fun _ => Chebyshev.S R n := by
  have key := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom R) A)
    (multiBracket_chebyshevS_of_addsCurl hD h1 h n hmul)
  rw [map_mul, eval₂_multiBracket, eval₂_multiBracket] at key
  simp only [Polynomial.Chebyshev.map_S] at key
  rw [key]
  congr 1
  have he : ((n : ℤ) ^ 2 + 2 * n) = ((n * (n + 2) : ℕ) : ℤ) := by push_cast; ring
  have hu : ((-1 : Rˣ) ^ n)⁻¹ = (-1) ^ n := by
    rw [← inv_pow, inv_neg_one]
  cases b
  · simp only [Bool.false_eq_true, if_false, map_mul, map_pow, map_neg, map_one,
      LaurentPolynomial.eval₂_T]
    rw [he, zpow_neg, zpow_natCast, zpow_neg_one, mul_inv, hu]
    simp
  · simp only [if_true, map_mul, map_pow, map_neg, map_one, LaurentPolynomial.eval₂_T]
    rw [he, zpow_natCast, zpow_one]
    simp

end LinkPoly
