import Canon.Lemmas.LinkPoly.CableParity
import Canon.Lemmas.LinkPoly.CutCableBracket

/-!
# The coloured Jones polynomials of a knot are Laurent polynomials in `q`

Let `D` be a planar diagram of a knot.  The Kauffman bracket of `D` cabled by the Chebyshev
polynomial `S N` is divisible, in the Laurent polynomials in `A` with integer coefficients, by
the bracket of a circle cabled by `S N`
(`LinkPoly.exists_multiBracket_chebyshevS_eq_mul_eval`): when `D` has a crossing, the quotient is
the coefficient of the identity diagram in the bracket of the cable of `D` cut open along the
parallel copies of one arc, an element of a Temperley–Lieb algebra
(`LinkPoly.multiBracket_chebyshevS_eq_eps_mul_eval`).  So the reduced coloured Jones polynomials
of `D`, which are defined as quotients, are Laurent polynomials in `A` with integer
coefficients, and only powers of `A ^ 4` occur in them
(`LinkPoly.exists_coloredJonesRatio_eq_toRatFunc`).
-/

namespace LinkPoly

open Diagram LaurentPolynomial Polynomial

/-- **The bracket of a knot cabled by a Chebyshev polynomial is divisible by that of the
unknot.**  For a planar diagram `D` of a knot, the Kauffman multi-bracket of `D` with the
Chebyshev polynomial `S N` is a Laurent polynomial with integer coefficients times the value of
`S N` at the loop value `-A ^ 2 - A ^ (-2)`, which is the multi-bracket of a circle with
`S N`. -/
theorem exists_multiBracket_chebyshevS_eq_mul_eval {D : PD} (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (o : D.Orientation) (N : ℕ) :
    ∃ c : ℤ[T;T⁻¹], multiBracket D (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      c * (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue := by
  rcases Nat.eq_zero_or_pos D.numCrossings with h0 | h0
  · exact ⟨1, (multiBracket_eq_eval_of_numCrossings_eq_zero D h0 h1 _).trans (one_mul _).symm⟩
  · obtain ⟨d₀, hd₀⟩ := D.exists_out_eq o h0 true
    exact ⟨_, multiBracket_chebyshevS_eq_eps_mul_eval hD h1 o d₀ hd₀ N⟩

/-- **The coloured Jones polynomials of a knot are Laurent polynomials in `q` with integer
coefficients.**  For a planar diagram `D` of a knot and `n ≥ 1`, the reduced coloured Jones
polynomial of colour `n`, defined as a quotient of two Laurent polynomials in `A`, is a Laurent
polynomial in `A` with integer coefficients in which only the powers `A ^ (4 * k)` occur, that
is, a Laurent polynomial in `q = A ^ (-4)`. -/
theorem exists_coloredJonesRatio_eq_toRatFunc {D : PD} (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (o : D.Orientation) {n : ℕ} (hn : 1 ≤ n) :
    ∃ g : ℤ[T;T⁻¹], coloredJonesRatio D o n = toRatFunc g ∧ ∀ k : ℤ, g.coeff k ≠ 0 → 4 ∣ k := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c, hc⟩ := exists_multiBracket_chebyshevS_eq_mul_eval hD h1 o N
  refine exists_coloredJonesRatio_eq_toRatFunc_of_eq_mul_eval hD h1 o hn c ?_
  have hN : ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) := by push_cast; ring
  rw [hN]
  exact hc

end LinkPoly
