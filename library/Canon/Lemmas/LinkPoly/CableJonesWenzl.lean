import Canon.LinkPoly.MultiBracket
import Canon.Lemmas.LinkPoly.ChebyshevLoop
import Canon.Lemmas.LinkPoly.PolynomialExpansion
import Canon.Lemmas.TemperleyLieb.TraceJonesWenzl

/-!
# The bracket of a knot cabled by a Chebyshev polynomial, through the Temperley–Lieb algebra

For a diagram `D` with one component, suppose that the cables of `D` are the closures of a
family `W n` of combinations of Temperley–Lieb diagrams on `n` strands, in the sense that the
Markov trace of `W n` is the Kauffman bracket of the cable with `n` strands, and that cups and
caps pass through the family.  Then the Kauffman multi-bracket of `D` with the Chebyshev
polynomial `S N` is the coefficient of the identity diagram in `W N` times the value of `S N` at
the value of a loop, that is, times the multi-bracket of a circle with `S N`
(`LinkPoly.multiBracket_chebyshevS_of_slides`).  The quotient is a Laurent polynomial with
integer coefficients: the Jones–Wenzl elements and their denominators are used in the proof, in
`Canon.Lemmas.TemperleyLieb.TraceJonesWenzl`, and do not appear in the statement.
-/

open Polynomial LaurentPolynomial Diagram

namespace LinkPoly

/-- The Chebyshev polynomial `S_n` does not vanish at the value `-A² - A⁻²` of a loop. -/
theorem eval_chebyshevS_loop_ne_zero (n : ℕ) :
    (Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)).eval (-T 2 - T (-2) : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h
  have h1 := T_sub_mul_aeval_chebyshevS n
  rw [Chebyshev.aeval_S, h, mul_zero] at h1
  have h2 : (T (2 * (n : ℤ) + 2) : ℤ[T;T⁻¹]) = T (-(2 * (n : ℤ) + 2)) := by
    have h3 : ((-1 : ℤ[T;T⁻¹]) ^ n) * ((-1) ^ n *
        (T (2 * (n : ℤ) + 2) - T (-(2 * (n : ℤ) + 2)))) = 0 := by rw [← h1, mul_zero]
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at h3
    exact sub_eq_zero.1 h3
  have h4 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff (2 * (n : ℤ) + 2)) h2
  simp only [T_apply, ↓reduceIte, neg_add_rev, Int.reduceNeg, left_eq_ite_iff, one_ne_zero,
    imp_false, Decidable.not_not] at h4
  omega

/-- **Divisibility of the bracket of a knot cabled by a Chebyshev polynomial.**  Let `D` be a
diagram with one component and let `W n` be a combination of Temperley–Lieb diagrams on `n`
strands with coefficients Laurent polynomials, for every `n`, such that the Markov trace of
`W n` is the Kauffman bracket of the cable of `D` with `n` strands, and cups and caps pass
through the family.  Then the multi-bracket of `D` with the Chebyshev polynomial `S N` is the
coefficient of the identity diagram in `W N`, a Laurent polynomial, times the value of `S N` at
the value of a loop. -/
theorem multiBracket_chebyshevS_of_slides (D : PD) (h : Fintype.card D.Component = 1)
    (W : ∀ n : ℕ, TemperleyLiebB.Diagram n n →₀ ℤ[T;T⁻¹])
    (htr : ∀ n : ℕ, TemperleyLiebB.markovTrace ℤ[T;T⁻¹] (-T 2 - T (-2)) n (W n) =
      kauffmanBracket (D.cable fun _ => n))
    (hcup : ∀ (n j : ℕ) (hj : j ≤ n),
      TemperleyLiebB.compose (-T 2 - T (-2) : ℤ[T;T⁻¹])
          (Finsupp.single (TemperleyLiebB.Diagram.cupAt j hj) 1) (W (n + 2)) =
        TemperleyLiebB.compose (-T 2 - T (-2) : ℤ[T;T⁻¹]) (W n)
          (Finsupp.single (TemperleyLiebB.Diagram.cupAt j hj) 1))
    (hcap : ∀ (n j : ℕ) (hj : j ≤ n),
      TemperleyLiebB.compose (-T 2 - T (-2) : ℤ[T;T⁻¹]) (W (n + 2))
          (Finsupp.single (TemperleyLiebB.Diagram.capAt j hj) 1) =
        TemperleyLiebB.compose (-T 2 - T (-2) : ℤ[T;T⁻¹])
          (Finsupp.single (TemperleyLiebB.Diagram.capAt j hj) 1) (W n))
    (N : ℕ) :
    multiBracket D (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      TemperleyLiebB.TL.eps ℤ[T;T⁻¹] (-T 2 - T (-2)) N (W N) *
        (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval (-T 2 - T (-2) : ℤ[T;T⁻¹]) := by
  rw [← TemperleyLiebB.traceSum_markovTrace_of_slides (-T 2 - T (-2) : ℤ[T;T⁻¹]) W hcup hcap N
    fun j _ => eval_chebyshevS_loop_ne_zero j]
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.1 h
  let _ : Unique D.Component := ⟨⟨i₀⟩, hi₀⟩
  have e : multiBracket D (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      ∑ j ∈ (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).support,
        (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).coeff j * kauffmanBracket (D.cable fun _ => j) := by
    unfold multiBracket multiBracketAt kauffmanBracket
    exact sum_piFinset_prod_coeff_mul_of_unique (R := ℤ[T;T⁻¹])
      (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ))
      fun m => bracketAt (isUnit_T (R := ℤ) 1).unit (D.cable m)
  rw [e, TemperleyLiebB.traceSum_apply, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun j _ => by rw [htr]

end LinkPoly
