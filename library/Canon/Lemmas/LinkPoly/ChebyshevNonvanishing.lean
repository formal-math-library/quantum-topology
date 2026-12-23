/-
The multi-bracket with Chebyshev polynomials of a diagram with any number of components.
-/
import Canon.Lemmas.Diagram.CableComponents
import Canon.Lemmas.LinkPoly.ColoredJonesDegree

/-!
# The Chebyshev multi-bracket does not vanish

At `A = -1` the Kauffman bracket of a diagram with `c` components is `(-2) ^ c`, and the cable
with `m i` copies of the component `i` has `∑ i, m i` components, so the multi-bracket with `S_N`
on every component becomes the product over the components of `S_N(-2) = (-1) ^ N * (N + 1)`.

## Main results

* `LinkPoly.multiBracketAt_neg_one`: the value of a multi-bracket at `A = -1`.
* `LinkPoly.multiBracket_chebyshevS_ne_zero_of_any`: the multi-bracket with `S_N` on every
  component of any diagram is not zero.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- At `A = -1` the multi-bracket is the product of the values of the polynomials at `-2`. -/
theorem multiBracketAt_neg_one (D : PD) (p : D.Component → Polynomial ℤ) :
    multiBracketAt (-1 : ℤˣ) D p = ∏ i, (p i).eval (-2) := by
  simp only [multiBracketAt, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [bracketAt_neg_one, D.numComponents_cable m, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]

/-- **The multi-bracket with `S_N` on every component does not vanish**, for every diagram. -/
theorem multiBracket_chebyshevS_ne_zero_of_any (D : PD) (N : ℕ) :
    (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) ≠ 0 := by
  intro h0
  have h1 := eval₂_multiBracket (-1 : ℤˣ) D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)
  rw [h0, map_zero] at h1
  simp only [Polynomial.Chebyshev.map_S] at h1
  rw [multiBracketAt_neg_one, eq_comm, Finset.prod_eq_zero_iff] at h1
  obtain ⟨i, -, hi⟩ := h1
  rw [Polynomial.Chebyshev.S_eval_neg_two] at hi
  rcases mul_eq_zero.1 hi with h | h
  · rcases Int.isUnit_iff.1 (Int.negOnePow N).isUnit with hu | hu <;> rw [hu] at h <;>
      norm_num at h
  · have : (0 : ℤ) ≤ N := Int.natCast_nonneg N
    push_cast at h
    omega

end LinkPoly
