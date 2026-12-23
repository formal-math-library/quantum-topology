/-
The coloured Jones polynomials of diagrams without crossings, and the degrees of their values.
-/
import Canon.Lemmas.LinkPoly.ColoredJones
import Canon.Lemmas.StateSum.Extreme
import Canon.Lemmas.LinkPoly.ColoredJones

/-!
# The coloured Jones polynomials of diagrams without crossings

The `n`-th coloured Jones polynomial of a round circle is the sum
`A ^ (2 * (n - 1)) + A ^ (2 * (n - 1) - 4) + ⋯ + A ^ (-2 * (n - 1))` of `n` terms
(`LinkPoly.coloredJones_of_numCrossings_eq_zero`).  This file records the extreme exponents of
the sum and the highest and lowest powers of `q = A ^ (-4)` in it, which are `(n - 1) / 2` and
`-(n - 1) / 2`.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The coefficient of `A ^ e` in a power `A ^ m` of the variable. -/
theorem coeff_T_eq_ite (m e : ℤ) : (T m : ℤ[T;T⁻¹]).coeff e = if m = e then 1 else 0 := by
  rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The sum `A ^ (2 * (n - 1)) + A ^ (2 * (n - 1) - 4) + ⋯ + A ^ (-2 * (n - 1))` of `n ≥ 1` terms
has least exponent `-2 * (n - 1)` and greatest exponent `2 * (n - 1)`. -/
theorem extremes_sum_range_T (n : ℕ) (hn : 1 ≤ n) :
    StateSum.Extremes (∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ)))
      (-(2 * ((n : ℤ) - 1))) (2 * ((n : ℤ) - 1)) := by
  have hcoeff : ∀ e : ℤ, (∑ k ∈ Finset.range n, (T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ)) :
      ℤ[T;T⁻¹])).coeff e =
      ∑ k ∈ Finset.range n, if 2 * ((n : ℤ) - 1) - 4 * (k : ℤ) = e then (1 : ℤ) else 0 := by
    intro e
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    exact Finset.sum_congr rfl fun k _ => coeff_T_eq_ite _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoeff, Finset.sum_eq_single_of_mem (n - 1) (Finset.mem_range.2 (by omega))]
    · rw [if_pos]
      · exact one_ne_zero
      · have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        rw [this]
        ring
    · intro k hk hne
      rw [if_neg]
      have := Finset.mem_range.1 hk
      omega
  · rw [hcoeff, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega))]
    · rw [if_pos]
      · exact one_ne_zero
      · simp
    · intro k hk hne
      rw [if_neg]
      omega
  · refine StateSum.supportedIn_sum _ _ fun k hk e he => ?_
    rw [coeff_T_eq_ite] at he
    have hk' := Finset.mem_range.1 hk
    have he' : 2 * ((n : ℤ) - 1) - 4 * (k : ℤ) = e := by
      by_contra hne
      exact he (if_neg hne)
    constructor <;> omega

/-- Read as a rational function, the sum
`A ^ (2 * (n - 1)) + A ^ (2 * (n - 1) - 4) + ⋯ + A ^ (-2 * (n - 1))` of `n ≥ 1` terms is not zero,
its highest power of `q = A ^ (-4)` is `(n - 1) / 2` and its lowest power of `q` is
`-(n - 1) / 2`. -/
theorem qDegree_toRatFunc_sum_range_T (n : ℕ) (hn : 1 ≤ n) :
    toRatFunc (∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ))) ≠ 0 ∧
      maxQDegree (toRatFunc (∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ)))) =
        ((n : ℚ) - 1) / 2 ∧
      minQDegree (toRatFunc (∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ)))) =
        -((n : ℚ) - 1) / 2 := by
  obtain ⟨h0, h1, h2⟩ := qDegree_toRatFunc (extremes_sum_range_T n hn)
  refine ⟨h0, ?_, ?_⟩
  · rw [h1]
    push_cast
    ring
  · rw [h2]
    push_cast
    ring

/-- A nonzero Laurent polynomial is a nonzero rational function. -/
theorem toRatFunc_ne_zero {f : ℤ[T;T⁻¹]} (h0 : f ≠ 0) : toRatFunc f ≠ 0 := by
  have hs : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    apply h0
    ext k
    simp [h]
  have hext : StateSum.Extremes f (f.coeff.support.min' hs) (f.coeff.support.max' hs) := by
    refine ⟨Finsupp.mem_support_iff.1 (Finset.min'_mem _ hs),
      Finsupp.mem_support_iff.1 (Finset.max'_mem _ hs), fun k hk => ?_⟩
    exact ⟨Finset.min'_le _ _ (Finsupp.mem_support_iff.2 hk),
      Finset.le_max' _ _ (Finsupp.mem_support_iff.2 hk)⟩
  exact (qDegree_toRatFunc hext).1

end LinkPoly
