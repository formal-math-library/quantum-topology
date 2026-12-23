import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.LinkPoly.ColoredJonesIntegral

/-!
# The factor of a curl in the Kauffman bracket cabled by a Chebyshev polynomial

The Kauffman multi-bracket of a planar knot diagram with the Chebyshev polynomial `S_N` is a
Laurent polynomial times the value `Δ_N` of `S_N` at the loop value `-A ^ 2 - A ^ (-2)`
(`LinkPoly.exists_multiBracket_chebyshevS_eq_mul_eval`).  When the product of the multi-brackets
of two such diagrams is `Δ_N ^ 2`, the two quotients are inverse to each other, so they are
signed powers of `A`; if one of the diagrams is `A`-adequate, the sign and the exponent are read
off the top coefficient of its multi-bracket
(`LinkPoly.multiBracket_chebyshevS_of_isAAdequate_of_mul`).

For the two diagrams of the unknot with one crossing this gives the factors
`(-1) ^ N A ^ (N ^ 2 + 2 N)` and `(-1) ^ N A ^ (-(N ^ 2 + 2 N))` of a positive and of a negative
curl of a strand coloured by `S_N` (`LinkPoly.multiBracket_kinkCode_chebyshevS`).

## Main statements

* `LinkPoly.coeff_eval_chebyshevS_loopValue_top`: the top coefficient of `Δ_N`;
* `LinkPoly.multiBracket_chebyshevS_of_isAAdequate_of_mul`: the multi-brackets of two knot
  diagrams whose product is `Δ_N ^ 2`, one of them `A`-adequate;
* `LinkPoly.multiBracket_kinkCode_chebyshevS`: the diagrams with one crossing.
-/

namespace LinkPoly

open Diagram LaurentPolynomial Polynomial

/-- The value of the Chebyshev polynomial `S_N` at the loop value `-A ^ 2 - A ^ (-2)` is
`(-1) ^ N * (A ^ (2 N) + A ^ (2 N - 4) + ⋯ + A ^ (-2 N))`. -/
theorem eval_chebyshevS_loopValue (N : ℕ) :
    (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue =
      (-1) ^ N * ∑ j ∈ Finset.range (N + 1), T (2 * (N : ℤ) - 4 * (j : ℤ)) := by
  rw [← aeval_chebyshevS_loop, Chebyshev.aeval_S]
  rfl

/-- The coefficients of a sign times a Laurent polynomial. -/
theorem coeff_neg_one_pow_mul (N : ℕ) (f : ℤ[T;T⁻¹]) (k : ℤ) :
    ((-1) ^ N * f).coeff k = (-1) ^ N * f.coeff k := by
  have e : ((-1 : ℤ[T;T⁻¹]) ^ N) = (((-1) ^ N : ℤ) : ℤ[T;T⁻¹]) := by
    push_cast
    rfl
  rw [e, ← zsmul_eq_mul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

/-- The value of `S_N` at the loop value has no exponent above `2 N`, and its coefficient of
`A ^ (2 N)` is `(-1) ^ N`. -/
theorem coeff_eval_chebyshevS_loopValue_top (N : ℕ) :
    (∀ k : ℤ, 2 * (N : ℤ) < k →
        ((Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue).coeff k = 0) ∧
      ((Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue).coeff (2 * (N : ℤ)) =
        (-1) ^ N := by
  rw [eval_chebyshevS_loopValue]
  have hc : ∀ k : ℤ,
      (∑ j ∈ Finset.range (N + 1), (T (2 * (N : ℤ) - 4 * (j : ℤ)) : ℤ[T;T⁻¹])).coeff k =
        ∑ j ∈ Finset.range (N + 1), if 2 * (N : ℤ) - 4 * (j : ℤ) = k then 1 else 0 := by
    intro k
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun j _ => T_apply _ _
  constructor
  · intro k hk
    rw [coeff_neg_one_pow_mul, hc, Finset.sum_eq_zero, mul_zero]
    intro j _
    rw [if_neg]
    omega
  · rw [coeff_neg_one_pow_mul, hc, Finset.sum_eq_single 0, if_pos (by simp), mul_one]
    · intro j _ hj
      rw [if_neg]
      omega
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.succ_pos N)) h

/-- The coefficients of a monomial times a Laurent polynomial. -/
theorem coeff_C_mul_T_mul (a : ℤ) (n : ℤ) (f : ℤ[T;T⁻¹]) (k : ℤ) :
    (LaurentPolynomial.C a * T n * f).coeff k = a * f.coeff (k - n) := by
  have e : (LaurentPolynomial.C a : ℤ[T;T⁻¹]) = ((a : ℤ) : ℤ[T;T⁻¹]) := by simp
  rw [mul_assoc, e, ← zsmul_eq_mul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    StateSum.coeff_T_mul]

/-- **The Chebyshev multi-brackets of two knot diagrams whose product is that of two circles.**
Let `D` and `D'` be planar diagrams with one component, `D` being `A`-adequate with `c`
crossings and `v_A` circles in its all-`A` state.  If the product of the multi-brackets of `D`
and of `D'` with the Chebyshev polynomial `S_N` is the square of the value `Δ_N` of `S_N` at the
loop value `-A ^ 2 - A ^ (-2)`, then the multi-bracket of `D` is
`(-1) ^ (N (v_A + 1)) A ^ (c N ^ 2 + 2 N v_A - 2 N) Δ_N`, and that of `D'` is
`(-1) ^ (N (v_A + 1)) A ^ (-(c N ^ 2 + 2 N v_A - 2 N)) Δ_N`. -/
theorem multiBracket_chebyshevS_of_isAAdequate_of_mul {D D' : PD} (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (h1 : D.numComponentsB = 1) (h1' : D'.numComponentsB = 1)
    (hA : D.IsAAdequate) (N : ℕ)
    (h : multiBracket D (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) *
        multiBracket D' (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue ^ 2) :
    multiBracket D (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
        (-1) ^ (N * (D.numCircles (fun _ => false) + 1)) *
          T ((D.numCrossings : ℤ) * (N : ℤ) ^ 2 +
            2 * (N : ℤ) * (D.numCircles (fun _ => false) : ℤ) - 2 * (N : ℤ)) *
          (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue ∧
      multiBracket D' (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
        (-1) ^ (N * (D.numCircles (fun _ => false) + 1)) *
          T (-((D.numCrossings : ℤ) * (N : ℤ) ^ 2 +
            2 * (N : ℤ) * (D.numCircles (fun _ => false) : ℤ) - 2 * (N : ℤ))) *
          (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue := by
  obtain ⟨o⟩ := D.nonempty_orientation
  obtain ⟨o'⟩ := D'.nonempty_orientation
  obtain ⟨c, hc⟩ := exists_multiBracket_chebyshevS_eq_mul_eval hD h1 o N
  obtain ⟨c', hc'⟩ := exists_multiBracket_chebyshevS_eq_mul_eval hD' h1' o' N
  have hΔ : (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue ≠ 0 :=
    eval_chebyshevS_loop_ne_zero N
  have hcc : c * c' = 1 := by
    rw [hc, hc'] at h
    have h2 : (c * c' - 1) * (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue ^ 2 = 0 := by
      linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h3) hΔ
  obtain ⟨n, a, b, rfl, rfl, hab⟩ := exists_C_mul_T_of_mul_eq_oneB hcc
  obtain ⟨htop0, htop⟩ := coeff_eval_chebyshevS_loopValue_top N
  have hz := coeff_multiBracket_chebyshevS_eq_zero_of_top_lt D N
  have ht := coeff_multiBracket_chebyshevS_top_eq_cable D N
  rw [PD.coeff_kauffmanBracket_top _
    (D.dartCircle_cable_ne N (D.isAAdequate_iff_dartCircle_ne.mp hA)),
    D.numCircles_cable_const] at ht
  rw [hc] at hz ht
  rw [coeff_C_mul_T_mul] at ht
  have ha : a = 1 ∨ a = -1 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one b hab)
  have hb : b = a := by
    rcases ha with rfl | rfl
    · simpa using hab
    · have : -b = 1 := by simpa using hab
      omega
  have hn : n = (D.numCrossings : ℤ) * (N : ℤ) ^ 2 +
      2 * (N : ℤ) * (D.numCircles (fun _ => false) : ℤ) - 2 * (N : ℤ) := by
    refine le_antisymm ?_ ?_
    · by_contra hlt
      rw [not_le] at hlt
      have h5 := hz (n + 2 * (N : ℤ)) (by linarith)
      rw [coeff_C_mul_T_mul, add_sub_cancel_left, htop] at h5
      rcases ha with rfl | rfl <;> simp at h5
    · by_contra hlt
      rw [not_le] at hlt
      rw [htop0 _ (by linarith), mul_zero] at ht
      exact absurd ht.symm (pow_ne_zero _ (by norm_num))
  have e : (D.numCrossings : ℤ) * (N : ℤ) ^ 2 +
      2 * (N : ℤ) * (D.numCircles (fun _ => false) : ℤ) - n = 2 * (N : ℤ) := by
    rw [hn]
    ring
  rw [e, htop] at ht
  have ha' : a = (-1) ^ (N * (D.numCircles (fun _ => false) + 1)) := by
    have h6 : a * ((-1) ^ N * (-1) ^ N) =
        (-1) ^ (N * D.numCircles fun _ => false) * (-1) ^ N := by
      rw [← mul_assoc, ht]
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one, ← pow_add] at h6
    rw [h6, Nat.mul_add, mul_one]
  have hC : (LaurentPolynomial.C a : ℤ[T;T⁻¹]) =
      (-1) ^ (N * (D.numCircles (fun _ => false) + 1)) := by
    rw [ha', map_pow, map_neg, map_one]
  rw [hc, hc', hb, ← hn, hC]
  exact ⟨rfl, rfl⟩

/-- **The Chebyshev multi-brackets of the two diagrams of the unknot with one crossing.**  If the
product of the multi-brackets of the diagram with one positive crossing and of the diagram with
one negative crossing, with the Chebyshev polynomial `S_N`, is the square of the value `Δ_N` of
`S_N` at the loop value, then the two multi-brackets are `(-1) ^ N A ^ (N ^ 2 + 2 N) Δ_N` and
`(-1) ^ N A ^ (-(N ^ 2 + 2 N)) Δ_N`: the factors of a positive and of a negative curl of a
strand coloured by `S_N`, times `Δ_N`. -/
theorem multiBracket_kinkCode_chebyshevS (N : ℕ)
    (h : multiBracket (Example.kinkCode true) (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) *
        multiBracket (Example.kinkCode false) (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue ^ 2) :
    multiBracket (Example.kinkCode true) (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
        (-1) ^ N * T ((N : ℤ) ^ 2 + 2 * (N : ℤ)) *
          (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue ∧
      multiBracket (Example.kinkCode false) (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
        (-1) ^ N * T (-((N : ℤ) ^ 2 + 2 * (N : ℤ))) *
          (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue := by
  have h2 := multiBracket_chebyshevS_of_isAAdequate_of_mul
    (by decide : (Example.kinkCode true).IsPlanar) (by decide : (Example.kinkCode false).IsPlanar)
    (by decide) (by decide) (by decide) N h
  have e1 : (Example.kinkCode true).numCircles (fun _ => false) = 2 := by decide
  have e2 : (Example.kinkCode true).numCrossings = 1 := rfl
  have e3 : ((-1 : ℤ[T;T⁻¹]) ^ (N * (2 + 1))) = (-1) ^ N := by
    rw [mul_comm, pow_mul]
    norm_num
  have e4 : ((1 : ℕ) : ℤ) * (N : ℤ) ^ 2 + 2 * (N : ℤ) * ((2 : ℕ) : ℤ) - 2 * (N : ℤ) =
      (N : ℤ) ^ 2 + 2 * (N : ℤ) := by
    push_cast
    ring
  rw [e1, e2, e3, e4] at h2
  exact h2

end LinkPoly
