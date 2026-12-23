/-
The bracket of the Chebyshev combination of the cables of a diagram with one component.
-/
import Canon.LinkPoly.ColoredJonesRatio
import Canon.LinkPoly.MultiBracket
import Canon.Lemmas.LinkPoly.ChebyshevCoeff
import Canon.Lemmas.LinkPoly.ChebyshevLoop
import Canon.Lemmas.LinkPoly.CableBracket
import Canon.Lemmas.LinkPoly.CableKnot
import Canon.Lemmas.LinkPoly.ColoredJonesInvariance
import Canon.Lemmas.LinkPoly.ColoredJonesLoop
import Canon.Lemmas.LinkPoly.CurlFactor
import Canon.Lemmas.LinkPoly.MultiBracket
import Canon.Lemmas.LinkPoly.QDegree

/-!
# The Chebyshev combination of the cables of a diagram of a knot

For a diagram `D` with one component, the sum over `m ≤ n` of the coefficient of `x ^ m` in the
Chebyshev polynomial `S_n` times the Kauffman bracket of the `m`-cable of `D` is the Kauffman
multi-bracket of `D` with the colour `S_n`.  With the factor
`(-1) ^ (n - 1) * (A ^ 4 - A ^ (-4)) / (A ^ (2 * n + 2) - A ^ (-2 * n - 2))` and the bracket that
is `1` on the round circle, this sum is `1` on the round circle and
`(-1) ^ n * A ^ (±(n ^ 2 + 2 * n))` on the two diagrams of the unknot with one crossing.

## Main statements

* `LinkPoly.sum_range_coeff_chebyshevS_mul_kauffmanBracket_cable`: the sum over the cables is the
  multi-bracket.
* `LinkPoly.quantumFactor_mul_toRatFunc_eval_chebyshevS`: the factor times the value of the round
  circle is `1`.
* `LinkPoly.quantumFactor_mul_sum_of_numCrossings_eq_zero`,
  `LinkPoly.quantumFactor_mul_sum_kinkCode`: the
  round circle and the diagrams with one crossing.
-/

namespace LinkPoly

open Diagram LaurentPolynomial Polynomial

/-- Reading Laurent polynomials as rational functions is injective. -/
theorem toRatFunc_inj {f g : ℤ[T;T⁻¹]} : toRatFunc f = toRatFunc g ↔ f = g := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  by_contra hne
  exact toRatFunc_ne_zero (sub_ne_zero.2 hne) (by rw [map_sub, h, sub_self])

/-- Two Laurent polynomials with the same image among the rational functions have the same
coefficients. -/
theorem coeff_eq_of_toRatFunc_eq {f g : ℤ[T;T⁻¹]} (h : toRatFunc f = toRatFunc g) (k : ℤ) :
    f.coeff k = g.coeff k := by
  rw [toRatFunc_inj.1 h]

/-- **The sum over the cables of a diagram with one component.**  The sum over `m ≤ n` of the
coefficient of `x ^ m` in the Chebyshev polynomial `S_n` times the Kauffman bracket of the cable
in which the component is drawn `m` times is the multi-bracket with the colour `S_n`. -/
theorem sum_range_coeff_chebyshevS_mul_kauffmanBracket_cable (D : PD)
    (hD : Fintype.card D.Component = 1) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), ((Chebyshev.S ℤ (n : ℤ)).coeff m : ℤ[T;T⁻¹]) *
        kauffmanBracket (D.cable fun _ => m) =
      multiBracket D fun _ => Chebyshev.S ℤ[T;T⁻¹] (n : ℤ) := by
  obtain ⟨hu⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hD
  unfold multiBracket
  rw [multiBracketAt_of_unique]
  symm
  refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_) |>.trans
    (Finset.sum_congr rfl fun k _ => ?_)
  · rw [Finset.mem_range]
    by_contra hlt
    rw [mem_support_iff, coeff_chebyshevS_laurent,
      coeff_chebyshevS_eq_zero_of_lt n k (by omega)] at hk
    exact hk Int.cast_zero
  · rw [notMem_support_iff.1 hk, zero_mul]
  · rw [coeff_chebyshevS_laurent]
    rfl

/-- The sum over the cables of a diagram with one component, among the rational functions and
with each bracket divided by a fixed function `d`. -/
theorem sum_range_coeff_chebyshevS_mul_toRatFunc_div (D : PD)
    (hD : Fintype.card D.Component = 1) (n : ℕ) (d : RatFunc ℚ) :
    ∑ m ∈ Finset.range (n + 1), ((Chebyshev.S ℤ (n : ℤ)).coeff m : RatFunc ℚ) *
        (toRatFunc (kauffmanBracket (D.cable fun _ => m)) / d) =
      toRatFunc (multiBracket D fun _ => Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)) / d := by
  rw [← sum_range_coeff_chebyshevS_mul_kauffmanBracket_cable D hD n, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_intCast, mul_div_assoc]

/-- `A ^ 2 - A ^ (-2)` is not zero among the rational functions. -/
theorem X_sq_sub_X_zpow_ne_zero :
    (RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X ^ (-2 : ℤ) ≠ 0 := by
  have h := toRatFunc_ne_zero T_two_sub_T_neg_two_ne_zero
  rwa [map_sub, toRatFunc_T, toRatFunc_T, zpow_ofNat] at h

/-- `A ^ 2 + A ^ (-2)` is not zero among the rational functions. -/
theorem neg_X_sq_sub_X_zpow_ne_zero :
    -(RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X ^ (-2 : ℤ) ≠ 0 := by
  have h0 : (-T 2 - T (-2) : ℤ[T;T⁻¹]) ≠ 0 := by
    intro h
    have h3 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 2) h
    simp at h3
  have h := toRatFunc_ne_zero h0
  rwa [map_sub, map_neg, toRatFunc_T, toRatFunc_T, zpow_ofNat] at h

/-- `A ^ (2 * n + 2) - A ^ (-(2 * n + 2))` is not zero among the rational functions. -/
theorem X_pow_sub_X_zpow_ne_zero (n : ℕ) :
    (RatFunc.X : RatFunc ℚ) ^ (2 * n + 2) - RatFunc.X ^ (-(2 * (n : ℤ) + 2)) ≠ 0 := by
  have h0 : (T (2 * (n : ℤ) + 2) - T (-(2 * (n : ℤ) + 2)) : ℤ[T;T⁻¹]) ≠ 0 := by
    intro h
    have h3 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff (2 * (n : ℤ) + 2)) h
    have e : ¬ (-(2 * (n : ℤ) + 2) = 2 * (n : ℤ) + 2) := by omega
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_T_eq_ite, e,
      if_false, if_true, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h3
    norm_num at h3
  have h := toRatFunc_ne_zero h0
  rw [map_sub, toRatFunc_T, toRatFunc_T] at h
  have e : (RatFunc.X : RatFunc ℚ) ^ (2 * (n : ℤ) + 2) = RatFunc.X ^ (2 * n + 2) := by
    rw [← zpow_natCast]
    congr 1
  rwa [e] at h

/-- **The factor of the round circle.**  The value `S_n(-A ^ 2 - A ^ (-2))` of the round circle
coloured by `S_n`, divided by `-A ^ 2 - A ^ (-2)` and multiplied by
`(-1) ^ (n - 1) * (A ^ 4 - A ^ (-4)) / (A ^ (2 * n + 2) - A ^ (-(2 * n + 2)))`, is `1`. -/
theorem quantumFactor_mul_toRatFunc_eval_chebyshevS (n : ℕ) :
    (-1 : RatFunc ℚ) ^ ((n : ℤ) - 1) *
        ((RatFunc.X ^ 4 - RatFunc.X ^ (-4 : ℤ)) /
          (RatFunc.X ^ (2 * n + 2) - RatFunc.X ^ (-(2 * (n : ℤ) + 2)))) *
        (toRatFunc ((Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)).eval StateSum.loopValue) /
          (-RatFunc.X ^ 2 - RatFunc.X ^ (-2 : ℤ))) = 1 := by
  have h1 := X_sq_sub_X_zpow_ne_zero
  have h2 := neg_X_sq_sub_X_zpow_ne_zero
  have h3 := X_pow_sub_X_zpow_ne_zero n
  have hs : toRatFunc (∑ j ∈ Finset.range (n + 1), T (2 * (n : ℤ) - 4 * (j : ℤ))) =
      (RatFunc.X ^ (2 * n + 2) - RatFunc.X ^ (-(2 * (n : ℤ) + 2))) /
        ((RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X ^ (-2 : ℤ)) := by
    rw [eq_div_iff h1, mul_comm]
    have h := congrArg toRatFunc (T_sub_mul_sum_T n)
    rw [map_mul, map_sub, map_sub, toRatFunc_T, toRatFunc_T, toRatFunc_T, toRatFunc_T,
      zpow_ofNat] at h
    rw [h]
    have e : (RatFunc.X : RatFunc ℚ) ^ (2 * (n : ℤ) + 2) = RatFunc.X ^ (2 * n + 2) := by
      rw [← zpow_natCast]
      congr 1
    rw [e]
  have h4 : (RatFunc.X : RatFunc ℚ) ^ 4 - RatFunc.X ^ (-4 : ℤ) =
      -((RatFunc.X ^ 2 - RatFunc.X ^ (-2 : ℤ)) * (-RatFunc.X ^ 2 - RatFunc.X ^ (-2 : ℤ))) := by
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have e2 : (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ) = (RatFunc.X ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_ofNat]
    have e4 : (RatFunc.X : RatFunc ℚ) ^ (-4 : ℤ) = (RatFunc.X ^ 4)⁻¹ := by
      rw [zpow_neg, zpow_ofNat]
    rw [e2, e4]
    field_simp
    ring
  have hsign : (-1 : RatFunc ℚ) ^ ((n : ℤ) - 1) * (-1) ^ n = -1 := by
    rw [← zpow_natCast (-1 : RatFunc ℚ) n, ← zpow_add₀ (by norm_num : (-1 : RatFunc ℚ) ≠ 0)]
    have e : (n : ℤ) - 1 + (n : ℤ) = 2 * (n : ℤ) + -1 := by ring
    rw [e, zpow_add₀ (by norm_num : (-1 : RatFunc ℚ) ≠ 0), zpow_mul]
    norm_num
  rw [eval_chebyshevS_loopValue, map_mul, map_pow, map_neg, map_one, hs, h4]
  generalize (RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X ^ (-2 : ℤ) = a at h1 ⊢
  generalize -(RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X ^ (-2 : ℤ) = b at h2 ⊢
  generalize (RatFunc.X : RatFunc ℚ) ^ (2 * n + 2) - RatFunc.X ^ (-(2 * (n : ℤ) + 2)) = c at h3 ⊢
  generalize (-1 : RatFunc ℚ) ^ ((n : ℤ) - 1) = s at hsign ⊢
  generalize (-1 : RatFunc ℚ) ^ n = t at hsign ⊢
  field_simp
  linear_combination (-1 : RatFunc ℚ) * hsign

/-- **The round circle.**  On a diagram without crossings that has one component, the sum over
the cables with the coefficients of `S_n`, each bracket divided by `-A ^ 2 - A ^ (-2)`, times
`(-1) ^ (n - 1) * (A ^ 4 - A ^ (-4)) / (A ^ (2 * n + 2) - A ^ (-(2 * n + 2)))`, is `1`. -/
theorem quantumFactor_mul_sum_of_numCrossings_eq_zero (D : PD) (h0 : D.numCrossings = 0)
    (h1 : D.numComponentsB = 1) (n : ℕ) :
    (-1 : RatFunc ℚ) ^ ((n : ℤ) - 1) *
        ((RatFunc.X ^ 4 - RatFunc.X ^ (-4 : ℤ)) /
          (RatFunc.X ^ (2 * n + 2) - RatFunc.X ^ (-(2 * (n : ℤ) + 2)))) *
        ∑ m ∈ Finset.range (n + 1), ((Chebyshev.S ℤ (n : ℤ)).coeff m : RatFunc ℚ) *
          (toRatFunc (kauffmanBracket (D.cable fun _ => m)) /
            (-RatFunc.X ^ 2 - RatFunc.X ^ (-2 : ℤ))) = 1 := by
  have hc : Fintype.card D.Component = 1 := by rw [D.card_component, h1]
  rw [sum_range_coeff_chebyshevS_mul_toRatFunc_div D hc n,
    multiBracket_eq_eval_of_numCrossings_eq_zero D h0 h1]
  exact quantumFactor_mul_toRatFunc_eval_chebyshevS n

/-- **The diagrams of the unknot with one crossing.**  On the diagram with one positive crossing
the sum over the cables with the coefficients of `S_n`, each bracket divided by
`-A ^ 2 - A ^ (-2)`, times
`(-1) ^ (n - 1) * (A ^ 4 - A ^ (-4)) / (A ^ (2 * n + 2) - A ^ (-(2 * n + 2)))`, is
`(-1) ^ n * A ^ (n ^ 2 + 2 * n)`; on the diagram with one negative crossing it is
`(-1) ^ n * A ^ (-(n ^ 2 + 2 * n))`. -/
theorem quantumFactor_mul_sum_kinkCode (n : ℕ) :
    (-1 : RatFunc ℚ) ^ ((n : ℤ) - 1) *
          ((RatFunc.X ^ 4 - RatFunc.X ^ (-4 : ℤ)) /
            (RatFunc.X ^ (2 * n + 2) - RatFunc.X ^ (-(2 * (n : ℤ) + 2)))) *
          ∑ m ∈ Finset.range (n + 1), ((Chebyshev.S ℤ (n : ℤ)).coeff m : RatFunc ℚ) *
            (toRatFunc (kauffmanBracket ((Example.kinkCode true).cable fun _ => m)) /
              (-RatFunc.X ^ 2 - RatFunc.X ^ (-2 : ℤ))) =
        (-1) ^ n * RatFunc.X ^ (n ^ 2 + 2 * n) ∧
      (-1 : RatFunc ℚ) ^ ((n : ℤ) - 1) *
          ((RatFunc.X ^ 4 - RatFunc.X ^ (-4 : ℤ)) /
            (RatFunc.X ^ (2 * n + 2) - RatFunc.X ^ (-(2 * (n : ℤ) + 2)))) *
          ∑ m ∈ Finset.range (n + 1), ((Chebyshev.S ℤ (n : ℤ)).coeff m : RatFunc ℚ) *
            (toRatFunc (kauffmanBracket ((Example.kinkCode false).cable fun _ => m)) /
              (-RatFunc.X ^ 2 - RatFunc.X ^ (-2 : ℤ))) =
        (-1) ^ n * RatFunc.X ^ (-((n ^ 2 + 2 * n : ℕ) : ℤ)) := by
  have hc : ∀ b, Fintype.card (Example.kinkCode b).Component = 1 := fun b => by
    rw [PD.card_component, numComponents_kinkCode]
  obtain ⟨ht, hf⟩ := multiBracket_kinkCode_chebyshevS n (multiBracket_kinkCode_mul_kinkCode n)
  have key := quantumFactor_mul_toRatFunc_eval_chebyshevS n
  have e1 : ((n : ℤ) ^ 2 + 2 * (n : ℤ)) = ((n ^ 2 + 2 * n : ℕ) : ℤ) := by push_cast; ring
  constructor
  · rw [sum_range_coeff_chebyshevS_mul_toRatFunc_div _ (hc true) n, ht, map_mul, map_mul, map_pow,
      map_neg, map_one, toRatFunc_T, e1, zpow_natCast, mul_div_assoc, ← mul_assoc,
      mul_comm _ ((-1 : RatFunc ℚ) ^ n * RatFunc.X ^ (n ^ 2 + 2 * n)), mul_assoc, mul_assoc,
      key, mul_one]
  · rw [sum_range_coeff_chebyshevS_mul_toRatFunc_div _ (hc false) n, hf, map_mul, map_mul, map_pow,
      map_neg, map_one, toRatFunc_T, e1, mul_div_assoc, ← mul_assoc,
      mul_comm _ ((-1 : RatFunc ℚ) ^ n * RatFunc.X ^ (-((n ^ 2 + 2 * n : ℕ) : ℤ))), mul_assoc,
      mul_assoc, key, mul_one]

/-- A power of `A` with a nonzero exponent is not `1`. -/
theorem X_zpow_ne_one {k : ℤ} (hk : k ≠ 0) : (RatFunc.X : RatFunc ℚ) ^ k ≠ 1 := by
  intro h
  rw [← toRatFunc_T, ← map_one toRatFunc, toRatFunc_inj, ← T_zero] at h
  have h3 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff k) h
  simp only [coeff_T_eq_ite, if_true, if_neg (Ne.symm hk)] at h3
  exact one_ne_zero h3

/-- The value `-A ^ 2 - A ^ (-2)` of a circle is not `1`. -/
theorem neg_X_sq_sub_X_zpow_ne_one :
    -(RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X ^ (-2 : ℤ) ≠ 1 := by
  intro h
  have e : -(RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X ^ (-2 : ℤ) = toRatFunc (-T 2 - T (-2)) := by
    rw [map_sub, map_neg, toRatFunc_T, toRatFunc_T, zpow_ofNat]
  rw [e, ← map_one toRatFunc, toRatFunc_inj, ← T_zero] at h
  have h' : (T 2 + T (-2) + T 0 : ℤ[T;T⁻¹]) = 0 := by linear_combination -h
  have h3 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 2) h'
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_T_eq_ite,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h3
  norm_num at h3

/-- The cable of the round circle with `m` copies, which is `m` disjoint circles, has the Kauffman
bracket `(-A ^ 2 - A ^ (-2)) ^ m`. -/
theorem kauffmanBracket_cable_roundCircle (m : ℕ) :
    kauffmanBracket (roundCircle.cable fun _ => m) = (-T 2 - T (-2)) ^ m := by
  have hcard : Fintype.card roundCircle.Component = 1 :=
    roundCircle.card_component_of_numCrossings_eq_zero rfl
  have e : ((2 : ℕ) : ℤ) * 1 = 2 := by norm_num
  have e' : ((2 : ℕ) : ℤ) * -1 = -2 := by norm_num
  unfold kauffmanBracket
  rw [bracketAt_cable_of_numCrossings_eq_zero _ _ rfl, Finset.sum_const, Finset.card_univ,
    hcard, one_smul, unit_T_inv, IsUnit.unit_spec, IsUnit.unit_spec, T_pow, T_pow, e, e']

/-- The cable of the round circle with `m` copies has the Kauffman bracket
`(-A ^ 2 - A ^ (-2)) ^ m`, read as a rational function. -/
theorem toRatFunc_kauffmanBracket_cable_roundCircle (m : ℕ) :
    toRatFunc (kauffmanBracket (roundCircle.cable fun _ => m)) =
      (-(RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X ^ (-2 : ℤ)) ^ m := by
  rw [kauffmanBracket_cable_roundCircle, map_pow, map_sub, map_neg, toRatFunc_T, toRatFunc_T,
    zpow_ofNat]

/-- **The two parallel copies of a curl are linked.**  The cable with two copies of the diagram of
the unknot with one positive crossing has the Kauffman bracket `A ^ 12 + A ^ 8 + A ^ 4 + 1`. -/
theorem kauffmanBracket_cable_kinkCode_two :
    kauffmanBracket ((Example.kinkCode true).cable fun _ => 2) = T 12 + T 8 + T 4 + 1 := by
  have hc : Fintype.card (Example.kinkCode true).Component = 1 := by
    rw [PD.card_component, numComponents_kinkCode]
  have h := sum_range_coeff_chebyshevS_mul_kauffmanBracket_cable (Example.kinkCode true) hc 2
  have h0 : kauffmanBracket ((Example.kinkCode true).cable fun _ => 0) = 1 :=
    bracketAt_cable_zero _ _
  rw [(multiBracket_kinkCode_chebyshevS 2 (multiBracket_kinkCode_mul_kinkCode 2)).1,
    eval_chebyshevS_loopValue, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    h0] at h
  have e0 : (Chebyshev.S ℤ ((2 : ℕ) : ℤ)).coeff 0 = -1 := by
    simp [Chebyshev.S_two, coeff_one]
  have e1 : (Chebyshev.S ℤ ((2 : ℕ) : ℤ)).coeff 1 = 0 := by
    simp [Chebyshev.S_two, coeff_one, coeff_X_pow]
  have e2 : (Chebyshev.S ℤ ((2 : ℕ) : ℤ)).coeff 2 = 1 := by
    simp [Chebyshev.S_two, coeff_one]
  rw [e0, e1, e2] at h
  have t1 : (T 8 : ℤ[T;T⁻¹]) * T 4 = T 12 := T_mul_T_of_eq (by norm_num)
  have t3 : (T 8 : ℤ[T;T⁻¹]) * T (-4) = T 4 := T_mul_T_of_eq (by norm_num)
  norm_num at h
  linear_combination h + t1 + t3

/-- The round circle has the Kauffman bracket `-A ^ 2 - A ^ (-2)`. -/
theorem toRatFunc_kauffmanBracket_roundCircle :
    toRatFunc (kauffmanBracket roundCircle) =
      -(RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X ^ (-2 : ℤ) := by
  have e : ((2 : ℕ) : ℤ) * 1 = 2 := by norm_num
  have e' : ((2 : ℕ) : ℤ) * -1 = -2 := by norm_num
  have hl : roundCircle.loops = 1 := rfl
  unfold kauffmanBracket
  rw [bracketAt_of_numCrossings_eq_zero _ _ rfl, hl, pow_one, unit_T_inv, IsUnit.unit_spec,
    IsUnit.unit_spec, T_pow, T_pow, map_sub, map_neg, toRatFunc_T, toRatFunc_T, e, e',
    zpow_ofNat]

/-- The cable with no copies of a diagram has the Kauffman bracket `1`. -/
theorem toRatFunc_kauffmanBracket_cable_zero (D : PD) :
    toRatFunc (kauffmanBracket (D.cable fun _ => 0)) = 1 := by
  unfold kauffmanBracket
  rw [bracketAt_cable_zero, map_one]

/-- The factor for `n = 0`:
`(A ^ 4 - A ^ (-4)) / (A ^ 2 - A ^ (-2)) * (1 / (-A ^ 2 - A ^ (-2))) = -1`. -/
theorem quantumFactor_zero :
    (((RatFunc.X : RatFunc ℚ) ^ 4 - RatFunc.X ^ (-4 : ℤ)) /
        (RatFunc.X ^ (2 * 0 + 2) - RatFunc.X ^ (-(2 * ((0 : ℕ) : ℤ) + 2)))) *
      (1 / (-RatFunc.X ^ 2 - RatFunc.X ^ (-2 : ℤ))) = -1 := by
  have key := quantumFactor_mul_toRatFunc_eval_chebyshevS 0
  simp only [Nat.cast_zero, Chebyshev.S_zero, eval_one, map_one] at key
  have e : (-1 : RatFunc ℚ) ^ ((0 : ℤ) - 1) = -1 := by norm_num
  rw [e, mul_assoc] at key
  simp only [Nat.cast_zero]
  linear_combination -key

end LinkPoly
