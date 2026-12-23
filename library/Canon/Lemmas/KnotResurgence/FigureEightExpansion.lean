/-
The expansion at `q = e^h` of the coloured Jones polynomials of the figure-eight knot.
-/
import Canon.ColoredJones.OfLink
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.ColoredJones.FigureEightSum
import Canon.Lemmas.ColoredJones.OfLink
import Canon.Lemmas.LinkPoly.KauffmanTrefoil

/-!
# The moments of the coloured Jones polynomials of the figure-eight knot

The moment `∑ cᵢ iᵏ` of a Laurent polynomial `∑ cᵢ Tⁱ` is `k!` times the coefficient of `hᵏ` in
its value at `T = e^h`.  For the figure-eight knot it is a polynomial in the colour for each `k`,
and `32 (N² - 1)` for `k = 2`.

## Main results

* `ColoredJones.coeff_eval₂_exp`: the coefficients at `T = e^h` as moments.
* `ColoredJones.exists_polynomial_moment_figureEight`: the moments are polynomials in `N`.
* `ColoredJones.moment_two_figureEight`: the second moment.
-/

noncomputable section

open LaurentPolynomial

open scoped Manifold Nat

namespace ColoredJones

/-- The coefficient of `hᵏ` at `T = e^h` is the moment of order `k` over `k!`. -/
theorem coeff_eval₂_exp (P : ℤ[T;T⁻¹]) (k : ℕ) :
    PowerSeries.coeff k
        (eval₂ (Int.castRingHom (PowerSeries ℂ)) (PowerSeries.isUnit_exp ℂ).unit P) =
      (P.coeff.sum fun i c => (c : ℂ) * (i : ℂ) ^ k) / (k ! : ℂ) := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun i => by simp) (fun i a b => by push_cast; ring), add_div]
  | C_mul_T n a =>
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
      single_eq_C_mul_T, eval₂_C_mul_T, eq_intCast, ← zsmul_eq_mul, map_zsmul,
      LinkPoly.coe_exp_zpow, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp [div_eq_mul_inv, mul_assoc]

/-- Moments are additive. -/
theorem moment_add (p q : ℤ[T;T⁻¹]) (k : ℕ) :
    ((p + q).coeff.sum fun i c => (c : ℂ) * (i : ℂ) ^ k) =
      (p.coeff.sum fun i c => (c : ℂ) * (i : ℂ) ^ k) +
        q.coeff.sum fun i c => (c : ℂ) * (i : ℂ) ^ k := by
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun i => by simp) fun i a b => by push_cast; ring

/-- The moments of a sum. -/
theorem moment_sum {ι : Type*} (s : Finset ι) (F : ι → ℤ[T;T⁻¹]) (k : ℕ) :
    ((∑ x ∈ s, F x).coeff.sum fun i c => (c : ℂ) * (i : ℂ) ^ k) =
      ∑ x ∈ s, (F x).coeff.sum fun i c => (c : ℂ) * (i : ℂ) ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, moment_add, ih]

/-- The powers of the unit `T^d`. -/
theorem coe_unit_T_zpow (d n : ℤ) :
    (((isUnit_T (R := ℤ) d).unit ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (d * n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]; ring_nf
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih,
      show (((isUnit_T (R := ℤ) d).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-d) from
        Units.inv_eq_of_mul_eq_one_right
          (by rw [IsUnit.unit_spec, ← T_add, add_neg_cancel, T_zero]), ← T_add]
    ring_nf

/-- The moments of the values at `q = T⁴`, `x = q^N` of a polynomial in `q` and `x` are polynomials
in `N`. -/
theorem exists_polynomial_moment_eval₂ (G : ℤ[T;T⁻¹][T;T⁻¹]) (k : ℕ) :
    ∃ P : Polynomial ℂ, ∀ N : ℕ,
      P.eval (N : ℂ) = (eval₂ (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T 4).unit)
        (isUnit_T (4 * (N : ℤ))).unit G).coeff.sum fun i c => (c : ℂ) * (i : ℂ) ^ k := by
  induction G using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, fun N => by rw [Polynomial.eval_add, hP, hQ, map_add, moment_add]⟩
  | C_mul_T b c =>
    induction c using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨P, hP⟩ := hp
      obtain ⟨Q, hQ⟩ := hq
      exact ⟨P + Q, fun N => by
        rw [Polynomial.eval_add, hP, hQ, map_add, add_mul, map_add, moment_add]⟩
    | C_mul_T a r =>
      refine ⟨Polynomial.C (r : ℂ) *
        (Polynomial.C (4 * a : ℂ) + Polynomial.C (4 * b : ℂ) * Polynomial.X) ^ k, fun N => ?_⟩
      rw [eval₂_C_mul_T, eval₂_C_mul_T, coe_unit_T_zpow, coe_unit_T_zpow, eq_intCast, mul_assoc, ← T_add,
        ← map_intCast (C : ℤ →+* ℤ[T;T⁻¹]), Int.cast_id, ← single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
      push_cast
      simp
      exact Or.inl (by ring)

/-- The polynomials of the figure-eight knot by Habiro's formula. -/
theorem ofLink_figureEight_eq (N : ℕ) :
    ofLink Knot.figureEight.toSphere N =
      ∑ j ∈ Finset.range N, ∏ i ∈ Finset.range j,
        (T (4 * (N : ℤ)) + T (-(4 * (N : ℤ))) - T (4 * ((i : ℤ) + 1)) -
          T (-(4 * ((i : ℤ) + 1))) : ℤ[T;T⁻¹]) := by
  have hcl : Braid.IsClosure (Braid.BraidGroup.mk 3
      (FreeGroup.mk [(0, true), (1, false), (0, true), (1, false)])) Knot.figureEight := by
    rw [Braid.ClosedBraid.mk_figureEightWord]
    exact Braid.ClosedBraid.isClosure_figureEight
  rw [ofLink_eq_invert_normalized hcl (Knot.Link.IsotopicB.refl _),
    normalized_figureEight_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [map_add, map_sub, invert_T, neg_neg]
  ring

/-- The product of `j` brackets has no moments below `2 j`. -/
theorem moment_prod_bracket_eq_zero (N : ℕ) {j k : ℕ} (h : k < 2 * j) :
    ((∏ i ∈ Finset.range j,
      (T (4 * (N : ℤ)) + T (-(4 * (N : ℤ))) - T (4 * ((i : ℤ) + 1)) -
        T (-(4 * ((i : ℤ) + 1))) : ℤ[T;T⁻¹])).coeff.sum fun i c => (c : ℂ) * (i : ℂ) ^ k) = 0 := by
  have hd : ∀ i ∈ Finset.range j, (PowerSeries.X : PowerSeries ℂ) ^ 2 ∣
      eval₂ (Int.castRingHom (PowerSeries ℂ)) (PowerSeries.isUnit_exp ℂ).unit
        (T (4 * (N : ℤ)) + T (-(4 * (N : ℤ))) - T (4 * ((i : ℤ) + 1)) -
          T (-(4 * ((i : ℤ) + 1))) : ℤ[T;T⁻¹]) := fun i _ => by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    simp only [map_add, map_sub, eval₂_T, LinkPoly.coe_exp_zpow, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp]
    interval_cases m <;> simp
  have h2 := Finset.prod_dvd_prod_of_dvd _ _ hd
  rw [Finset.prod_const, Finset.card_range, ← map_prod, ← pow_mul] at h2
  have h3 := PowerSeries.X_pow_dvd_iff.mp h2 k h
  rw [coeff_eval₂_exp, div_eq_zero_iff] at h3
  exact h3.resolve_right (Nat.cast_ne_zero.mpr k.factorial_ne_zero)

/-- Only the products of at most `k` brackets count in the moment of order `k`. -/
theorem moment_figureEight_eq (N k : ℕ) :
    ((ofLink Knot.figureEight.toSphere N).coeff.sum fun i c => (c : ℂ) * (i : ℂ) ^ k) =
      ∑ j ∈ Finset.range (k / 2 + 1), if j < N then
        ((∏ i ∈ Finset.range j,
          (T (4 * (N : ℤ)) + T (-(4 * (N : ℤ))) - T (4 * ((i : ℤ) + 1)) -
            T (-(4 * ((i : ℤ) + 1))) : ℤ[T;T⁻¹])).coeff.sum fun i c => (c : ℂ) * (i : ℂ) ^ k)
        else 0 := by
  rw [ofLink_figureEight_eq, moment_sum, ← Finset.sum_filter]
  refine (Finset.sum_subset (fun j hj => ?_) fun j hj hnot => ?_).symm
  · exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  · refine moment_prod_bracket_eq_zero N ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hj hnot
    omega

/-- The moments of the polynomials of the figure-eight knot are polynomials in the colour. -/
theorem exists_polynomial_moment_figureEight (k : ℕ) :
    ∃ P : Polynomial ℂ, ∀ N : ℕ, 1 ≤ N → P.eval (N : ℂ) =
      (ofLink Knot.figureEight.toSphere N).coeff.sum fun i c => (c : ℂ) * (i : ℂ) ^ k := by
  obtain ⟨P, hP⟩ := exists_polynomial_moment_eval₂
    (∑ j ∈ Finset.range (k / 2 + 1), ∏ i ∈ Finset.range j,
      (T 1 + T (-1) - C (T ((i : ℤ) + 1)) - C (T (-((i : ℤ) + 1))))) k
  refine ⟨P, fun N hN => ?_⟩
  rw [hP, moment_figureEight_eq, map_sum, moment_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : eval₂ (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T 4).unit)
      (isUnit_T (4 * (N : ℤ))).unit (∏ i ∈ Finset.range j,
        (T 1 + T (-1) - C (T ((i : ℤ) + 1)) - C (T (-((i : ℤ) + 1))))) =
      ∏ i ∈ Finset.range j, (T (4 * (N : ℤ)) + T (-(4 * (N : ℤ))) - T (4 * ((i : ℤ) + 1)) -
        T (-(4 * ((i : ℤ) + 1))) : ℤ[T;T⁻¹]) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [map_add, map_sub, eval₂_C, eval₂_T, coe_unit_T_zpow]
    ring_nf
  rw [he]
  split_ifs with hjN
  · rfl
  · rw [Finset.prod_eq_zero (Finset.mem_range.mpr (show N - 1 < j by omega))
      (by rw [Nat.cast_sub hN]; push_cast; ring_nf)]
    simp

/-- The second moment is `32 (N² - 1)`. -/
theorem moment_two_figureEight (N : ℕ) (hN : 1 ≤ N) :
    ((ofLink Knot.figureEight.toSphere N).coeff.sum fun i c => (c : ℂ) * (i : ℂ) ^ 2) =
      32 * ((N : ℂ) ^ 2 - 1) := by
  rw [moment_figureEight_eq, show 2 / 2 + 1 = 2 from rfl, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Finset.prod_range_zero, Finset.prod_range_one, show 0 < N by omega, if_true]
  rw [show (1 : ℤ[T;T⁻¹]) = C 1 * T 0 by simp, ← single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  simp only [Int.cast_zero, zero_pow two_ne_zero, mul_zero, zero_add]
  split_ifs with h
  · have key : ∀ a b c d : ℤ, ((T a + T b - T c - T d : ℤ[T;T⁻¹]).coeff.sum
        fun i x => (x : ℂ) * (i : ℂ) ^ 2) = (a : ℂ) ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 := fun a b c d => by
      have h2 := coeff_eval₂_exp (T a + T b - T c - T d) 2
      rw [eq_div_iff (by norm_num [Nat.factorial])] at h2
      rw [← h2]
      simp only [map_add, map_sub, eval₂_T, LinkPoly.coe_exp_zpow, PowerSeries.coeff_rescale,
        PowerSeries.coeff_exp]
      simp [Nat.factorial]
      ring
    rw [key]
    push_cast
    ring
  · obtain rfl : N = 1 := by omega
    simp

end ColoredJones

end
