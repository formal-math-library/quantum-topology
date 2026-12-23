/-
The series of the trivial connection of a knot is its Habiro series at `q = e^h`.
-/
import Canon.Lemmas.KnotResurgence.TrivialConnection

/-!
# The series of the trivial connection and the Habiro series

Habiro writes the coloured Jones polynomials of a knot as
`J_N = ∑ n < N, aₙ(q) ∏ j ∈ {1, …, n}, (q ^ N + q ^ (-N) - q ^ j - q ^ (-j))`, with Laurent
polynomials `aₙ` that do not depend on `N`. With `1` in place of `q ^ N` the sum becomes the Habiro
series of the knot, an infinite sum that makes sense at `q = e^h`.

## Main results

* `ColoredJones.isTrivialConnectionSeries_iff_habiroSeries`
* `ColoredJones.existsUnique_isTrivialConnectionSeries`
-/

noncomputable section

open scoped Manifold Nat

open LaurentPolynomial (T expExpansion)

namespace ColoredJones

open PowerSeries

/-- The series `e^{X h} + e^{-X h}` over the polynomials in the colour `X`. -/
private def colourSeries : PowerSeries (Polynomial ℚ) :=
  rescale Polynomial.X (exp (Polynomial ℚ)) + rescale (-Polynomial.X) (exp (Polynomial ℚ))

private theorem map_colourSeries (N : ℕ) :
    colourSeries.map (Polynomial.evalRingHom (N : ℚ)) =
      expExpansion (1 / 4) (T (4 * N) + T (-(4 * N))) := by
  ext k
  have h : (algebraMap ℚ (Polynomial ℚ)) (1 / (k ! : ℚ)) = Polynomial.C (1 / (k ! : ℚ)) := rfl
  rw [colourSeries, map_add, map_add (expExpansion _), map_add, map_add,
    LaurentPolynomial.expExpansion_T_eq_expUnit, LaurentPolynomial.expExpansion_T_eq_expUnit,
    coeff_coe_expUnit, coeff_coe_expUnit, coeff_map, coeff_map, coeff_rescale, coeff_rescale,
    coeff_exp, h]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_C]
  push_cast
  ring_nf

private theorem map_C_eval (N : ℕ) (f : PowerSeries ℚ) :
    (f.map Polynomial.C).map (Polynomial.evalRingHom (N : ℚ)) = f := by
  ext k
  simp

/-- The coefficient of `hᵏ` in the value of a Laurent polynomial at `T = e^{h/4}`. -/
private theorem ratCast_coeff_expExpansion (p : LaurentPolynomial ℤ) (k : ℕ) :
    ((coeff k (expExpansion (1 / 4) p) : ℚ) : ℂ) =
      p.coeff.sum fun i c => (c : ℂ) * ((i : ℂ) / 4) ^ k / (k ! : ℂ) := by
  rw [LaurentPolynomial.coeff_expExpansion_eq_sum, Finsupp.sum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The term of Habiro's expansion with the Laurent polynomial `a`, over the polynomials in the
colour. -/
private def habiroTerm (a : LaurentPolynomial ℤ) (n : ℕ) : PowerSeries (Polynomial ℚ) :=
  (expExpansion (1 / 4) a).map Polynomial.C * ∏ j ∈ Finset.range n, (colourSeries -
    (expExpansion (1 / 4) (T (4 * (j + 1)) + T (-(4 * (j + 1))))).map Polynomial.C)

private theorem map_habiroTerm (a : LaurentPolynomial ℤ) (n N : ℕ) :
    (habiroTerm a n).map (Polynomial.evalRingHom (N : ℚ)) =
      expExpansion (1 / 4) (a * ∏ j ∈ Finset.range n,
        (T (4 * N) + T (-(4 * N)) - T (4 * (j + 1)) - T (-(4 * (j + 1))))) := by
  rw [habiroTerm, map_mul, map_prod, map_C_eval, map_mul, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_sub, map_colourSeries, map_C_eval, ← map_sub, sub_sub]

private theorem coeff_habiroTerm_eq_zero (a : LaurentPolynomial ℤ) {n k : ℕ} (h : k < n) :
    coeff k (habiroTerm a n) = 0 := by
  have hX : (X : PowerSeries (Polynomial ℚ)) ^ n ∣ habiroTerm a n := by
    refine Dvd.dvd.mul_left ?_ _
    rw [← Finset.card_range n, ← Finset.prod_const, Finset.card_range]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ?_
    rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_map, map_add, map_add,
      LaurentPolynomial.expExpansion_T_eq_expUnit, LaurentPolynomial.expExpansion_T_eq_expUnit,
      coeff_coe_expUnit, coeff_coe_expUnit, colourSeries, map_add, coeff_rescale, coeff_rescale,
      coeff_exp]
    simp
  exact X_pow_dvd_iff.1 hX k h

/-- For a knot with Habiro's expansion
`J_N = ∑ n < N, aₙ(q) ∏ j ∈ {1, …, n}, (q ^ N + q ^ (-N) - q ^ j - q ^ (-j))`, `q = T⁴`, the series
of the trivial connection is the Habiro series `∑ n, aₙ(q) ∏ j ∈ {1, …, n}, (2 - q ^ j - q ^ (-j))`
at `q = e^h`. Its terms with `n > k` do not contribute to the coefficient of `hᵏ`. -/
theorem isTrivialConnectionSeries_iff_habiroSeries
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {a : ℕ → LaurentPolynomial ℤ}
    (ha : ∀ N : ℕ, 1 ≤ N → ofLink K N = ∑ n ∈ Finset.range N, a n * ∏ j ∈ Finset.range n,
      (T (4 * N) + T (-(4 * N)) - T (4 * (j + 1)) - T (-(4 * (j + 1)))))
    (f : PowerSeries ℂ) :
    IsTrivialConnectionSeries K f ↔ ∀ k : ℕ, coeff k f = ∑ n ∈ Finset.range (k + 1),
      (a n * ∏ j ∈ Finset.range n, (2 - T (4 * (j + 1)) - T (-(4 * (j + 1))))).coeff.sum
        fun i c => (c : ℂ) * ((i : ℂ) / 4) ^ k / (k ! : ℂ) := by
  have key : ∀ k N : ℕ, ((∑ n ∈ Finset.range (k + 1), coeff k (habiroTerm (a n) n)).map
      (algebraMap ℚ ℂ)).eval (N : ℂ) = ∑ n ∈ Finset.range (k + 1),
        (a n * ∏ j ∈ Finset.range n,
          (T (4 * N) + T (-(4 * N)) - T (4 * (j + 1)) - T (-(4 * (j + 1))))).coeff.sum
          fun i c => (c : ℂ) * ((i : ℂ) / 4) ^ k / (k ! : ℂ) := fun k N => by
    rw [Polynomial.eval_natCast_map, eq_ratCast, Polynomial.eval_finsetSum]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← ratCast_coeff_expExpansion, ← map_habiroTerm, coeff_map]
    rfl
  have hval : ∀ k N : ℕ, 1 ≤ N → ((∑ n ∈ Finset.range (k + 1), coeff k (habiroTerm (a n) n)).map
      (algebraMap ℚ ℂ)).eval (N : ℂ) =
        (ofLink K N).coeff.sum fun i c => (c : ℂ) * ((i : ℂ) / 4) ^ k / (k ! : ℂ) := by
    intro k N hN
    rw [key, ← ratCast_coeff_expExpansion, ha N hN, map_sum, map_sum]
    push_cast
    simp_rw [← ratCast_coeff_expExpansion]
    rw [Finset.sum_subset (Finset.range_mono (le_max_left (k + 1) N)),
      Finset.sum_subset (Finset.range_mono (le_max_right (k + 1) N))]
    · intro n _ hn
      rw [Finset.mem_range, not_lt] at hn
      rw [Finset.prod_eq_zero (Finset.mem_range.2 (show N - 1 < n by omega)), mul_zero, map_zero,
        map_zero, Rat.cast_zero]
      push_cast [Nat.cast_sub hN]
      ring_nf
    · intro n _ hn
      rw [Finset.mem_range, not_lt] at hn
      rw [← map_habiroTerm, coeff_map, coeff_habiroTerm_eq_zero _ (by omega), map_zero,
        Rat.cast_zero]
  have h0 : ∀ k : ℕ, ((∑ n ∈ Finset.range (k + 1), coeff k (habiroTerm (a n) n)).map
      (algebraMap ℚ ℂ)).eval 0 = ∑ n ∈ Finset.range (k + 1),
        (a n * ∏ j ∈ Finset.range n, (2 - T (4 * (j + 1)) - T (-(4 * (j + 1))))).coeff.sum
          fun i c => (c : ℂ) * ((i : ℂ) / 4) ^ k / (k ! : ℂ) := fun k => by
    have h := key k 0
    simp only [Nat.cast_zero, mul_zero, neg_zero, LaurentPolynomial.T_zero, one_add_one_eq_two] at h
    exact h
  refine ⟨fun hf k => ?_, fun h k => ⟨_, (h k).trans (h0 k).symm, hval k⟩⟩
  have hg : IsTrivialConnectionSeries K (mk fun k =>
      ((∑ n ∈ Finset.range (k + 1), coeff k (habiroTerm (a n) n)).map (algebraMap ℚ ℂ)).eval 0) :=
    fun k => ⟨_, coeff_mk _ _, hval k⟩
  rw [hf.eq hg, coeff_mk, h0]

/-- Every knot has exactly one series of the trivial connection. -/
theorem existsUnique_isTrivialConnectionSeries
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃! f : PowerSeries ℂ, IsTrivialConnectionSeries K f :=
  ⟨_, isTrivialConnectionSeries_trivialConnectionSum K,
    fun _ h => h.eq (isTrivialConnectionSeries_trivialConnectionSum K)⟩

end ColoredJones
