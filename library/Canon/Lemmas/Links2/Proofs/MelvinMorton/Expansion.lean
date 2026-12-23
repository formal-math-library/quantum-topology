/-
The Melvin–Morton expansion and the Alexander–Conway series of the proofs, and the official ones.
-/
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion
import Canon.MelvinMorton.AlexanderConway
import Canon.MelvinMorton.HighestOrderPart
import Canon.MelvinMorton.RozanskyExpansion
import Canon.Other.Proofs.KnotPolynomial.MelvinMorton

/-!
# The Melvin–Morton expansion and the Alexander–Conway series

`Canon.KnotPolynomial.IsMelvinMortonExpansion f b` says that `b n j` is the coefficient of
`N ^ j * h ^ n` in a family of series `f N`, `N ≥ 1`. The official
`MelvinMorton.IsRozanskyExpansion K Δ P` says that the coloured Jones polynomials of the knot `K`
are `∑_j P_j(q ^ N) Δ(q ^ N)^{-(2 j + 1)} h^j` at `q = e^h`. It is the special case of the first
notion in which the family is that of the coloured Jones polynomials of `K` and the coefficients
are those of the rational functions `P_j Δ^{-(2 j + 1)}`.

`Canon.KnotPolynomial.alexanderConwaySeries C` is defined for every polynomial `C`, the official
`MelvinMorton.alexanderConwaySeries β` for the closure of a braid `β`; they agree when `C` is the
Conway polynomial of the closed braid.

## Main statements

* `Published2.Links.MelvinMorton.isRozanskyExpansion_iff_isMelvinMortonExpansion`
* `Published2.Links.MelvinMorton.familyHighestOrderPart_eq_highestOrderPart`
* `Published2.Links.MelvinMorton.alexanderConwaySeries_eq`
-/

open scoped Manifold LaurentPolynomial PowerSeries

open Canon.KnotPolynomial (IsMelvinMortonExpansion)

namespace Published2.Links.MelvinMorton

/-- The series `e^{h/2} - e^{-h/2}` of the proofs is the official one. -/
theorem expHalfSub_eq_halfExpDiff :
    _root_.MelvinMorton.expHalfSub = Canon.KnotPolynomial.halfExpDiff := by
  rw [_root_.MelvinMorton.expHalfSub, Canon.KnotPolynomial.halfExpDiff, neg_div]

/-- **The Alexander–Conway series agree.** The official series of the closure of a braid `β` is the
series of the proofs for the Conway polynomial of the closed braid. -/
theorem alexanderConwaySeries_eq {m : ℕ} [NeZero m] (β : Braid.BraidGroup m) :
    _root_.MelvinMorton.alexanderConwaySeries β =
      Canon.KnotPolynomial.alexanderConwaySeries (Burau.conwayPolynomial β) := by
  rw [_root_.MelvinMorton.alexanderConwaySeries, _root_.MelvinMorton.hDivExpHalfSub,
    Canon.KnotPolynomial.alexanderConwaySeries, Canon.KnotPolynomial.halfExpDiffDivX,
    expHalfSub_eq_halfExpDiff, Polynomial.aeval_def, RingHom.ext_int (algebraMap ℤ ℚ⟦X⟧)]

/-- The coefficient of `N ^ m * h ^ k` in `∑_j P_j(q ^ N) Δ(q ^ N)^{-(2 j + 1)} h^j` at `q = e^h`:
the coefficient of `x ^ m` in the series of `P_j Δ^{-(2 j + 1)}` at `e^x`, for `j = k - m`. -/
noncomputable def rationalCoeff (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]) (k m : ℕ) : ℚ :=
  if m ≤ k then PowerSeries.coeff m
    (LaurentPolynomial.eval₂ PowerSeries.C (PowerSeries.expUnitB 1) (P (k - m)) *
      ((LaurentPolynomial.expExpansion 1 Δ)⁻¹) ^ (2 * (k - m) + 1)) else 0

/-- The inverse of a series in `c * h` is the inverse series in `c * h`. -/
private theorem rescale_inv (c : ℚ) (f : ℚ⟦X⟧) :
    PowerSeries.rescale c f⁻¹ = (PowerSeries.rescale c f)⁻¹ := by
  have hc : PowerSeries.constantCoeff (PowerSeries.rescale c f) = PowerSeries.constantCoeff f := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  by_cases h : PowerSeries.constantCoeff f = 0
  · rw [PowerSeries.inv_eq_zero.2 h, map_zero, PowerSeries.inv_eq_zero.2 (hc.trans h)]
  · rw [PowerSeries.eq_inv_iff_mul_eq_one (by rwa [hc]), ← map_mul, PowerSeries.inv_mul_cancel _ h,
      map_one]

/-- A Laurent polynomial at `e^{c h}` is its series at `e^h`, in `c * h`. -/
private theorem rescale_eval₂_expUnit (c : ℚ) (p : ℚ[T;T⁻¹]) :
    PowerSeries.rescale c (LaurentPolynomial.eval₂ PowerSeries.C (PowerSeries.expUnitB 1) p) =
      LaurentPolynomial.eval₂ PowerSeries.C (PowerSeries.expUnitB c) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T k a =>
    rw [map_mul, map_mul, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_C,
      LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, PowerSeries.expUnit_zpow,
      PowerSeries.expUnit_zpow, PowerSeries.coe_expUnit, PowerSeries.coe_expUnit,
      PowerSeries.rescale_rescale]
    congr 1
    · ext n
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
      split_ifs with h
      · rw [h, pow_zero, one_mul]
      · rw [mul_zero]
    · rw [mul_one, mul_comm]

/-- The coefficient of `h ^ k` in the official series `∑_j P_j(q ^ n) Δ(q ^ n)^{-(2 j + 1)} h^j` is
a polynomial of degree at most `k` in `n`, with the coefficients `rationalCoeff Δ P k`. -/
theorem coeff_largeColourSeries (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]) (n k : ℕ) :
    PowerSeries.coeff k (_root_.MelvinMorton.largeColourSeries Δ P n) =
      ∑ m ∈ Finset.range (k + 1), rationalCoeff Δ P k m * (n : ℚ) ^ m := by
  rw [_root_.MelvinMorton.largeColourSeries, PowerSeries.coeff_mk, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  rw [show k + 1 - 1 - m = k - m by omega, Nat.sub_sub_self hm, rationalCoeff, if_pos hm,
    ← rescale_eval₂_expUnit, ← LaurentPolynomial.rescale_expExpansion_one, ← rescale_inv,
    ← map_pow, ← map_mul, PowerSeries.coeff_rescale, mul_comm]

/-- **The Melvin–Morton expansions agree.** Laurent polynomials `P_j` are the official
Melvin–Morton–Rozansky polynomials of a knot `K` with normalised Alexander polynomial `Δ` exactly if
`P_0 = 1` and the Melvin–Morton coefficients, in the sense of the proofs, of the coloured Jones
polynomials of `K` at `q = e^h` are the coefficients of the functions `P_j Δ^{-(2 j + 1)}`. -/
theorem isRozanskyExpansion_iff_isMelvinMortonExpansion
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]) :
    _root_.MelvinMorton.IsRozanskyExpansion K Δ P ↔
      Alexander.IsNormalizedAlexanderPolynomial K.complement Δ ∧ P 0 = 1 ∧
        IsMelvinMortonExpansion
          (fun n => LaurentPolynomial.expExpansion (1 / 4) (ColoredJones.ofLink K n))
          (rationalCoeff Δ P) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ⟨fun k m hkm => ?_, ?_⟩,
    fun h n hn => ?_⟩
  · rw [rationalCoeff, if_neg hkm.not_ge]
  · exact fun n hn k => (congrArg _ (h n hn)).trans (coeff_largeColourSeries Δ P n k)
  · exact PowerSeries.ext fun k => (h.2 n hn k).trans (coeff_largeColourSeries Δ P n k).symm

/-- Two polynomials `∑_{j ≤ n} b_j k^j` with the same values for all `k ≥ 1` have the same
coefficients. -/
private theorem eq_of_forall_sum_eq {n : ℕ} {b c : ℕ → ℚ}
    (h : ∀ k : ℕ, 1 ≤ k → ∑ j ∈ Finset.range (n + 1), b j * (k : ℚ) ^ j =
      ∑ j ∈ Finset.range (n + 1), c j * (k : ℚ) ^ j) {j : ℕ} (hj : j ≤ n) : b j = c j := by
  have key : (∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (b j)) =
      ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (c j) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Set.Infinite.mono (s := Set.range fun k : ℕ => ((k + 1 : ℕ) : ℚ)) ?_
      (Set.infinite_range_of_injective fun a b hab => by simpa using hab)
    rintro _ ⟨k, rfl⟩
    simpa only [Set.mem_ofPred_eq, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using
      h (k + 1) (Nat.le_add_left 1 k)
  have := congrArg (fun p => Polynomial.coeff p j) key
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.lt_succ_iff.2 hj] using this

/-- **The highest order parts agree.** If a family `f` has the Melvin–Morton coefficients `b` in the
sense of the proofs, then the official highest order part of the family `N * f N`, in whose
definition the series are divided by the colour `N`, is the highest order part of `b`. -/
theorem familyHighestOrderPart_eq_highestOrderPart {f : ℕ → ℚ⟦X⟧} {b : ℕ → ℕ → ℚ}
    (h : IsMelvinMortonExpansion f b) :
    _root_.MelvinMorton.familyHighestOrderPart (fun N => (N : ℚ) • f N) =
      Canon.KnotPolynomial.highestOrderPart b := by
  ext n
  have hf : ∀ k : ℕ, 1 ≤ k → PowerSeries.coeff n ((k : ℚ) • f k) / k =
      ∑ j ∈ Finset.range (n + 1), b n j * (k : ℚ) ^ j := fun k hk => by
    rw [map_smul, smul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (by omega)), h.2 k hk]
  have hex : ∃ c : ℕ → ℚ, ∀ k : ℕ, 1 ≤ k → PowerSeries.coeff n ((k : ℚ) • f k) / k =
      ∑ j ∈ Finset.range (n + 1), c j * (k : ℚ) ^ j := ⟨b n, hf⟩
  rw [_root_.MelvinMorton.familyHighestOrderPart, PowerSeries.coeff_mk, dif_pos hex,
    Canon.KnotPolynomial.highestOrderPart, PowerSeries.coeff_mk]
  exact eq_of_forall_sum_eq (fun k hk => (hex.choose_spec k hk).symm.trans (hf k hk)) le_rfl

end Published2.Links.MelvinMorton
