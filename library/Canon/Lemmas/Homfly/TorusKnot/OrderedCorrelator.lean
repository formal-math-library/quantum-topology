/-
The coefficients of the logarithm of the generating function over ordered words.
-/
import Canon.Homfly.TorusKnotExpansion

/-!
# Correlators over ordered words

The logarithm of `∑_R W R s_R` is `∑_h (1/h!) ∑_w A_w p_(w₁) ⋯ p_(w_h)` over ordered words with
`A_w` symmetric.  The amplitude `W^(c)` of the word is `w₁ ⋯ w_h A_w`.

## Main results

* `Homfly.TorusKnot.connectedCorrelator_eq_smul`: the two normalisations.
* `Homfly.TorusKnot.coeff_connectedCorrelator_eq_mul`: on coefficients of Laurent series.
* `Homfly.TorusKnot.orderedCorrelator_eq_of_connectedCorrelator_eq`: either determines the other.
-/

noncomputable section

namespace Homfly.TorusKnot

variable {K : Type*} [CommRing K] [Algebra ℚ K] {h : ℕ}

/-- The number `A_w`: the coefficient of the monomial of `w` in the logarithm times the order of
the symmetries of `w`. -/
def orderedCorrelator (W : YoungDiagram → K) (w : Fin h → ℕ+) : K :=
  ((∑ i, Finsupp.single ((w i : ℕ) - 1) 1 : ℕ →₀ ℕ).prod fun _ k => k.factorial) •
    ∑ k ∈ Finset.Icc 1 h, ((-1) ^ (k + 1) / k : ℚ) •
      MvPowerSeries.coeff (∑ i, Finsupp.single ((w i : ℕ) - 1) 1)
        ((generatingFunction W - 1) ^ k)

/-- The product of the parts from their multiplicities. -/
theorem prod_parts_eq (w : Fin h → ℕ+) :
    ((∑ i, Finsupp.single ((w i : ℕ) - 1) 1 : ℕ →₀ ℕ).prod fun j k => (j + 1) ^ k) =
      ∏ i, (w i : ℕ) := by
  rw [← Finsupp.prod_finsetSum_index (by simp) (by simp [pow_add])]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finsupp.prod_single_index (by simp), pow_one, Nat.sub_add_cancel (w i).pos]

/-- **The amplitude is the product of the parts times `A_w`.** -/
theorem connectedCorrelator_eq_smul (W : YoungDiagram → K) (w : Fin h → ℕ+) :
    connectedCorrelator W w = (∏ i, (w i : ℕ)) • orderedCorrelator W w := by
  rw [connectedCorrelator, orderedCorrelator, smul_smul, Finsupp.prod_mul, prod_parts_eq,
    Nat.mul_comm]

/-- The coefficients of the amplitude of Laurent series. -/
theorem coeff_connectedCorrelator_eq_mul (W : YoungDiagram → LaurentSeries ℂ) (w : Fin h → ℕ+)
    (n : ℤ) : (connectedCorrelator W w).coeff n =
      (∏ i, ((w i : ℕ) : ℂ)) * (orderedCorrelator W w).coeff n := by
  rw [connectedCorrelator_eq_smul, HahnSeries.coeff_nsmul, Pi.smul_apply, nsmul_eq_mul,
    Nat.cast_prod]

/-- Equal amplitudes have equal numbers `A_w`. -/
theorem orderedCorrelator_eq_of_connectedCorrelator_eq {W W' : YoungDiagram → K}
    {w : Fin h → ℕ+} (he : connectedCorrelator W' w = connectedCorrelator W w) :
    orderedCorrelator W' w = orderedCorrelator W w := by
  have hne : ((∏ i, (w i : ℕ) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (w i).ne_zero)
  rw [connectedCorrelator_eq_smul, connectedCorrelator_eq_smul, ← Nat.cast_smul_eq_nsmul ℚ,
    ← Nat.cast_smul_eq_nsmul ℚ] at he
  exact (IsUnit.mk0 _ hne).smul_left_cancel.1 he

end Homfly.TorusKnot
