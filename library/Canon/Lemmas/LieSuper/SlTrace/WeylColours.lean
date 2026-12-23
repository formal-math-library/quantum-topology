/-
The traces of several colours at Weyl representatives.
-/
import Canon.Lemmas.LieSuper.SlTrace.Colours
import Canon.Lemmas.LieSuper.SlTrace.WeylValues

/-!
# The trace series at Weyl representatives

The Weyl denominator times the traces in several colours has one value at points with permuted
weights, and none on the walls (`SlTrace.eval_weylDenominator_mul_eq`); so a series of such
products with rational values at the representatives of the shifted integer points is, shifted, a
series over the rationals.

## Main results

* `SlTrace.exists_ratSeries_traceColours`
-/

noncomputable section

open Finset MvPolynomial

namespace SlTrace

variable {n : ℕ} {ι : Type*} [Fintype ι] (E : ι → Matrix (Fin n) (Fin n) ℂ)
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The traces on a monomial with coefficient one. -/
theorem traceColours_monomial_one (e : S × ι →₀ ℕ) :
    traceColours E S (monomial e 1) =
      ∏ x, cartanPullback x (tracePolynomial E (monomial (colourPart e x) 1)) := by
  rw [traceColours_monomial, one_smul]

/-- **The rational series of the traces at the box points.** -/
theorem exists_ratSeries_traceColours (f : ℕ → MvPolynomial (S × ι) ℂ)
    (s : S × Fin (n - 1) → ℂ) (Y : (S × Fin (n - 1) → ℤ) → PowerSeries ℚ)
    (hY : ∀ a : S × Fin (n - 1) → ℤ,
      (∃ (x : S) (i k : Fin n), i ≠ k ∧ Y a = 0 ∧
        ∑ j, ((a (x, j) : ℂ) + s (x, j)) * cartanVector ℂ i j =
          ∑ j, ((a (x, j) : ℂ) + s (x, j)) * cartanVector ℂ k j) ∨
      ∃ (t' : S × Fin (n - 1) → ℂ) (τ : S → Equiv.Perm (Fin n)),
        (∀ x i, ∑ j, ((a (x, j) : ℂ) + s (x, j)) * cartanVector ℂ i j =
          ∑ j, t' (x, j) * cartanVector ℂ (τ x i) j) ∧
        PowerSeries.map (eval t')
            (PowerSeries.mk fun d => weylDenominator ℂ S n * traceColours E S (f d)) =
          PowerSeries.map (algebraMap ℚ ℂ) (Y a)) :
    ∃ R : PowerSeries (MvPolynomial (S × Fin (n - 1)) ℚ),
      PowerSeries.map (MvPolynomial.map (algebraMap ℚ ℂ)) R =
          PowerSeries.map (taylorShift s).toRingHom
            (PowerSeries.mk fun d => weylDenominator ℂ S n * traceColours E S (f d)) ∧
        (∀ a : S × Fin (n - 1) → ℤ, PowerSeries.map (eval fun p => (a p : ℚ)) R = Y a) ∧
        (FormalGauss.IsSummable
            (PowerSeries.mk fun d => weylDenominator ℂ S n * traceColours E S (f d)) →
          FormalGauss.IsSummable R) :=
  exists_ratSeries_of_weylValues _ (traceColours_monomial_one E)
    (fun e x σ => rename_tracePolynomial E σ (monomial (colourPart e x) 1))
    (fun d => ⟨f d, PowerSeries.coeff_mk d _⟩) s Y hY

end SlTrace

end
