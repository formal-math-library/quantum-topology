/-
The exponential of a multiple of the product of two variables.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The exponential of a product

The power series `exp (c p q)` has the coefficient `c ^ d / d!` at `p ^ d q ^ d`, and no others.
-/

namespace FurtherTheorems.BVBFVGluing

/-- The coefficient of `exp (c p q)` at `q ^ d p ^ e`. -/
theorem coeff_exp_product {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (d e : ℕ) :
    MvPowerSeries.coeff (Finsupp.sumElim (Finsupp.single () d) (Finsupp.single () e))
      ((PowerSeries.exp R).subst (c • ∑ i : Unit,
        (MvPowerSeries.X (Sum.inr i) * MvPowerSeries.X (Sum.inl i) :
          MvPowerSeries (Unit ⊕ Unit) R))) =
      if d = e then algebraMap ℚ R (1 / d.factorial) * c ^ d else 0 := by
  classical
  have hX (n : ℕ) : (MvPowerSeries.X (Sum.inr ()) * MvPowerSeries.X (Sum.inl ()) :
      MvPowerSeries (Unit ⊕ Unit) R) ^ n =
        MvPowerSeries.monomial (Finsupp.sumElim (Finsupp.single () n) (Finsupp.single () n)) 1 := by
    have hsum : Finsupp.single (Sum.inr ()) n + Finsupp.single (Sum.inl ()) n =
        Finsupp.sumElim (Finsupp.single () n) (Finsupp.single () n) := by
      ext (i | i) <;> simp
    rw [mul_pow, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
      mul_one, hsum]
  have hs : PowerSeries.HasSubst (c • (MvPowerSeries.X (Sum.inr ()) * MvPowerSeries.X (Sum.inl ()) :
      MvPowerSeries (Unit ⊕ Unit) R)) := PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  have hcoeff (n : ℕ) : Finsupp.sumElim (Finsupp.single () d) (Finsupp.single () e) =
      Finsupp.sumElim (Finsupp.single () n) (Finsupp.single () n) ↔ d = n ∧ e = n := by
    refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h, h'⟩ => by rw [h, h']⟩
    · simpa using DFunLike.congr_fun h (Sum.inl ())
    · simpa using DFunLike.congr_fun h (Sum.inr ())
  rw [Finset.univ_unique, Finset.sum_singleton, PowerSeries.coeff_subst hs, finsum_eq_single _ d]
  · rw [PowerSeries.coeff_exp, smul_pow, map_smul, hX, MvPowerSeries.coeff_monomial]
    simp only [hcoeff, true_and, smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm]
  · intro n hn
    rw [smul_pow, map_smul, hX, MvPowerSeries.coeff_monomial, if_neg, smul_zero, smul_zero]
    exact fun h => hn ((hcoeff n).1 h).1.symm

end FurtherTheorems.BVBFVGluing
