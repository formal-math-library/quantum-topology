/-
The sum over the localisation graphs as a polynomial in the weights of the torus.
-/
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldNumber
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.LaurentSeries

/-!
# When the sum over the graphs does not depend on the lift

The torus of the line acts on the resolved conifold in many ways, with the weights `a` and `b` on
the fibres of the two summands of the normal bundle.  The sum over the localisation graphs is a
polynomial in `a / t` and `b / t`.  So it does not depend on `b` if, with `t = 1` and
`b = β - 1 - a`, every coefficient of its expansion in `β` but the constant one vanishes at `a = ∞`.

## Main results

* `GromovWitten.AnyLift.conifoldSum_eq_of_taylor`: the sum over the graphs does not depend on `b`.
-/

noncomputable section

open MvPolynomial StatementNotions.GromovWitten

namespace GromovWitten.AnyLift

/-- A polynomial in the inverse of the variable. -/
theorem coeff_aeval_single (Q : Polynomial ℚ) (k : ℕ) :
    (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : ℚ) : LaurentSeries ℚ) Q).coeff (-(k : ℤ)) =
      Q.coeff k := by
  have hq : algebraMap ℚ (LaurentSeries ℚ) = HahnSeries.C := Subsingleton.elim _ _
  rw [Polynomial.aeval_def, hq, Polynomial.eval₂_eq_sum_range, HahnSeries.coeff_sum,
    Finset.sum_congr rfl fun i _ => show _ = if k = i then Q.coeff i else 0 by
      rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.single_pow, one_pow,
        HahnSeries.coeff_single]
      simp, Finset.sum_ite_eq, ite_eq_left_iff, Finset.mem_range]
  exact fun hk => (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- A polynomial in `x` and `y`, at a constant `x` and the variable `y` of the Laurent series. -/
theorem coeff_aevalAeval_C_single {K : Type*} [Field K] [Algebra ℚ K] (x : K)
    (Q : Polynomial (Polynomial ℚ)) (n : ℕ) :
    (Q.aevalAeval (HahnSeries.C x) (HahnSeries.single 1 1 : LaurentSeries K)).coeff n =
      Polynomial.aeval x (Q.coeff n) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, HahnSeries.coeff_add, hp, hq, Polynomial.coeff_add, map_add]
  | monomial m p =>
    have hp : Polynomial.aeval (HahnSeries.C x : LaurentSeries K) p =
        HahnSeries.C (Polynomial.aeval x p) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      exact Subsingleton.elim _ _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalAeval_C,
      Polynomial.aevalAeval_Y, hp, HahnSeries.single_pow, one_pow, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, HahnSeries.coeff_single, Polynomial.coeff_C_mul_X_pow, apply_ite
      (Polynomial.aeval x), map_zero]
    simp

/-- **The sum over the graphs does not depend on `b`** if, for `t = 1` and `b = β - 1 - a`, its
coefficients at the positive powers of `β` lie in a subgroup `M` that contains no polynomial in `a`
but zero. -/
theorem conifoldSum_eq_of_taylor {E : Type} [Field E] [Algebra ℚ E] {x : E} {M : AddSubgroup E}
    (hM : ∀ Q : Polynomial ℚ, Polynomial.aeval x Q ∈ M → Q = 0) {g d : ℕ}
    (h : ∀ n : ℕ, n ≠ 0 → (conifoldSum (1 : LaurentSeries E) g d (HahnSeries.C x)
      (HahnSeries.single 1 1 - 1 - HahnSeries.C x)).coeff n ∈ M)
    {K : Type} [Field K] [Algebra ℚ K] {t : K} (ht : t ≠ 0) (a b : K) :
    conifoldSum t g d a b = conifoldSum t g d a (-t - a) := by
  obtain ⟨P, hP⟩ := exists_aeval_eq_conifoldSum g d
  have h1 : ∀ {L : Type} [Field L] [Algebra ℚ L] (x y : L),
      conifoldSum 1 g d x y = aeval ![x, y] P := fun x y => by
    rw [hP _ one_ne_zero, div_one, div_one]
  set Q : Polynomial (Polynomial ℚ) := aeval ![Polynomial.C Polynomial.X,
    Polynomial.X - 1 - Polynomial.C Polynomial.X] P with hQ
  have key : ∀ {L : Type} [Field L] [Algebra ℚ L] (x y : L),
      aeval ![x, y - 1 - x] P = Q.aevalAeval x y := fun x y => by
    rw [hQ, ← AlgHom.comp_apply]
    congr 1
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp
  have hQ0 : Q = Polynomial.C (Q.coeff 0) := by
    ext1 n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [Polynomial.coeff_C_of_ne_zero hn]
    refine hM _ ?_
    rw [← coeff_aevalAeval_C_single, ← key, ← h1]
    exact h n hn
  have hc : ∀ y, aeval ![a / t, y - 1 - a / t] P = aeval ![a / t, 0 - 1 - a / t] P := fun y => by
    rw [key, key, hQ0, Polynomial.aevalAeval_C, Polynomial.aevalAeval_C]
  rw [hP K ht, hP K ht, show (-t - a) / t = 0 - 1 - a / t by field_simp; ring,
    ← hc (b / t + 1 + a / t), show b / t + 1 + a / t - 1 - a / t = b / t by ring]

end GromovWitten.AnyLift
