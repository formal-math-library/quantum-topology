/-
Closure of the elements that are regular at a rank.
-/
import Canon.Homfly.TorusKnotFraction
import Mathlib.Algebra.Field.GeomSum

/-!
# Elements regular at a rank

The elements of `ℚ(q^(1/2), λ^(1/2))` that are regular at rank `N` form a subring and their value
there does not depend on the fraction.

## Main results

* `Homfly.TorusKnot.IsRegularAtRank.add`, `Homfly.TorusKnot.IsRegularAtRank.mul`,
  `Homfly.TorusKnot.isRegularAtRank_algebraMap`: the subring laws.
* `Homfly.TorusKnot.specialise_cross`: independence of the fraction.
* `Homfly.TorusKnot.specialise_box`: the value `[N]` of the quantum dimension of a box.
-/

noncomputable section

namespace Homfly.TorusKnot

open MvPolynomial

variable {N : ℕ} {f g : AQField}

/-- A polynomial is regular at every rank. -/
theorem isRegularAtRank_algebraMap (N : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    IsRegularAtRank N (algebraMap (MvPolynomial (Fin 2) ℚ) AQField p) :=
  ⟨p, 1, by simp, by simp⟩

/-- A sum of elements regular at a rank is regular there. -/
theorem IsRegularAtRank.add (hf : IsRegularAtRank N f) (hg : IsRegularAtRank N g) :
    IsRegularAtRank N (f + g) := by
  obtain ⟨a, b, hb, hab⟩ := hf
  obtain ⟨c, d, hd, hcd⟩ := hg
  refine ⟨a * d + c * b, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, ← hab, ← hcd]
  ring

/-- A product of elements regular at a rank is regular there. -/
theorem IsRegularAtRank.mul (hf : IsRegularAtRank N f) (hg : IsRegularAtRank N g) :
    IsRegularAtRank N (f * g) := by
  obtain ⟨a, b, hb, hab⟩ := hf
  obtain ⟨c, d, hd, hcd⟩ := hg
  refine ⟨a * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_⟩
  rw [map_mul, map_mul, ← hab, ← hcd]
  ring

/-- **The value at a rank**: two fractions of one element specialise to equal fractions. -/
theorem specialise_cross (N : ℕ) {a b c d : MvPolynomial (Fin 2) ℚ}
    (hab : f * algebraMap (MvPolynomial (Fin 2) ℚ) AQField b = algebraMap _ _ a)
    (hcd : f * algebraMap (MvPolynomial (Fin 2) ℚ) AQField d = algebraMap _ _ c) :
    aeval ![Polynomial.X ^ N, (Polynomial.X : Polynomial ℚ)] a *
        aeval ![Polynomial.X ^ N, (Polynomial.X : Polynomial ℚ)] d =
      aeval ![Polynomial.X ^ N, (Polynomial.X : Polynomial ℚ)] c *
        aeval ![Polynomial.X ^ N, (Polynomial.X : Polynomial ℚ)] b := by
  have h : a * d = c * b := by
    refine IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField ?_
    rw [map_mul, map_mul, ← hab, ← hcd]
    ring
  rw [← map_mul, ← map_mul, h]

/-- **The box at rank `N`**: the fraction `(a² - 1) q / (a (q² - 1))` becomes
`q^(1 - N) + q^(3 - N) + ⋯ + q^(N - 1)`. -/
theorem specialise_box (N : ℕ) :
    aeval ![Polynomial.X ^ N, (Polynomial.X : Polynomial ℚ)]
        ((X 0 ^ 2 - 1) * X 1 : MvPolynomial (Fin 2) ℚ) * Polynomial.X ^ (N - 1) =
      aeval ![Polynomial.X ^ N, (Polynomial.X : Polynomial ℚ)]
          (X 0 * (X 1 ^ 2 - 1) : MvPolynomial (Fin 2) ℚ) *
        ∑ i ∈ Finset.range N, (Polynomial.X : Polynomial ℚ) ^ (2 * i) := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hg := geom_sum_mul ((Polynomial.X : Polynomial ℚ) ^ 2) N
  have he : (Polynomial.X : Polynomial ℚ) * Polynomial.X ^ (N - 1) = Polynomial.X ^ N := by
    rw [← pow_succ']
    congr 1
    omega
  simp only [map_mul, map_sub, map_pow, map_one, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp only [← pow_mul] at hg
  rw [← pow_mul, mul_assoc, he, mul_comm N 2]
  linear_combination -(Polynomial.X : Polynomial ℚ) ^ N * hg

end Homfly.TorusKnot
