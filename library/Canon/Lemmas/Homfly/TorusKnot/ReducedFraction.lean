import Canon.Homfly.TorusKnotFraction
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Reduced fractions of `ℚ(q^(1/2), λ^(1/2))`

The values of an element of `ℚ(q^(1/2), λ^(1/2))` may be read off from its reduced fraction: where
some fraction of the element has no pole, the reduced one has none.

* `Homfly.TorusKnot.isExpansionFamily_iff`: a family of series is an element when its members are
  the values of the reduced fraction of the element, which has no pole.
* `Homfly.TorusKnot.isRegularAtRank_iff`: an element can be specialised at a rank when its reduced
  fraction can.
-/

noncomputable section

namespace Homfly.TorusKnot

open MvPolynomial IsFractionRing

/-- A fraction of an element is obtained from the reduced one by a common factor. -/
theorem exists_eq_mul_num_den {f : AQField} {n d : MvPolynomial (Fin 2) ℚ}
    (h : f * algebraMap (MvPolynomial (Fin 2) ℚ) AQField d = algebraMap _ _ n) :
    ∃ c, n = c * num (MvPolynomial (Fin 2) ℚ) f ∧ d = c * den (MvPolynomial (Fin 2) ℚ) f := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField
  have hf := (num_mul_den_eq_num_iff_eq (A := MvPolynomial (Fin 2) ℚ) (x := f)).mpr rfl
  have hcross : n * den (MvPolynomial (Fin 2) ℚ) f = num (MvPolynomial (Fin 2) ℚ) f * d :=
    hinj (by rw [map_mul, map_mul, ← h, ← hf]; ring)
  obtain ⟨c, hc⟩ := (num_den_reduced (MvPolynomial (Fin 2) ℚ) f).symm.dvd_of_dvd_mul_left
    (hcross ▸ Dvd.intro_left n rfl)
  refine ⟨c, mul_right_cancel₀ (nonZeroDivisors.coe_ne_zero (den _ f)) ?_, hc.trans (mul_comm _ _)⟩
  rw [hcross, hc]
  ring

/-- A family of series is an element of `ℚ(q^(1/2), λ^(1/2))` exactly when the reduced fraction of
the element has no pole at the points `(l, exp (g / 2))` and the series are its values there. -/
theorem isExpansionFamily_iff {f : AQField} {W : ℂˣ → LaurentSeries ℂ} :
    IsExpansionFamily f W ↔ ∀ l : ℂˣ,
      aeval (fieldPoint l) (den (MvPolynomial (Fin 2) ℚ) f : MvPolynomial (Fin 2) ℚ) ≠ 0 ∧
        W l = aeval (fieldPoint l) (num (MvPolynomial (Fin 2) ℚ) f) /
          aeval (fieldPoint l) (den (MvPolynomial (Fin 2) ℚ) f : MvPolynomial (Fin 2) ℚ) := by
  constructor
  · rintro ⟨n, d, h, hW⟩ l
    obtain ⟨c, rfl, rfl⟩ := exists_eq_mul_num_den h
    obtain ⟨h0, h1⟩ := hW l
    rw [map_mul] at h0 h1
    refine ⟨right_ne_zero_of_mul h0, eq_div_of_mul_eq (right_ne_zero_of_mul h0)
      (mul_left_cancel₀ (left_ne_zero_of_mul h0) ?_)⟩
    rw [← map_mul, ← h1]
    ring
  · exact fun h => ⟨_, _, num_mul_den_eq_num_iff_eq.mpr rfl, fun l =>
      ⟨(h l).1, by rw [(h l).2, div_mul_cancel₀ _ (h l).1]⟩⟩

/-- An element of `ℚ(q^(1/2), λ^(1/2))` can be specialised at rank `N` exactly when the denominator
of its reduced fraction does not vanish there. -/
theorem isRegularAtRank_iff {N : ℕ} {f : AQField} :
    IsRegularAtRank N f ↔ aeval ![Polynomial.X ^ N, (Polynomial.X : Polynomial ℚ)]
      (den (MvPolynomial (Fin 2) ℚ) f : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
  constructor
  · rintro ⟨n, d, hd, h⟩
    obtain ⟨c, -, rfl⟩ := exists_eq_mul_num_den h
    rw [map_mul] at hd
    exact right_ne_zero_of_mul hd
  · exact fun h => ⟨_, _, h, num_mul_den_eq_num_iff_eq.mpr rfl⟩

end Homfly.TorusKnot
