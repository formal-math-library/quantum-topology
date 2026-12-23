/-
The coloured Jones polynomials as series and as rational functions.
-/
import Canon.Lemmas.FurtherTheorems.JonesTail.DecoratedBracket
import Canon.FurtherTheorems.JonesTail

/-!
# The coloured Jones polynomials as series and as rational functions

## Main result

* `FurtherTheorems.JonesTail.coloredJonesSeries_succ`: the series of a coloured Jones polynomial is a
  sign times the library's rational function of `A`, at `A = q ^ (-1 / 4)`.
-/

open HahnSeries LinkPoly

namespace FurtherTheorems.JonesTail

/-- The value of a rational function up to sign. -/
theorem eval_neg_one_pow_mul (m : ℕ) (f : RatFunc ℚ) (a : HahnSeries ℚ ℚ) :
    ((-1) ^ m * f).eval C a = (-1) ^ m * f.eval C a := by
  have hd (f : RatFunc ℚ) : (-f).denom ∣ f.denom :=
    (RatFunc.denom_dvd f.denom_ne_zero).2 ⟨-f.num, by rw [map_neg, neg_div, f.num_div_denom]⟩
  have h1 : (-f).denom = f.denom := Polynomial.eq_of_monic_of_associated (-f).monic_denom
    f.monic_denom (associated_of_dvd_dvd (hd f) (by simpa using hd (-f)))
  have h2 : (-f).num = -f.num :=
    mul_right_cancel₀ f.denom_ne_zero (f.num_denom_neg.trans (by rw [h1]))
  rcases m.even_or_odd with hm | hm
  · rw [hm.neg_one_pow, hm.neg_one_pow, one_mul, one_mul]
  · rw [hm.neg_one_pow, hm.neg_one_pow, neg_one_mul, neg_one_mul, RatFunc.eval, RatFunc.eval, h1,
      h2, Polynomial.eval₂_neg]
    exact neg_div _ _

/-- **The series of a coloured Jones polynomial** is a sign times the library's rational function of
`A`, at `A = q ^ (-1 / 4)`. -/
theorem coloredJonesSeries_succ (D : Diagram.PD) (o : D.Orientation) (n : ℕ) :
    coloredJonesSeries D o (n + 1) = (-1) ^ (n * (Fintype.card D.Component + 1)) *
      (coloredJonesRatio D o (n + 1)).eval C (single (-(1 / 4)) 1) := by
  rw [← eval_neg_one_pow_mul, coloredJonesRatio_succ, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]
  rfl

end FurtherTheorems.JonesTail
