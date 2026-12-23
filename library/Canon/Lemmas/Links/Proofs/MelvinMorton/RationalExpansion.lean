import Canon.Lemmas.MelvinMorton.RationalExpansion
import Canon.Published.MelvinMorton.RationalExpansion

/-!
# Rational expansions with a given inverse of the denominator

The series `MelvinMorton.ratSeries P dinv` takes the inverse `dinv` of the denominator as a separate
argument. For the inverse of a polynomial it is the rational expansion
`Published.MelvinMorton.rationalExpansion` with this denominator, and every rational expansion is of
this form.

## Main results

* `Published.Links.RationalExpansion.ratSeries`: the two series agree.
* `Published.Links.RationalExpansion.rationalExpansion_eq`: the second series, for every
  denominator, in terms of the first.
-/

namespace Published.Links.RationalExpansion

open Published.MelvinMorton

/-- The rational expansion `Published.MelvinMorton.rationalExpansion` with denominator `Δ` is the
series `MelvinMorton.ratSeries` of the inverse of `Δ`. -/
theorem rationalExpansion_eq (Δ : Polynomial ℤ) (P : ℕ → Polynomial ℤ) :
    rationalExpansion Δ P = _root_.MelvinMorton.ratSeries P (Ring.inverse (Δ : PowerSeries ℤ)) :=
  rfl

/-- **Rational expansions.**  If the power series `dinv` is the inverse of the polynomial `d`, the
series `MelvinMorton.ratSeries P dinv` is the rational expansion
`Published.MelvinMorton.rationalExpansion d P` with denominator `d` and numerators `P`. -/
theorem ratSeries (P : ℕ → Polynomial ℤ) {d : Polynomial ℤ} {dinv : PowerSeries ℤ}
    (hd : (d : PowerSeries ℤ) * dinv = 1) :
    _root_.MelvinMorton.ratSeries P dinv = rationalExpansion d P := by
  rw [rationalExpansion_eq]
  exact congrArg _ (Ring.inverse_unit (Units.mkOfMulEqOne _ _ hd)).symm

end Published.Links.RationalExpansion
