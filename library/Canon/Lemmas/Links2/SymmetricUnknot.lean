/-
The powers of the variables `a` and `q`, and the value of the unknot.
-/
import Canon.Homfly.SymmetricColoured

/-!
# The powers of `a` and `q`

## Main results

* `Published2.SymmetricHomfly.var_pow_ne_one`: no power of `a` or `q` with positive exponent is one.
* `Published2.SymmetricHomfly.symmetricUnknotValue_one_ne_zero`: the HOMFLY-PT polynomial of the
  unknot is not zero.
-/

namespace Published2.SymmetricHomfly

open Homfly

/-- No power of `a` or `q` with positive exponent is one. -/
theorem var_pow_ne_one (i : Fin 2) {n : ℕ} (hn : n ≠ 0) : (AQField.var i : AQField) ^ n ≠ 1 := by
  intro h
  have h1 : (MvPolynomial.X i ^ n : MvPolynomial (Fin 2) ℚ) = 1 :=
    IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField (by
      simpa only [map_pow, map_one, AQField.var, Units.val_mk0] using h)
  have h2 := congrArg (MvPolynomial.eval fun _ => (2 : ℚ)) h1
  simp only [map_pow, MvPolynomial.eval_X, map_one] at h2
  exact absurd h2 (one_lt_pow₀ one_lt_two hn).ne'

/-- The HOMFLY-PT polynomial of the unknot is not zero. -/
theorem symmetricUnknotValue_one_ne_zero : symmetricUnknotValue 1 ≠ 0 := by
  have h : ∀ i : Fin 2, (AQField.var i : AQField) - ↑(AQField.var i)⁻¹ ≠ 0 := fun i e => by
    refine var_pow_ne_one i two_ne_zero ?_
    have := congrArg (· * (AQField.var i : AQField)) (sub_eq_zero.1 e)
    simpa [sq] using this
  simpa [symmetricUnknotValue, AQField.a, AQField.q] using div_ne_zero (h 0) (h 1)

end Published2.SymmetricHomfly
