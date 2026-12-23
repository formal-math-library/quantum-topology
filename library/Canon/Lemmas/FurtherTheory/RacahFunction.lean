/-
The quantum 6j-symbol as a function of the parameter, and its value at a parameter.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Asymptotic

/-!
# The function `racahFunction` and the symbol of half-integers

## Main result

* `FurtherTheory.racahFunction_eq_spinSixJSymbol`: the two agree on admissible tuples.
-/

open QuantumGroup

namespace FurtherTheory

/-- On admissible tuples and for `t ≠ 0` the function is the symbol of half-integers at `t`. -/
theorem racahFunction_eq_spinSixJSymbol {b : Fin 6 → ℚ} (hb : IsAdmissibleSpinTuple b) {t : ℂ}
    (ht : t ≠ 0) :
    racahFunction b t = spinSixJSymbol (Units.mk0 t ht) (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) := by
  simp only [racahFunction, dif_pos (And.intro ht hb), triangleCoefficient_eq_spin,
    qFactorial_eq_balanced, spinSixJSymbol, sixJSymbol]

end FurtherTheory
