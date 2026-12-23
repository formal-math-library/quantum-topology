import Canon.Lemmas.SharedLemmasB.FaddeevLine

/-!
# The quantum dilogarithm of Fock and Goncharov on the real line

The values of the quantum dilogarithm `Φ^ħ` on the real line lie on the unit circle. Accordingly
there are two forms of it: a continuous map to the circle, made from Kashaev's form of Faddeev's
function, and a bounded complex function, made from Faddeev's function `Φ_b` with `b = √ħ`. They
are the same function.

## Main results

* `Published.Links.FockGoncharovDilog.coe_comp_fockGoncharovDilog`: the two forms agree.
-/

namespace Published.Links.FockGoncharovDilog

/-- **The quantum dilogarithm on the line.** For every `ħ`, the continuous map
`Complex.fockGoncharovDilog ħ` to the circle, followed by the inclusion of the circle in the complex
plane, is the function `Complex.fockGoncharovPhiLine ħ`. -/
theorem coe_comp_fockGoncharovDilog (ħ : ℝ) :
    (fun x => (Complex.fockGoncharovDilog ħ x : ℂ)) = Complex.fockGoncharovPhiLine ħ :=
  funext (SharedLemmasB.fockGoncharovDilog_eq_fockGoncharovPhiLine ħ)

/-- The map to the circle is the only one with the values of `Complex.fockGoncharovPhiLine`. -/
theorem eq_fockGoncharovDilog_iff (ħ : ℝ) (f : C(ℝ, Circle)) :
    f = Complex.fockGoncharovDilog ħ ↔ ∀ x, (f x : ℂ) = Complex.fockGoncharovPhiLine ħ x := by
  simp only [← SharedLemmasB.fockGoncharovDilog_eq_fockGoncharovPhiLine, Circle.coe_inj,
    ContinuousMap.ext_iff]

end Published.Links.FockGoncharovDilog
