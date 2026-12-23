/-
The real bilinear form of the second derivative and the Levi form.
-/
import Canon.Lemmas.Links3.Complex.LeviForm
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Levi

/-!
# The Levi form from a real bilinear form

The proof that the Fubini-Study form is positive computes with the real bilinear form
`(u, v) ↦ -D²φ (u, i v)`, of which only the antisymmetric part enters.  This part is the official
two-form `dd^c φ`, that is `-4` times the imaginary part of the official Levi form, and it
determines the Levi form.

## Main results

* `Published3.Links.LeviBilinear.leviBilin_sub_leviBilin`: the antisymmetric part.
* `Published3.Links.LeviBilinear.leviForm_eq`: the Levi form from the bilinear form.
-/

open HodgeRiemann

namespace Published3.Links.LeviBilinear

variable {d : ℕ} {φ : (Fin d → ℂ) → ℝ} {z : Fin d → ℂ}

/-- The antisymmetric part of the form `(u, v) ↦ -D²φ (u, i v)` is the two-form `dd^c φ`. -/
theorem leviBilin_sub_eq_ddc (h : ContDiffAt ℝ 2 φ z) (u v : Fin d → ℂ) :
    leviBilin φ z u v - leviBilin φ z v u = ddc (Fin d → ℂ) φ z ![u, v] := by
  refine Eq.trans ?_ (ComplexForm.extDeriv_dc_apply h u v).symm
  rw [leviBilin_apply, leviBilin_apply]
  ring

/-- **The antisymmetric part of the bilinear form** `(u, v) ↦ -D²φ (u, i v)` is the imaginary part
of the official Levi form, times `-4`. -/
theorem leviBilin_sub_leviBilin (h : ContDiffAt ℝ 2 φ z) (u v : Fin d → ℂ) :
    leviBilin φ z u v - leviBilin φ z v u = -4 * (leviForm (Fin d → ℂ) φ z u v).im := by
  rw [leviBilin_sub_eq_ddc h, leviForm]
  simp
  ring

/-- **The official Levi form** is the Hermitian form with this imaginary part. -/
theorem leviForm_eq (h : ContDiffAt ℝ 2 φ z) (u v : Fin d → ℂ) :
    leviForm (Fin d → ℂ) φ z u v =
      ((leviBilin φ z u (Complex.I • v) - leviBilin φ z (Complex.I • v) u : ℝ) -
        Complex.I * (leviBilin φ z u v - leviBilin φ z v u : ℝ)) / 4 := by
  rw [leviBilin_sub_eq_ddc h, leviBilin_sub_eq_ddc h, leviForm]

end Published3.Links.LeviBilinear
