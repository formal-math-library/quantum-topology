/-
The dilatation of a form of the plane.
-/
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.Forms
import Canon.Published3.Complex.BeltramiCoefficient

/-!
# The dilatation of a form of the plane

The proof on isothermal coordinates computes the dilatation of a bilinear form of the complex plane.
It is the Beltrami coefficient of the coefficients of the form.

## Main result

* `Published3.Links.FormDilatation.formDilatation_eq`
-/

namespace Published3.Links.FormDilatation

open Complex

/-- **The dilatation** of a bilinear form `B` is the Beltrami coefficient of the quadratic form
`B(1, 1) x² + 2 B(1, i) x y + B(i, i) y²`. -/
theorem formDilatation_eq (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
    StableMappingClass.Recon.formDilatation B = beltramiCoefficient (B 1 1) (B 1 I) (B I I) := by
  rw [StableMappingClass.Recon.formDilatation, beltramiCoefficient, real_smul, ofReal_inv,
    inv_mul_eq_div]
  congr 1
  push_cast
  ring

end Published3.Links.FormDilatation
