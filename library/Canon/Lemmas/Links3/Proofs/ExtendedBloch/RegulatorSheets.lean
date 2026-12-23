/-
Representatives of the regulator of a flattening.
-/
import Canon.Lemmas.ExtendedBloch.RegulatorHom

/-!
# Sheets of the extended Rogers dilogarithm

The proofs that the regulator of a flattening is continuous and satisfies the five-term relation
work with two complex numbers for every pair of logarithms: the value `RogersSheets.sheet` of one
formula, and the value `RogersSheets.lift` of that formula or of the reflected one, away from the
cut of each.  Modulo `4π²` both are the official regulator, also on the cuts.  The class of the
second is `RogersSheets.value`, and `ExtendedBloch.regulator_eq_value` treats it.

## Main results

* `Published3.Links.RegulatorSheets.mk_sheet`
* `Published3.Links.RegulatorSheets.mk_lift`
-/

namespace Published3.Links.RegulatorSheets

open RogersSheets

/-- **The formula.** The class of `sheet` is the regulator. -/
theorem mk_sheet (w : ExtendedBloch.Cover) :
    (sheet w.1 : ℂ ⧸ periods) = ExtendedBloch.regulator w :=
  rfl

/-- **The formula and its reflection.** The class of `lift` is the regulator. -/
theorem mk_lift (w : ExtendedBloch.Cover) :
    (lift w.1 : ℂ ⧸ periods) = ExtendedBloch.regulator w :=
  (ExtendedBloch.regulator_eq_value w).symm

end Published3.Links.RegulatorSheets
