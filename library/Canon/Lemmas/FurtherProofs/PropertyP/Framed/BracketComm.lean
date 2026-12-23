/-
The symmetry of the bracket of forms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedForms

/-!
# The bracket of forms

## Main result

* `FurtherProofs.PropertyP.formBracket_apply_succ_comm`
-/

namespace FurtherProofs.PropertyP

/-- The bracket of forms is symmetric except for its first component. -/
theorem formBracket_apply_succ_comm (a b : FormSpace) (i : Fin 3) :
    formBracket a b i.succ = formBracket b a i.succ := by
  simp only [formBracket_apply_succ, selfDual, Ring.lie_def]
  abel

end FurtherProofs.PropertyP
