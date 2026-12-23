/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.KTheory.CircleFamily

/-!
# The circle group fixing the circle, with turning representations

## Main definitions

* `KTheory.Winding.circleRep`: the circle group fixes each point of the circle for conjugation
  and acts over it on `ℓ²(ℤ)` by the representations moved once round by the shift.
-/

noncomputable section

namespace KTheory.Winding

/-- Conjugation of the circle group fixes each point. -/
theorem smul_conjugation_circle (g : Circle) (x : Conjugation Circle) : g • x = x := by
  change g * Conjugation.out x * g⁻¹ = Conjugation.out x
  rw [mul_comm g, mul_inv_cancel_right]

/-- The family of representations over the circle that is moved once round by the shift. -/
def circleRep : FamilyRep Circle (Conjugation Circle) Space :=
  familyRep 1 (MonoidHom.id Circle) continuous_id Conjugation.out continuous_id
    smul_conjugation_circle

end KTheory.Winding

end
