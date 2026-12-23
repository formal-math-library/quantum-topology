/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ExtendedBloch.Reflection
import Canon.StateIntegral.Dilogarithm

/-!
# The principal branch of the Rogers dilogarithm

`RogersSheets.principal` is the Rogers dilogarithm that vanishes at `1`, on the principal branches.

## Main results

* `Published3.Links.PrincipalRogers.principal_eq`: it is the official function of a point and one of
  its logarithms, taken at the principal logarithm.
-/

namespace Published3.Links.PrincipalRogers

/-- The Rogers dilogarithm on the principal branches is the official one at the principal
logarithm, for every complex number. -/
theorem principal_eq (z : ℂ) :
    RogersSheets.principal z = Complex.rogersDilogAt z (Complex.log z) := by
  rw [RogersSheets.principal, Complex.rogersDilogAt]
  ring

end Published3.Links.PrincipalRogers
