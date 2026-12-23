/-
The Chern classes of the Hodge bundle.
-/
import Canon.Lemmas.GromovWitten.ChernClass.EulerClass
import Canon.Lemmas.GromovWitten.Hodge.Homeomorph

/-!
# The Hodge classes

The Hodge classes are the coefficients of the equivariant Euler class of the Hodge bundle.

## Main results

* `GromovWitten.isHodgeClasses_iff`.
-/

open StableNodalCurve

noncomputable section

namespace GromovWitten

/-- **The Hodge classes** are the Chern classes of the Hodge bundle. -/
theorem isHodgeClasses_iff {g n : ℕ} (hg : 2 < 2 * g + n)
    {c : ℕ → ComplexCohomology (Moduli g n)} :
    IsHodgeClasses c ↔ ∀ j, c j = hodgeClass g n j :=
  isChernClasses_hodgeBundle_iff hg (hodgeBundleHomeomorph g n) hodgeBundleHomeomorph_smul
    proj_hodgeBundleHomeomorph

end GromovWitten
