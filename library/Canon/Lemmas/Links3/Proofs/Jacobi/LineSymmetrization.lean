/-
The symmetrisation onto one strand as a case of the official symmetrisation.
-/
import Canon.Lemmas.Jacobi.Parallel.StrandTheta

/-!
# The symmetrisation onto one strand

`Jacobi.lineSymmetrization` places the legs of an open Jacobi diagram on a single oriented interval
in all orders.  It is the official symmetrisation `Jacobi.symmetrizationAt` for a skeleton with one
site, which carries a colour before and an interval after.

## Main results

* `Published3.Links.lineSymmetrization_eq_symmetrizationAt`: the two maps are equal.
* `Published3.Links.lineSymmetrization_of`: the value on a diagram.
-/

noncomputable section

namespace Published3.Links

open Jacobi

variable (K : Type*) [Field K] [CharZero K]

/-- The symmetrisation onto one strand is the official one for a skeleton with a single site: free
legs of one colour go to an oriented interval. -/
theorem lineSymmetrization_eq_symmetrizationAt (hs hκ) :
    lineSymmetrization K = symmetrizationAt K () (fun _ : Unit => SiteKind.asterisk)
      (fun _ => SiteKind.interval) hs hκ :=
  rfl

/-- The symmetrisation onto one strand averages a diagram over the orders of its legs. -/
theorem lineSymmetrization_of (D : TangleDiagram Unit) :
    lineSymmetrization K (TangleSpace.of K _ D) = ((D.numLegs ()).factorial : K)⁻¹ •
      ((D.legs ()).permutations.map fun l =>
        TangleSpace.of K (fun _ => SiteKind.interval) (D.setLegs () l)).sum := by
  change symmetrizationAt K () _ _ _ _ _ = _
  exact TangleSpace.lift_of _ _ _ _ _ _ D

end Published3.Links
