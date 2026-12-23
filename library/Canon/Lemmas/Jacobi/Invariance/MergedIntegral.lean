/-
The integral on the merged configurations.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceValue
import Canon.Lemmas.Jacobi.Invariance.FaceWeight
import Canon.Lemmas.Jacobi.Invariance.STUFaces

/-!
# The integral on the merged configurations

The faces where two neighbouring legs or a vertex and a leg run together are products of a kernel
on the offset, of integral one, and the form on the configurations of the merged places.

## Main definitions

* `Jacobi.Invariance.mergedIntegral`

This file contains lemmas and auxiliary definitions only.
-/

open Set MeasureTheory
open scoped Classical

noncomputable section

namespace Jacobi.Invariance

variable {t m : ℕ} (q : Fin (m + 2)) (l : Fin (m + 1)) {Γ : CurveFamily} {u₀ : ℝ}
  (V : Variation Γ u₀)

/-- The integral of the form on the configurations of the merged places in cyclic order. -/
def mergedIntegral (R : Diagram (Fin t) (Fin (m + 2))) : ℝ :=
  ∫ z in knotTupleDomain (Γ.curve u₀),
    cyclicWeight (m + 1) z.1 * mergedForm q l V R (isEdgeDirection_edgeTails R) z

end Jacobi.Invariance
