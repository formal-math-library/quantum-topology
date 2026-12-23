/-
The identity cylinder of the proofs is the official cylinder.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Ends
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.CylinderDouble

/-!
# The cylinder over a closed manifold

The identity cylinder over a closed oriented manifold in the proofs is equivalent, as a bordism, to
the official cylinder, in every dimension.

## Main statements

* `Published2.Links.Bordism.official_idCylinder_equiv`
-/

open BordismB.ClosedOrientedManifold (ofOther)

namespace Published2.Links.Bordism

/-- The identity cylinder over a closed oriented manifold `X` in the proofs is equivalent to the
official cylinder over `X`, as a bordism from `X` to itself. -/
theorem official_idCylinder_equiv {m : ℕ} (X : Canon.ClosedOrientedManifold m) :
    (official X.idCylinder).Equiv (Published2.Bordism.cylinder (ofOther X)) :=
  official_cylinder_equiv _ _

end Published2.Links.Bordism
