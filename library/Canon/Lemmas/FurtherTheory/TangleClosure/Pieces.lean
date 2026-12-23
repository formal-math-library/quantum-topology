/-
The sutured Khovanov homology of a tangle is the sum of its bigraded parts.
-/
import Canon.Khovanov.TangleHomology
import Canon.Lemmas.Khovanov.AnnularFiltration

/-!
# The bigraded parts of the homology of a tangle

## Main results

* `FurtherTheory.TangleClosure.iSup_tangleSKhPiece_eq`: the parts of all homological and quantum
  degrees span the sutured Khovanov homology of the tangle.
-/

namespace FurtherTheory

namespace TangleClosure

open KhovanovB

universe u

/-- The parts of all homological and quantum degrees span the sutured Khovanov homology of a
tangle. -/
theorem iSup_tangleSKhPiece_eq (R : Type u) [CommRing R] {n c : ℕ} (T : Knot.BalancedTangle n c)
    {A : Diagram.AnnularPD} {o : A.toPD.Orientation} (hA : T.IsOrientedClosureDiagram A o) :
    (⨆ p : ℤ × ℤ, tangleSKhPiece R T hA p.1 p.2) = tangleSKh R n A :=
  (skhWeightPiece_eq_iSup A R o n).symm

end TangleClosure

end FurtherTheory
