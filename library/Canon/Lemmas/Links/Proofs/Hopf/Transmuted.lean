import Canon.Hopf.DualBraided
import Canon.Lemmas.Hopf.Triangular.TransmutedPower

/-!
# The transmuted coalgebra and the dual braided Hopf algebra

A Hopf algebra with a universal R-matrix carries a second comultiplication, one of the five
operations of its dual braided Hopf algebra `Hopf.dualBraidedHopf`. For a triangular structure the
library also has the coalgebra `Hopf.Triangular.Transmuted`, on the same module. Its
comultiplication and its counit are those of the dual braided Hopf algebra.

## Main results

* `Published.Links.Transmuted.comul_counit_eq`: the two comultiplications and the two counits agree.
-/

open TensorProduct

namespace Published.Links.Transmuted

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- The identity map, from the transmuted coalgebra of a triangular Hopf algebra to the Hopf algebra
itself. -/
noncomputable def toHopf (hR : Hopf.IsTriangular k R) : Hopf.Triangular.Transmuted hR ≃ₗ[k] A :=
  LinearEquiv.refl k A

/-- **The transmuted coalgebra.** The identity map carries the comultiplication and the counit of
the coalgebra `Hopf.Triangular.Transmuted` of a triangular Hopf algebra to those of the dual braided
Hopf algebra `Hopf.dualBraidedHopf`, its third and fourth operations. -/
theorem comul_counit_eq (hR : Hopf.IsTriangular k R) (x : Hopf.Triangular.Transmuted hR) :
    TensorProduct.congr (toHopf hR) (toHopf hR) (Coalgebra.comul x) =
        (Hopf.dualBraidedHopf hR.toIsUniversalRMatrix).2.2.1 (toHopf hR x) ∧
      Coalgebra.counit (R := k) x =
        (Hopf.dualBraidedHopf hR.toIsUniversalRMatrix).2.2.2.1 (toHopf hR x) :=
  ⟨LinearMap.congr_fun TensorProduct.map_id _, rfl⟩

end Published.Links.Transmuted
