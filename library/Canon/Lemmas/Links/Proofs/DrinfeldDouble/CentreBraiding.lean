/-
The half-braiding of a representation of the Drinfeld double in its two constructions.
-/
import Canon.Hopf.DrinfeldDoubleInclusion.Proofs.Centre
import Canon.Published.DrinfeldDouble.HalfBraiding

/-!
# The half-braiding of a representation of the Drinfeld double

Let `V` be a representation of the Drinfeld double of a finite-dimensional Hopf algebra `H`.
`Hopf.DrinfeldDouble.centreBraiding V` and `Published.DrinfeldDouble.halfBraiding V` are
half-braidings on the restriction of `V` to `H`, in the monoidal opposite of the category of
representations of `H`. They are equal, since both send `x ⊗ v` to `∑ eⁱ v ⊗ eᵢ x`.

* `Published.Links.CentreBraiding.centreBraiding_eq`: the equality.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorProduct
open Hopf (FDRep)

namespace Published.Links.CentreBraiding

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- **The half-braiding of a representation of the Drinfeld double.** The half-braiding
`Hopf.DrinfeldDouble.centreBraiding V` is `Published.DrinfeldDouble.halfBraiding V`. -/
theorem centreBraiding_eq (V : FDRep k (Hopf.DrinfeldDouble k H)) :
    Hopf.DrinfeldDouble.centreBraiding V = Published.DrinfeldDouble.halfBraiding V := by
  have h (X : (FDRep k H)ᴹᵒᵖ) : (Hopf.DrinfeldDouble.centreBraiding V).β X =
      (Published.DrinfeldDouble.halfBraiding V).β X := by
    refine Iso.ext (Quiver.Hom.unmop_inj (FDRep.hom_ext (TensorProduct.ext' fun x v => ?_)))
    exact (Hopf.DrinfeldDouble.centreBraiding_apply _ (Module.finBasis k H) V X x v).trans
      (Published.DrinfeldDouble.halfMap_tmul V X.unmop (Module.finBasis k H) x v).symm
  generalize Hopf.DrinfeldDouble.centreBraiding V = σ at h
  obtain ⟨β, _, _⟩ := σ
  obtain rfl : β = (Published.DrinfeldDouble.halfBraiding V).β := funext h
  rfl

end Published.Links.CentreBraiding
