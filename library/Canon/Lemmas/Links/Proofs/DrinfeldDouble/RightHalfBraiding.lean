import Canon.Lemmas.Hopf.DoubleCenter.RightCenter
import Canon.Published.DrinfeldDouble.HalfBraiding

/-!
# The right half-braiding of a representation of the Drinfeld double, in two versions

Let `H` be a finite-dimensional Hopf algebra. The restriction to `H` of a representation `M` of its
Drinfeld double has the half-braiding `x ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ x`. Both
`Hopf.DoubleCenter.rightHalfBraiding M` and `Published.DrinfeldDouble.halfBraiding M` are this
half-braiding on the same object.

## Main results

* `Published.Links.RightHalfBraiding.restrictObj_eq`: the two restrictions to `H` are equal.
* `Published.Links.RightHalfBraiding.rightHalfBraiding_eq`: the two half-braidings are equal.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorProduct
open Hopf (FDRep)

namespace Published.Links.RightHalfBraiding

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  (M : FDRep k (Hopf.DrinfeldDouble k H))

/-- The two restrictions to `H` of a representation of the double are equal. -/
theorem restrictObj_eq :
    Hopf.DoubleCenter.restrictObj M = (Published.DrinfeldDouble.restriction k H).obj M :=
  rfl

/-- Half-braidings with equal isomorphisms are equal. -/
theorem halfBraiding_ext {C : Type*} [Category* C] [MonoidalCategory C] {X : C}
    {β β' : HalfBraiding X} (h : ∀ Y, (β.β Y).hom = (β'.β Y).hom) : β = β' := by
  obtain ⟨β, _, _⟩ := β
  obtain ⟨β', _, _⟩ := β'
  obtain rfl : β = β' := funext fun Y => Iso.ext (h Y)
  rfl

/-- **The right half-braidings agree.** For every representation `M` of the Drinfeld double the
half-braiding `Hopf.DoubleCenter.rightHalfBraiding M` is equal to
`Published.DrinfeldDouble.halfBraiding M`; both live on the restriction of `M` to the Hopf
algebra. -/
theorem rightHalfBraiding_eq :
    Hopf.DoubleCenter.rightHalfBraiding M = Published.DrinfeldDouble.halfBraiding M := by
  refine halfBraiding_ext fun X => Quiver.Hom.unmop_inj (FDRep.hom_ext
    (TensorProduct.ext' fun x v => ?_))
  rw [Hopf.DoubleCenter.rightHalfBraiding_val (Module.finBasis k H)]
  exact (Published.DrinfeldDouble.halfMap_tmul M X.unmop (Module.finBasis k H) x v).symm

end Published.Links.RightHalfBraiding
