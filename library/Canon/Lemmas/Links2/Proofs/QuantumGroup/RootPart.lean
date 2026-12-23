/-
The root part of the universal R-matrix for one parameter and for a parameter for each component.
-/
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixFormula

/-!
# The two forms of the root part of the universal R-matrix

The algebra `QuantumGroup.UhComp.ofSeries k C t` has a parameter for each component of the Dynkin
diagram, and the algebra `QuantumGroup.UhB k C τ` has one parameter. Both have a root part of the
universal R-matrix along a word, `QuantumGroup.UhComp.ofSeries.rootPart` and
`QuantumGroup.UhB.rMatrix.quasi`.

## Main results

* `rootPart_const`: for equal parameters the two root parts are the same element.
* `rootPart_eq_prod`: in general the first is the product of the second ones of the components.
-/

namespace Published2.Links.RootPart

open QuantumGroup PowerSeries

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)

/-- When all components of the Dynkin diagram have the same parameter `τ`, the root part along a
word is the one of the algebra with the parameter `τ`. -/
theorem rootPart_const (τ : k⟦X⟧) (w : List I) :
    UhComp.ofSeries.rootPart k C (fun _ => τ) w = UhB.rMatrix.quasi k C τ w :=
  rfl

/-- **The two forms of the root part.** For any parameters `t κ` of the components `κ` of the Dynkin
diagram, the root part along a word is the product, over a list of the components, of the images of
the root parts of the algebras with the one parameter `t κ`, under the maps that are the identity on
the generators of the nodes of `κ` and take the other generators to zero. -/
theorem rootPart_eq_prod (t : C.Component → k⟦X⟧) (w : List I) {l : List C.Component}
    (hl : l.Nodup) (hall : ∀ κ, κ ∈ l) :
    UhComp.ofSeries.rootPart k C t w = (l.map fun κ =>
      Hadic.completedTensorMap k (UhComp.ofSeries.classMap k C t κ)
        (UhComp.ofSeries.classMap k C t κ) (UhB.rMatrix.quasi k C (t κ) w)).prod :=
  (UhComp.ofSeries.list_prod_map_classMap_quasi k C t w l hl hall).symm

end Published2.Links.RootPart
