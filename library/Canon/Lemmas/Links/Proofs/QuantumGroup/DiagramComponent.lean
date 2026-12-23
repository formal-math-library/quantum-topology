import Canon.Lemmas.Links.Proofs.QuantumGroup.CartanDatum
import Canon.Other.Proofs.Lemmas.QuantumGroup.ComponentDatum
import Canon.QuantumGroup.Component

/-!
# The connected components of a Dynkin diagram

The library has the set of connected components of the Dynkin diagram of a Cartan datum twice: as
`QuantumGroup.CartanDatum.Component`, the quotient of the index set by the relation `a i j ≠ 0`, and
as `Canon.CartanDatum.Component`, the quotient by the equivalence relation that it generates. Under
the bijection `Published.Links.CartanDatum.cartanDatumEquiv` of the two kinds of Cartan data both
have the same components, and every vertex lies in the same one.

## Main results

* `Published.Links.CartanDatum.componentEquiv`: the two sets of components are in bijection.
* `Published.Links.CartanDatum.componentEquiv_component`: the bijection carries the component of a
  vertex to the component of this vertex.
* `Published.Links.CartanDatum.component_eq_iff`: two vertices lie in one component of the first
  kind exactly when they lie in one of the second.
-/

namespace Published.Links.CartanDatum

variable {I : Type*} (C : QuantumGroup.CartanDatum I)

/-- The set `QuantumGroup.CartanDatum.Component` of connected components of the Dynkin diagram is
the set `Canon.CartanDatum.Component`: the class of a vertex goes to the class of this vertex. -/
def componentEquiv : C.Component ≃ (cartanDatumEquiv C).Component where
  toFun := Quot.lift (cartanDatumEquiv C).component fun _ _ h => (cartanDatumEquiv C).component_eq h
  invFun := Quotient.lift C.component fun _ _ h => Quot.eqvGen_sound h
  left_inv := by rintro ⟨i⟩; rfl
  right_inv := by rintro ⟨i⟩; rfl

/-- The component `QuantumGroup.CartanDatum.component` of a vertex is the component
`Canon.CartanDatum.component` of this vertex, under the bijection `componentEquiv`. -/
@[simp]
theorem componentEquiv_component (i : I) :
    componentEquiv C (C.component i) = (cartanDatumEquiv C).component i := rfl

/-- Two vertices have the same component `QuantumGroup.CartanDatum.component` exactly when they have
the same component `Canon.CartanDatum.component`. -/
theorem component_eq_iff (i j : I) :
    C.component i = C.component j ↔
      (cartanDatumEquiv C).component i = (cartanDatumEquiv C).component j := by
  rw [← componentEquiv_component, ← componentEquiv_component, (componentEquiv C).apply_eq_iff_eq]

end Published.Links.CartanDatum
