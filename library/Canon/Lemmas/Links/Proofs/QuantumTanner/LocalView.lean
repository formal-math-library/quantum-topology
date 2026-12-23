import Canon.Lemmas.Quantum.NLTS.Tanner.SquareComplex
import Canon.Published.QuantumTanner.LocalView

/-!
# Local views on the squares of the left-right Cayley complex

A word on the squares of the left-right Cayley complex of a group has a local view at each vertex.
The vertices form four copies of the group, one for each pair of signs. The local view at any vertex
is `Published.QuantumTanner.localView`, and the local views at the vertices of the four copies are
also defined one by one. This file states that these are the same functions.

## Main results

* `Published.Links.QuantumTanner.localView_eq_view₀₀`, `localView_eq_view₁₀`, `localView_eq_view₀₁`
  and `localView_eq_view₁₁`: the four local views.
-/

namespace Published.Links.QuantumTanner

variable {F G A B : Type*} [Group G] (α : A → G) (β : B → G) (x : G × A × B → F)

/-- The local view `QuantumTanner.view₀₀` of a word is its local view
`Published.QuantumTanner.localView` at the vertices of the copy `(+, +)` of the group. -/
theorem localView_eq_view₀₀ :
    Published.QuantumTanner.localView α β x (false, false) = _root_.QuantumTanner.view₀₀ x :=
  rfl

/-- The local view `QuantumTanner.view₁₀` of a word is its local view
`Published.QuantumTanner.localView` at the vertices of the copy `(-, +)` of the group. -/
theorem localView_eq_view₁₀ :
    Published.QuantumTanner.localView α β x (true, false) = _root_.QuantumTanner.view₁₀ α x :=
  rfl

/-- The local view `QuantumTanner.view₀₁` of a word is its local view
`Published.QuantumTanner.localView` at the vertices of the copy `(+, -)` of the group. -/
theorem localView_eq_view₀₁ :
    Published.QuantumTanner.localView α β x (false, true) = _root_.QuantumTanner.view₀₁ β x :=
  rfl

/-- The local view `QuantumTanner.view₁₁` of a word is its local view
`Published.QuantumTanner.localView` at the vertices of the copy `(-, -)` of the group. -/
theorem localView_eq_view₁₁ :
    Published.QuantumTanner.localView α β x (true, true) = _root_.QuantumTanner.view₁₁ α β x :=
  rfl

end Published.Links.QuantumTanner
