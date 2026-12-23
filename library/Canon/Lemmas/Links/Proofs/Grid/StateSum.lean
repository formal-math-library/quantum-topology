/-
The integral total Alexander grading and the state sum in one variable.
-/
import Canon.Lemmas.Grid.TotalAlexander
import Canon.Published.Grid.StateSum

/-!
# The total Alexander grading and the state sum of a grid diagram

The total Alexander grading of a grid state is defined as a rational number,
`Published.Grid.totalAlexander`, and as an integer, `Grid.Diagram.totalAlexander`. The state sum is
defined with one variable for every component of the link, `Published.Grid.stateSum`, and as a
Laurent polynomial in one variable, `Grid.Diagram.stateSum`.

## Main results

* `Published.Links.GridStateSum.cast_totalAlexander`: the two gradings agree.
* `Published.Links.GridStateSum.mapDomain_stateSum`: the Laurent polynomial is the state sum with
  all variables set equal.
* `Published.Links.GridStateSum.stateSum_knot`: for a knot the two state sums are the same.
-/

open AddMonoidAlgebra

namespace Published.Links.GridStateSum

variable {n : ℕ}

/-- **The total Alexander grading.**  The integer `Grid.Diagram.totalAlexander` of a grid state is
its total Alexander grading `Published.Grid.totalAlexander`. -/
theorem cast_totalAlexander (G : _root_.Grid.Diagram n) (x : _root_.Grid.State n) :
    (G.totalAlexander x : ℚ) = Published.Grid.totalAlexander G x :=
  G.totalAlexander_cast x

/-- The state sum `Grid.Diagram.stateSum` with its monomials moved by a map of the exponents. -/
theorem mapDomain_stateSum_int {A : Type*} (G : _root_.Grid.Diagram n) (f : ℤ → A) :
    mapDomain f G.stateSum =
      ∑ x : _root_.Grid.State n, single (f (G.totalAlexander x)) ((G.maslov x).negOnePow : ℤ) := by
  let φ : AddMonoidAlgebra ℤ ℤ →+ AddMonoidAlgebra ℤ A :=
    AddMonoidHom.mk' (mapDomain f) (mapDomain_add _)
  refine (map_sum φ _ _).trans (Finset.sum_congr rfl fun x _ => ?_)
  rw [map_zsmul, show φ (LaurentPolynomial.T (G.totalAlexander x)) =
    single (f (G.totalAlexander x)) 1 from mapDomain_single, smul_single, smul_eq_mul, mul_one]

/-- **The state sum.**  The Laurent polynomial `Grid.Diagram.stateSum` of a grid diagram is the state
sum `Published.Grid.stateSum` with the variables of all components set equal: both have the same
image in the group algebra of the rational exponents of one variable, in which Laurent polynomials
embed. -/
theorem mapDomain_stateSum (G : _root_.Grid.Diagram n) :
    mapDomain (fun s : G.Component → ℚ => ∑ c, s c) (Published.Grid.stateSum G) =
      mapDomain (fun a : ℤ => (a : ℚ)) G.stateSum := by
  let φ : AddMonoidAlgebra ℤ (G.Component → ℚ) →+ AddMonoidAlgebra ℤ ℚ :=
    AddMonoidHom.mk' (mapDomain fun s => ∑ c, s c) (mapDomain_add _)
  rw [mapDomain_stateSum_int]
  refine (map_sum φ _ _).trans (Finset.sum_congr rfl fun x _ => ?_)
  rw [cast_totalAlexander]
  exact mapDomain_single

/-- For a grid diagram of a knot the state sum `Published.Grid.stateSum` is the Laurent polynomial
`Grid.Diagram.stateSum` in the variable of the only component. -/
theorem stateSum_knot (G : _root_.Grid.Diagram n) [Subsingleton G.Component] :
    Published.Grid.stateSum G =
      mapDomain (fun (a : ℤ) (_ : G.Component) => (a : ℚ)) G.stateSum := by
  rw [mapDomain_stateSum_int]
  refine Finset.sum_congr rfl fun x _ => congrArg (fun s => single s _) (funext fun c => ?_)
  rw [cast_totalAlexander, Published.Grid.totalAlexander, Fintype.sum_subsingleton _ c]

end Published.Links.GridStateSum
