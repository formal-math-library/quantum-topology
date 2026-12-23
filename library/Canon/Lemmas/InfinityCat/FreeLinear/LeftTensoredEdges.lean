import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.ModuleUnit.LiftsOverAlgebra

/-!
# CoCartesian edges of a left-tensored infinity-category

For `r : N ⟶ A` left tensored over `p : A ⟶ N(Δᵒᵖ)` the edges that are coCartesian over
`N(Δᵒᵖ)` are the `r`-coCartesian edges over `p`-coCartesian ones, and every `p`-coCartesian edge
lifts to one from any object over its source (Lurie, *Higher algebra*, Remark 4.2.2.16 and
*Higher topos theory*, Proposition 2.4.1.3).

## Main results

* `InfinityCat.IsLeftTensored.exists_isCoCartesianEdge_lift`: the lifts.
* `InfinityCat.IsLeftTensored.isCoCartesianEdge_iff`: the comparison of the two notions.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {A N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : N ⟶ A}

/-- The map to the monoidal infinity-category of a left-tensored one is an inner fibration. -/
theorem IsLeftTensored.innerFibration (h : IsLeftTensored p r) : InnerFibration r :=
  h.isIsofibration.2.2.1

/-- The base of a left-tensored infinity-category is a quasicategory. -/
theorem IsLeftTensored.quasicategory_base (h : IsLeftTensored p r) : Quasicategory A := by
  exact h.isIsofibration.2.1

/-- An edge is coCartesian over `N(Δᵒᵖ)` exactly when it is coCartesian over the monoidal
infinity-category with coCartesian image. -/
theorem IsLeftTensored.isCoCartesianEdge_iff (h : IsLeftTensored p r) (e : N _⦋1⦌) :
    IsCoCartesianEdge (r ≫ p) e ↔
      IsCoCartesianEdge r e ∧ IsCoCartesianEdge p (r.app _ e) :=
  isCoCartesianEdge_comp_iff_of_preserves h.isIsofibration h.isCoCartesianEdge_map e

/-- A coCartesian edge of the monoidal infinity-category lifts, from any object over its source,
to an edge that is coCartesian over it and over `N(Δᵒᵖ)`. -/
theorem IsLeftTensored.exists_isCoCartesianEdge_lift (h : IsLeftTensored p r) (y : N _⦋0⦌)
    (α : A _⦋1⦌) (hy : A.δ 1 α = r.app _ y) (hα : IsCoCartesianEdge p α) :
    ∃ f : N _⦋1⦌, N.δ 1 f = y ∧ r.app _ f = α ∧ IsCoCartesianEdge r f ∧
      IsCoCartesianEdge (r ≫ p) f :=
  exists_isCoCartesianEdge_lift_over h.isIsofibration h.isDeltaMonoidal.isCoCartesianFibration
    h.isCoCartesianFibration h.isCoCartesianEdge_map y α hy hα

end InfinityCat
