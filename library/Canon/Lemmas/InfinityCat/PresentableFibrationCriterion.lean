import Canon.InfinityCat.PresentableFibration

/-!
# A criterion for presentable fibrations

A coCartesian fibration with presentable fibres whose opposite is a coCartesian fibration is a
presentable fibration.

## Main results

* `InfinityCat.isCartesianFibration_of_isCoCartesianFibration_op`
* `InfinityCat.isPresentableFibration_of_isCoCartesianFibration_op`
-/

universe w u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- An inner fibration whose opposite is a coCartesian fibration is a Cartesian fibration. -/
theorem isCartesianFibration_of_isCoCartesianFibration_op [InnerFibration p]
    (h : IsCoCartesianFibration (opFunctor.map p)) : IsCartesianFibration p := by
  refine ⟨inferInstance, fun y f hy => ?_⟩
  obtain ⟨e, he, hpe, hc⟩ := h.2 (opObjEquiv.symm y) (opObjEquiv.symm f)
    ((op_δ S 1 _).trans (congrArg opObjEquiv.symm hy))
  exact ⟨opObjEquiv e, (congrArg opObjEquiv (op_δ X 1 e)).symm.trans (congrArg opObjEquiv he),
    congrArg opObjEquiv hpe, hc⟩

/-- A map with coCartesian transport in both directions and presentable fibres is a presentable
fibration. -/
theorem isPresentableFibration_of_isCoCartesianFibration_op (hp : IsCoCartesianFibration p)
    (hop : IsCoCartesianFibration (opFunctor.map p))
    (hfib : ∀ s : S _⦋0⦌, ∃ _ : Quasicategory (fibre p s : SSet.{u}),
      IsPresentable.{w} (fibre p s : SSet.{u})) : IsPresentableFibration.{w} p :=
  have := hp.1
  ⟨isCartesianFibration_of_isCoCartesianFibration_op hop, hp, hfib⟩

end InfinityCat
