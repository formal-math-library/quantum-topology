/-
Change of base point along a constant path.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# Change of base point along a constant path

A continuous map `f` with `f x = y` induces a homomorphism of fundamental groups in two ways: as
`FundamentalGroup.map` followed by the change of base point along the constant path, and as
`FundamentalGroup.mapOfEq`.  They agree.
-/

namespace FundamentalGroup

/-- Along the constant path the induced automorphism is the induced map of loops. -/
theorem fundamentalGroupMulEquivOfPath_refl_map {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (a : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfPath ((Path.refl y).cast h rfl) (map f x a) = mapOfEq f h a := by
  subst h
  refine (fundamentalGroupMulEquivOfPath_refl _).trans ?_
  simp [mapOfEq]

end FundamentalGroup
