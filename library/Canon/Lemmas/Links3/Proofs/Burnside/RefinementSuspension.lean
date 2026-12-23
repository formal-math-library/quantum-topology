import Canon.Published3.Burnside.RefinementSuspension

/-!
# Suspensions of spatial refinements

The proofs about the realisation of a functor to the Burnside category suspend its spatial
refinements by the product of the little boxes with the unit interval.  The official suspension has
the same boxes, and the two homeomorphisms of the realisations are equal.

## Main results

* `Published3.Links.RefinementSuspensions.suspend_eq_stabilize`: little boxes.
* `Published3.Links.RefinementSuspensions.suspend_eq`, `suspendBoxes_eq`: spatial refinements.
* `Published3.Links.RefinementSuspensions.realizationSuspensionHomeomorph_eq`: realisations.
-/

open CategoryTheory Burnside

universe v₁ u₁ u

namespace Published3.Links.RefinementSuspensions

/-- The two stabilisations of little boxes agree. -/
theorem suspend_eq_stabilize {A X : Type*} {k : ℕ} {s : A → X} (e : BoxMap.Config k s) :
    BoxMap.Config.suspend e = BurnsideFunctor.stabilize e :=
  rfl

section Refinement

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}
  (R : SpatialRefinement F k)

/-- The two suspensions of a spatial refinement agree. -/
theorem suspend_eq : SpatialRefinement.suspend R = BurnsideFunctor.refinementSuspension R :=
  rfl

/-- The little boxes of the suspension of a spatial refinement. -/
theorem suspendBoxes_eq {x y : C} (p : Quiver.Path x y) :
    SpatialRefinement.suspendBoxes R p = (BurnsideFunctor.refinementSuspension R).boxes p :=
  rfl

end Refinement

/-- The two homeomorphisms from the suspension of the realisation to the realisation of the
suspension agree. -/
theorem realizationSuspensionHomeomorph_eq {n : ℕ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}} {k : ℕ}
    (R : SpatialRefinement F k) :
    SpatialRefinement.realizationSuspensionHomeomorph R =
      BurnsideFunctor.realizationSuspension R := by
  ext z
  induction z using Quot.ind with
  | mk z =>
    obtain ⟨z, s⟩ := z
    induction z using Quot.ind with
    | mk z => rcases z with _ | ⟨⟨x, y, p⟩, t, a⟩ <;> rfl

end Published3.Links.RefinementSuspensions
