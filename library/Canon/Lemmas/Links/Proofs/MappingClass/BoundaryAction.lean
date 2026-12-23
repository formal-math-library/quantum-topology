import Canon.Lemmas.StableMappingClass.Bridge.BoundaryAction
import Canon.Published.MappingClass.BoundaryAction

/-!
# Mapping classes acting at a boundary point

The two constructions of the action of a mapping class group on the fundamental group at a point
of the boundary agree, and so do the actions read in a marking of the fundamental group.

## Main results

* `Published.Links.BoundaryAction.boundaryAction_eq`: the action on the fundamental group.
* `Published.Links.BoundaryAction.markedAction_eq`: the action read in a marking.
-/

open Surface
open scoped Manifold ContDiff

namespace Published.Links.BoundaryAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {x₀ : S}

/-- **The action on the fundamental group.** The homomorphisms `StableMappingClass.boundaryAction`
and `Published.MappingClass.boundaryAction` from the mapping class group to the automorphisms of
the fundamental group at a boundary point are equal. -/
theorem boundaryAction_eq (hx₀ : x₀ ∈ I.boundary S) :
    StableMappingClass.boundaryAction (o := o) hx₀ = MappingClass.boundaryAction o hx₀ :=
  QuotientGroup.monoidHom_ext _ <| MonoidHom.ext fun _ => MulEquiv.ext fun _ => rfl

/-- **The action read in a marking.** For every isomorphism `m` of the fundamental group with a
group `G`, the homomorphisms `StableMappingClass.markedAction` and
`Published.MappingClass.markedAction` from the mapping class group to the automorphisms of `G` are
equal. -/
theorem markedAction_eq (hx₀ : x₀ ∈ I.boundary S) {G : Type*} [Group G]
    (m : FundamentalGroup S x₀ ≃* G) :
    StableMappingClass.markedAction (o := o) hx₀ m = MappingClass.markedAction o hx₀ m :=
  congrArg (MulAut.congr m).toMonoidHom.comp (boundaryAction_eq o hx₀)

end Published.Links.BoundaryAction
