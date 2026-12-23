/-
Ad-locally finite elements have finite-dimensional adjoint orbits.
-/
import Canon.Lemmas.Hopf.AdLocallyFinite

/-!
# The adjoint orbit of an ad-locally finite element

An element of a Hopf algebra is ad-locally finite exactly if its orbit under the adjoint action
spans a finite-dimensional space.

## Main results

* `HopfAlgebra.mem_adLocallyFinitePart_iff`.
-/

namespace HopfAlgebra

/-- An element `x` of a Hopf algebra lies in the ad-locally finite part exactly if the elements
`∑ a₍₁₎ x S(a₍₂₎)`, for all `a`, span a finite-dimensional space. -/
theorem mem_adLocallyFinitePart_iff {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {x : U} :
    x ∈ adLocallyFinitePart k U ↔
      FiniteDimensional k (Submodule.span k (Set.range fun a : U => Hopf.adjoint k a x)) := by
  constructor
  · rintro ⟨W, _, hx, hW⟩
    refine Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 ?_)
    rintro _ ⟨a, rfl⟩
    exact (congrArg (· ∈ W) (adjointAction_eq_hopfAdjoint a x)).mp (hW a x hx)
  · intro h
    exact mem_adLocallyFinitePart_of_forall (Submodule.span k (Set.range _)) fun a =>
      Submodule.subset_span (Set.mem_range_self a)

end HopfAlgebra
