import Canon.Lemmas.KhovanovRozansky.ClosedGraphGrading

/-!
# Dimensions of the cohomology of a closed graph in each degree for `n = 2`

## Main statements

* `KhovanovRozansky.ClosedGraph.finrank_cohomology_two`: the dimension of `Hʲ(Γ)` is that of the
  part of degree `j` of the tensor power of `ℚ[X]/(X²)` over the circles left when the wide edges
  are deleted.
-/

open scoped TensorProduct DirectSum

namespace KhovanovRozansky

namespace ClosedGraph

variable {M : Type} (Γ : ClosedGraph M)

/-- For `n = 2` the cohomology `Hʲ(Γ)` of a closed graph without unmarked loops has the dimension
of the part of degree `j` of the `k`-th tensor power of `ℚ[X]/(X²)`, where `k` is the number of
circles left when the wide edges are deleted, provided that `p(Γ)` is congruent to the number of
wide edges plus `k`. -/
theorem finrank_cohomology_two (hl : Γ.loops = 0)
    (hp : ((Γ.wide.length + Γ.numCirclesDeletingWideEdges : ℕ) : ZMod 2) = (Γ.parity : ZMod 2))
    (j : ℤ) :
    Module.finrank ℚ (Γ.cohomology 2 j) = Module.finrank ℚ
      (CohomologyRing.tensorPowerHomogeneousSubmodule 2 Γ.numCirclesDeletingWideEdges j) := by
  obtain ⟨e, he⟩ := Γ.exists_cohomology_linearEquiv_mem_iff hl hp
  have hinj : Function.Injective
      (e.toLinearMap ∘ₗ DirectSum.lof ℚ ℤ (fun j => Γ.cohomology 2 j) j) := fun a b h =>
    DirectSum.of_injective j (e.injective h)
  have hrange : LinearMap.range (e.toLinearMap ∘ₗ DirectSum.lof ℚ ℤ (fun j => Γ.cohomology 2 j) j)
      = CohomologyRing.tensorPowerHomogeneousSubmodule 2 Γ.numCirclesDeletingWideEdges j :=
    Submodule.ext fun t => (he j t).symm
  rw [← hrange]
  exact (LinearEquiv.ofInjective _ hinj).finrank_eq

end ClosedGraph

end KhovanovRozansky
