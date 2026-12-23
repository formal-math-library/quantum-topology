/-
The monodromy of a trigonometric solution.
-/
import Canon.Lemmas.Lie.SpectralYangBaxter.OfTensor
import Canon.Lemmas.Lie.SpectralYangBaxter.Periods

/-!
# Monodromy at the poles

A nondegenerate solution on the plane is, away from isolated points, moved by each of its poles
through an automorphism of the Lie algebra in the first leg.

## Main results

* `LieAlgebra.exists_monodromy_of_mem_poleSet`: the automorphism at a pole.
-/

noncomputable section

open TensorProduct Module Filter Topology Set

namespace LieAlgebra

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

/-- At each pole `γ` of a nondegenerate solution on the plane there is an automorphism `A` with
`r (u + γ) = (A ⊗ 1) (r u)` off a discrete set. -/
theorem exists_monodromy_of_mem_poleSet {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] {r : ℂ → g ⊗[ℂ] g}
    (hr : IsDifferenceYangBaxterSolution r univ) (hnd : IsNondegenerateOn r univ) {γ : ℂ}
    (hγ : γ ∈ poleSet r) :
    ∃ A : g ≃ₗ⁅ℂ⁆ g, (fun u => r (u + γ)) =ᶠ[codiscrete ℂ]
      fun u => LinearMap.rTensor g (A : g →ₗ[ℂ] g) (r u) := by
  obtain ⟨G, hG, hN, hRG⟩ := (isSolutionOn_contractCLM isOpen_univ isPreconnected_univ
    (mem_univ 0) hr hnd).exists_extension isConnected_univ
  have hev : ∀ u, (fun z => contractCLM g (r z)) =ᶠ[𝓝[≠] u] G := fun u => by
    have h := mem_codiscreteWithin.1 hRG u (mem_univ u)
    rw [disjoint_principal_right] at h
    filter_upwards [h] with w hw
    simpa using hw
  obtain ⟨A, hA⟩ := mem_quasiPeriods.1 ((hG.mem_quasiPeriods_iff hN).2
    ((mem_poleSet_iff_not_analyticAt (hN (mem_univ γ)) (hev γ)).1 hγ))
  refine ⟨A, mem_codiscrete.2 fun u => disjoint_principal_right.2 ?_⟩
  have ht : Tendsto (fun w => w + γ) (𝓝[≠] u) (𝓝[≠] (u + γ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_add_const γ).tendsto u).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    simpa using hw
  rw [compl_compl]
  filter_upwards [hev u, ht.eventually (hev (u + γ))] with w hw hwγ
  refine (contractCLM g).injective (ContinuousLinearMap.ext fun η => ?_)
  rw [hwγ, hA, ← hw, contractCLM_apply, contractCLM_apply, killingContract_rTensor]
  rfl

end LieAlgebra

end
