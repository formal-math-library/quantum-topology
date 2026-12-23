/-
The poles of a nondegenerate solution on the plane as its quasi-periods.
-/
import Canon.Lemmas.Lie.SpectralYangBaxter.OfTensor
import Canon.Lemmas.Lie.SpectralYangBaxter.Periods

/-!
# The poles of a nondegenerate solution are its quasi-periods

For a nondegenerate solution `r` of the classical Yang–Baxter equation on the whole plane a number
`w` is a pole exactly when `r (u + w) = (A ⊗ 1) (r u)` for an automorphism `A` of the algebra.  So a
trigonometric solution is periodic up to an automorphism.

## Main results

* `LieAlgebra.mem_poleSet_iff_exists_translate`: poles are quasi-periods.
* `LieAlgebra.IsTrigonometric.exists_translate`: trigonometric solutions are quasi-periodic.
-/

noncomputable section

open TensorProduct Module Filter Topology Set

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]

section

attribute [local instance] basisNormedAddCommGroup basisNormedSpace
attribute [local instance 2000] NormedSpace.complexToReal NormedField.toNormedSpace

/-- The poles of a nondegenerate solution on the plane are the numbers by which a translation acts
on it through an automorphism of the algebra. -/
theorem mem_poleSet_iff_exists_translate {r : ℂ → g ⊗[ℂ] g}
    (hr : IsDifferenceYangBaxterSolution r univ) (hnd : IsNondegenerateOn r univ) {w : ℂ} :
    w ∈ poleSet r ↔ ∃ A : g ≃ₗ⁅ℂ⁆ g, (fun u => r (u + w)) =ᶠ[codiscrete ℂ]
      fun u => LinearMap.rTensor g (A : g →ₗ[ℂ] g) (r u) := by
  obtain ⟨G, hG, hN, hRG⟩ := (isSolutionOn_contractCLM isOpen_univ isPreconnected_univ
    (mem_univ 0) hr hnd).exists_extension isConnected_univ
  have hev : ∀ u, (fun z => contractCLM g (r z)) =ᶠ[𝓝[≠] u] G := fun u => by
    have h := mem_codiscreteWithin.1 hRG u (mem_univ u)
    rw [disjoint_principal_right] at h
    filter_upwards [h] with z hz
    simpa using hz
  have hcontract : ∀ (A : g ≃ₗ⁅ℂ⁆ g) (t : g ⊗[ℂ] g) (η : g),
      contractCLM g (LinearMap.rTensor g (A : g →ₗ[ℂ] g) t) η = A (contractCLM g t η) :=
    fun A t η => by
      rw [contractCLM_apply, killingContract_rTensor, contractCLM_apply]
      rfl
  have ht : ∀ z, Tendsto (fun u => u + w) (𝓝[≠] z) (𝓝[≠] (z + w)) := fun z => by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_add_const w).tendsto z).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simpa using hu
  rw [mem_poleSet_iff_not_analyticAt (hN (mem_univ w)) (hev w),
    ← hG.mem_quasiPeriods_iff hN, mem_quasiPeriods]
  refine exists_congr fun A => ⟨fun hA => ?_, fun hA z η => ?_⟩
  · refine mem_codiscrete.2 fun z => disjoint_principal_right.2 ?_
    rw [compl_compl]
    filter_upwards [hev z, (ht z).eventually (hev (z + w))] with u hu hu'
    refine (contractCLM g).injective (ContinuousLinearMap.ext fun η => ?_)
    rw [hcontract, hu, hu', hA]
  · let Λ : (g →L[ℂ] g) →L[ℂ] (g →L[ℂ] g) :=
      ContinuousLinearMap.compL ℂ g g g (LinearMap.toContinuousLinearMap (A : g →ₗ[ℂ] g))
    have hΛ : Function.Injective Λ := fun P Q hPQ => ContinuousLinearMap.ext fun v =>
      A.injective (congrArg (fun T : g →L[ℂ] g => T v) hPQ)
    have h : (fun u => G (u + w)) =ᶠ[𝓝[≠] z] fun u => Λ (G u) := by
      have hz := disjoint_principal_right.1 (mem_codiscrete.1 hA z)
      rw [compl_compl] at hz
      filter_upwards [hz, hev z, (ht z).eventually (hev (z + w))] with u hu hu₁ hu₂
      refine ContinuousLinearMap.ext fun v => ?_
      rw [← hu₂, hu, hcontract, hu₁]
      rfl
    exact congrArg (fun T : g →L[ℂ] g => T η)
      (((meromorphicNFAt_comp_add_const_iff_meromorphicNFAt.2
        (hN (mem_univ _))).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
          ((hN (mem_univ z)).continuousLinearMap_apply Λ hΛ)).1 h).eq_of_nhds

end

/-- A trigonometric nondegenerate solution is periodic up to an automorphism of the algebra, with
every generator of its group of poles as a period. -/
theorem IsTrigonometric.exists_translate {r : ℂ → g ⊗[ℂ] g} (h : IsTrigonometric r)
    (hr : IsDifferenceYangBaxterSolution r univ) (hnd : IsNondegenerateOn r univ) :
    ∃ (p : ℂ) (A : g ≃ₗ⁅ℂ⁆ g), p ≠ 0 ∧ poleSet r = AddSubgroup.zmultiples p ∧
      (fun u => r (u + p)) =ᶠ[codiscrete ℂ]
        fun u => LinearMap.rTensor g (A : g →ₗ[ℂ] g) (r u) := by
  obtain ⟨-, p, hp, hpole⟩ := h
  obtain ⟨A, hA⟩ := (mem_poleSet_iff_exists_translate hr hnd).1
    (by rw [hpole]; exact AddSubgroup.mem_zmultiples p)
  exact ⟨p, A, hp, hpole, hA⟩

end LieAlgebra

end
