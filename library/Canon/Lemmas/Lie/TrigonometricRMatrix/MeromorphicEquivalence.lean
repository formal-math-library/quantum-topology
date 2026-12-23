import Canon.Lemmas.Lie.TrigonometricRMatrix.Equivalence

/-!
# Holomorphic equivalence as an equation between meromorphic maps

Belavin and Drinfeld compare meromorphic maps, which have no values at their poles. The relation
`LieAlgebra.IsHolomorphicallyEquivalent` asks for the equation at the points where both sides are
regular. For meromorphic maps this is the same: there it is enough that, for each `v`, both sides
agree as meromorphic maps of `u`, that is for all `u` outside a discrete closed set.

## Main results

* `LieAlgebra.isHolomorphicallyEquivalent_iff_eventuallyEq`: the comparison.
-/

noncomputable section

open TensorProduct Module Filter Topology Set

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

/-- **Holomorphic equivalence of meromorphic maps.** Two meromorphic maps `r` and `r'` are
holomorphically equivalent if and only if there are nonzero `c`, `μ` and a holomorphic family `φ` of
automorphisms such that `r' (u - v) = c (φ u ⊗ φ v)(r (μ (u - v)))` for every `v`, as an equation
between meromorphic maps of `u`. -/
theorem isHolomorphicallyEquivalent_iff_eventuallyEq {r r' : ℂ → g ⊗[ℂ] g}
    (hr : IsMeromorphicMapOn r univ) (hr' : IsMeromorphicMapOn r' univ) :
    IsHolomorphicallyEquivalent r r' ↔
      ∃ (c μ : ℂ) (φ : ℂ → g ≃ₗ⁅ℂ⁆ g), c ≠ 0 ∧ μ ≠ 0 ∧
        (∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (φ u x)) ∧
        ∀ v : ℂ, (fun u => r' (u - v)) =ᶠ[codiscrete ℂ] fun u =>
          c • TensorProduct.map (φ u : g →ₗ[ℂ] g) (φ v : g →ₗ[ℂ] g) (r (μ * (u - v))) := by
  refine exists_congr fun c => exists_congr fun μ => exists_congr fun φ => and_congr_right fun hc =>
    and_congr_right fun hμ => and_congr_right fun hφ => ⟨fun h v => ?_, fun h u v h₁ h₂ => ?_⟩
  · refine mem_codiscrete.2 fun u => disjoint_principal_right.2 ?_
    rw [compl_compl]
    have h₁ : ∀ᶠ z in 𝓝[≠] u, IsRegularAt r' (z - v) := by
      refine Tendsto.eventually ?_ ((eventually_isRegularAt (u - v)).2 hr')
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_sub_right v).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact fun e => hz (sub_left_injective e)
    have h₂ : ∀ᶠ z in 𝓝[≠] u, IsRegularAt r (μ * (z - v)) := by
      refine Tendsto.eventually ?_ ((eventually_isRegularAt (μ * (u - v))).2 hr)
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const_mul μ).comp (continuous_sub_right v)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact fun e => hz (sub_left_injective (mul_left_cancel₀ hμ e))
    filter_upwards [h₁, h₂] with z h₁ h₂ using h z v h₁ h₂
  · have e₁ : IsRegularAt (fun z => r' (z - v)) u := by
      have := IsRegularAt.comp_affine (r := r') (a := -v) (c := 1) (u := u)
        (by rwa [one_mul, neg_add_eq_sub])
      simpa only [one_mul, neg_add_eq_sub] using this
    have e₂ : IsRegularAt (fun z => r (μ * (z - v))) u := by
      have := IsRegularAt.comp_affine (r := r) (a := μ * -v) (c := μ) (u := u)
        (by rwa [← mul_add, neg_add_eq_sub])
      simpa only [← mul_add, neg_add_eq_sub] using this
    have e₃ := e₂.map_path φ (fun _ => φ v) hφ fun _ _ => differentiable_const _
    refine e₁.eq_of_eventuallyEq (r' := fun z => c • TensorProduct.map (φ z : g →ₗ[ℂ] g)
      (φ v : g →ₗ[ℂ] g) (r (μ * (z - v)))) (fun ψ => ?_) ?_
    · simpa using e₃ (c • ψ)
    · have := disjoint_principal_right.1 (mem_codiscrete.1 (h v) u)
      rwa [compl_compl] at this

end LieAlgebra
