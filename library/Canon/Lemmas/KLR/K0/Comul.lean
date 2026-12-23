import Canon.KLR.GrothendieckRing

/-!
# The comultiplication `[Res]` of `K₀(R)` from the maps induced by restriction

There is a comultiplication `[Res]` on `K₀(R) = ⨁_ν K₀(R(ν))` as soon as restriction induces a
linear map `K₀(R(ν' + ν'')) → K₀(R(ν')) ⊗ K₀(R(ν''))` for all `ν'`, `ν''`.
-/

namespace KLRAlgebra.K0

universe u v

open scoped TensorProduct DirectSum

open KTheory.GradedK0 IdemModule LaurentPolynomial

section Comul

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]

/-- Property. There is a comultiplication `[Res]` on `K₀(R)` as soon as restriction induces a
linear map on every summand. -/
theorem exists_isComul (h : ∀ ν' ν'' : Multiset I, ∃ res, IsRestriction c Q ν' ν'' res) :
    ∃ Δ, K0.IsComul c Q Δ := by
  choose res hres using h
  refine ⟨DirectSum.toModule ℤ[T;T⁻¹] (Multiset I) _ fun ν =>
    ∑ p ∈ (Multiset.antidiagonal ν).toFinset,
      TensorProduct.map (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) p.1)
          (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) p.2) ∘ₗ
        res p.1 p.2 ∘ₗ DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (p.1 + p.2) ∘ₗ
          DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν, res, hres, fun ν x => ?_⟩
  rw [DirectSum.toModule_lof]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]

end Comul

end KLRAlgebra.K0
