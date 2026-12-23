/-
Degrees of twists of the structure sheaf over an extension of the ground field.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionUnimodular
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ExtendedCurve
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Degrees over an extension of the ground field

The kernel and the cokernel of a linear map keep their dimensions over an extension of the ground
field, so the cohomology of the twists of the structure sheaf can be read off the charts over the
ground field.

## Main results

* `LinearMap.finrank_ker_baseChange`, `LinearMap.finrank_quotient_range_baseChange`.
* `ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.degree_poleDivisor`.
-/

noncomputable section

open AlgebraicSet CurveField Module TensorProduct

universe u

namespace LinearMap

variable {k M N : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  (f : M →ₗ[k] N) (K : Type*) [Field K] [Algebra k K]

/-- The dimension of a kernel over an extension of the ground field. -/
theorem finrank_ker_baseChange : finrank K (ker (f.baseChange K)) = finrank k (ker f) :=
  (tensorKerEquiv K K f).finrank_eq.symm.trans finrank_baseChange

/-- The dimension of a cokernel over an extension of the ground field. -/
theorem finrank_quotient_range_baseChange :
    finrank K ((K ⊗[k] N) ⧸ range (f.baseChange K)) = finrank k (N ⧸ range f) := by
  let g := (range f).mkQ.baseChange K
  have hg : Function.Surjective g := lTensor_surjective K (range f).mkQ_surjective
  have h : ker g = range (f.baseChange K) := by
    have h := lTensor_exact K (exact_map_mkQ_range f) (range f).mkQ_surjective
    exact Submodule.ext fun x ↦ h x
  rw [← h, (g.quotKerEquivOfSurjective hg).finrank_eq, finrank_baseChange]

end LinearMap

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k K F : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k} [Field K] [IsAlgClosed K]
  [Algebra k K] [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)] [Field F]
  [Algebra K F] [IsCurveField K F] {ψ : K ⊗[k] C.A →ₐ[K] F}

/-- **Degrees of twists** of the structure sheaf through the charts over the ground field. -/
theorem IsFunctionField.degree_poleDivisor (hψ : IsFunctionField ψ) (m : ℤ) :
    degree (m • poleDivisor (k := K) (ψ (C.coord K))) + 1 - genus K F =
      (finrank k (LinearMap.ker (C.twistedDifference m)) : ℤ) -
        finrank k (C.A ⧸ LinearMap.range (C.twistedDifference m)) := by
  let _ : Algebra (C.baseChange K).A F := ψ.toRingHom.toAlgebra
  have : IsScalarTower K (C.baseChange K).A F := .of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  have : IsFractionRing (C.baseChange K).A F := hψ.isFractionRing
  have ht : (C.baseChange K).coordField F = ψ (C.coord K) := congrArg ψ (C.res₀_tmul_t K)
  obtain ⟨hP₀, hP₁, -⟩ := poleDivisor_spec hψ.transcendental
  rw [← ht] at hP₀ hP₁ ⊢
  let g : (K ⊗[k] C.A₀) × (K ⊗[k] C.A₁) →ₗ[K] K ⊗[k] C.A := (C.baseChange K).twistedDifference m
  obtain ⟨e₀ : LinearMap.ker g ≃ₗ[K] _⟩ := (C.baseChange K).nonempty_ker_equiv_H0 hP₀ hP₁ m
  obtain ⟨e₁ : (_ ⧸ LinearMap.range g) ≃ₗ[K] _⟩ :=
    (C.baseChange K).nonempty_quotient_equiv_H1 hP₀ hP₁ m
  let e := TensorProduct.prodRight k K K C.A₀ C.A₁
  have hu : (C.baseChange K).overlapUnit = C.coord K := Units.ext (C.res₀_tmul_t K)
  have hg (x y) : g (x, y) = C.res₀ K x - ↑(C.coord K ^ m) * C.res₁ K y := hu ▸ rfl
  have he : (C.twistedDifference m).baseChange K = g ∘ₗ e.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun r x ↦ ?_
    change r ⊗ₜ[k] (C.i₀ x.1 - ↑(C.overlapUnit ^ m) * C.i₁ x.2) = g (r ⊗ₜ x.1, r ⊗ₜ x.2)
    rw [hg, C.coord_zpow, TensorProduct.tmul_sub]
    simp
  have h₀ := (C.twistedDifference m).finrank_ker_baseChange K
  have h₁ := (C.twistedDifference m).finrank_quotient_range_baseChange K
  rw [he, LinearMap.ker_comp, (e.ofSubmodule' _).finrank_eq, e₀.finrank_eq] at h₀
  rw [he, LinearMap.range_comp_of_range_eq_top _ e.range, e₁.finrank_eq] at h₁
  rw [← chi_divisorLattice, chi, h₀, h₁]

end ClassicalLanglands.Picard.TwoChartCurve
