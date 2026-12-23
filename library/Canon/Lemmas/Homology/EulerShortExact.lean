/-
The Euler characteristic of the homology in a short exact sequence of cochain complexes.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Additivity of the Euler characteristic

In the long exact sequence of a short exact sequence of cochain complexes the alternating sums of
the ranks of the homology modules add up.

## Main results

* `CochainComplex.sum_finrank_homology_of_shortExact`: the statement above, over an integral domain.
-/

universe v w

open CategoryTheory Finset Module

noncomputable section

namespace CochainComplex

variable {R : Type v} [CommRing R] {S : ShortComplex (CochainComplex (ModuleCat.{w} R) ℕ)}

/-- In degree zero the homology of a subcomplex is a submodule of the homology. -/
theorem injective_homologyMap_zero (hS : S.ShortExact) :
    Function.Injective (HomologicalComplex.homologyMap S.f 0) := by
  have := hS.mono_f
  have : Mono (HomologicalComplex.cyclesMap S.f 0) := by
    have : Mono (HomologicalComplex.cyclesMap S.f 0 ≫ S.X₂.iCycles 0) := by
      rw [HomologicalComplex.cyclesMap_i]
      infer_instance
    exact mono_of_mono _ (S.X₂.iCycles 0)
  have := S.X₁.isIso_homologyπ ((ComplexShape.up ℕ).prev 0) 0 rfl (by simp)
  have := S.X₂.isIso_homologyπ ((ComplexShape.up ℕ).prev 0) 0 rfl (by simp)
  have : Mono (S.X₁.homologyπ 0 ≫ HomologicalComplex.homologyMap S.f 0) := by
    rw [HomologicalComplex.homologyπ_naturality]
    infer_instance
  exact (ModuleCat.mono_iff_injective _).1 ((mono_comp_iff_of_isIso (S.X₁.homologyπ 0) _).1 this)

/-- The rank of a finitely generated module over a domain is the sum of those of the kernel and the
range of a map. -/
theorem finrank_range_add_ker [IsDomain R] {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] (f : M →ₗ[R] N) :
    finrank R (LinearMap.range f) + finrank R (LinearMap.ker f) = finrank R M := by
  rw [← f.quotKerEquivRange.finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

/-- **Additivity of the Euler characteristic.**  In a short exact sequence of cochain complexes with
finitely generated homology over a domain, the alternating sum of the ranks of the homology of the
middle complex below `N` is the sum of those of the outer ones, when the homology of the first
complex is zero in degree `N`. -/
theorem sum_finrank_homology_of_shortExact [IsDomain R] (hS : S.ShortExact)
    (h₁ : ∀ n, Module.Finite R (S.X₁.homology n)) (h₂ : ∀ n, Module.Finite R (S.X₂.homology n))
    (h₃ : ∀ n, Module.Finite R (S.X₃.homology n)) {N : ℕ} (hN : Subsingleton (S.X₁.homology N)) :
    ∑ n ∈ range N, (-1) ^ n * (finrank R (S.X₂.homology n) : ℤ) =
      ∑ n ∈ range N, (-1) ^ n * (finrank R (S.X₁.homology n) : ℤ) +
        ∑ n ∈ range N, (-1) ^ n * (finrank R (S.X₃.homology n) : ℤ) := by
  let k (n : ℕ) : ℕ := finrank R (LinearMap.ker (HomologicalComplex.homologyMap S.f n).hom)
  have key (n : ℕ) : (finrank R (S.X₂.homology n) : ℤ) =
      finrank R (S.X₁.homology n) - k n + (finrank R (S.X₃.homology n) - k (n + 1)) := by
    have e₂ := (hS.homology_exact₂ n).moduleCat_range_eq_ker
    have e₁ := (hS.homology_exact₁ n (n + 1) rfl).moduleCat_range_eq_ker
    have e₃ := (hS.homology_exact₃ n (n + 1) rfl).moduleCat_range_eq_ker
    have a := finrank_range_add_ker (HomologicalComplex.homologyMap S.f n).hom
    have b := finrank_range_add_ker (HomologicalComplex.homologyMap S.g n).hom
    have c := finrank_range_add_ker (hS.δ n (n + 1) rfl).hom
    replace e₂ := congrArg (fun p : Submodule R (S.X₂.homology n) => finrank R p) e₂
    replace e₁ := congrArg (fun p : Submodule R (S.X₁.homology (n + 1)) => finrank R p) e₁
    replace e₃ := congrArg (fun p : Submodule R (S.X₃.homology n) => finrank R p) e₃
    simp only [k]
    dsimp only at e₁ e₂ e₃
    omega
  have main (M : ℕ) : ∑ n ∈ range M, (-1) ^ n * (finrank R (S.X₂.homology n) : ℤ) =
      ∑ n ∈ range M, (-1) ^ n * (finrank R (S.X₁.homology n) : ℤ) +
        ∑ n ∈ range M, (-1) ^ n * (finrank R (S.X₃.homology n) : ℤ) + (-1) ^ M * k M := by
    induction M with
    | zero =>
      have : k 0 = 0 := by
        show finrank R (LinearMap.ker (HomologicalComplex.homologyMap S.f 0).hom) = 0
        rw [LinearMap.ker_eq_bot.2 (injective_homologyMap_zero hS), finrank_bot]
      simp [this]
    | succ M ih =>
      rw [sum_range_succ, sum_range_succ, sum_range_succ, ih, key]
      ring
  have hk : k N = 0 := by
    have := (LinearMap.ker
      (HomologicalComplex.homologyMap S.f N).hom).injective_subtype.subsingleton
    exact finrank_zero_of_subsingleton
  rw [main N, hk, Nat.cast_zero, mul_zero, add_zero]

end CochainComplex
