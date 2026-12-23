import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DualCohomology
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.Corepresentation
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.CotangentOfComparison

/-!
# Cotangent spaces from linear deformation functors

When the deformations of a point over a field form a linear deformation functor with the modules
`L₋`, `L₀`, `L₁`, the complex of these modules without differential is the cotangent space at
the point, and the spaces of which they are duals are the cohomology of the tangent complex.

## Main results

* `LanglandsSpectral.isCotangentSpace_of_linear`.
* `LanglandsSpectral.isTangentCohomology_of_linear`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open scoped ZeroObject

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- The complex of three modules without differential vanishes outside the degrees from minus one
to one. -/
theorem isZero_tripleFamily (Lm L₀ L₁ : ModuleCat.{u} K) (i : ℤ) (hi : i < -1 ∨ 1 < i) :
    IsZero ((zeroDiffComplex (tripleFamily Lm L₀ L₁)).X i) := by
  obtain hi | hi := hi
  · exact isZero_tripleFamily_of_lt Lm L₀ L₁ i hi
  · match i, hi with
    | Int.ofNat (n + 2), _ =>
      exact ModuleCat.isZero_of_subsingleton (ModuleCat.of K PUnit.{u + 1})

variable {Y : Prestack k} {σ : Y.points _⦋0⦌} (hK : IsField (K : Type u))
  (hσ : Y.proj.app _ σ = pointVertex K) {Lm L₀ L₁ : ModuleCat.{u} K}
  (h : IsLinearDeformationFunctor (deformationsOver K Y σ) Lm L₀ L₁)

include hK hσ h

/-- **A linear deformation functor has the complex of its modules as cotangent space.** -/
theorem isCotangentSpace_of_linear :
    Prestack.IsCotangentSpace K Y σ (zeroDiffComplex (tripleFamily Lm L₀ L₁)) := by
  obtain ⟨φ, -⟩ := h.componentsZero
  obtain ⟨y, -⟩ := π₀.mk_surjective (φ (0 : ModuleCat.{u} K) 0)
  obtain ⟨s, -⟩ := exists_moduleSection h.leftFibration
    (Functor.isZero _ fun _ => isZero_zero (ModuleCat.{u} K)) y
  obtain ⟨g, hg⟩ := h.exists_corepresentation hK s
  exact isCotangentSpace_of_comparison hσ _ (projective_zeroDiffComplex hK _)
    ⟨-1, isZero_tripleFamily_of_lt Lm L₀ L₁⟩ h.isLocalOverModules s g hg

/-- **A linear deformation functor with finite-dimensional modules has as tangent cohomology the
dual cohomology of their complex**, which is perfect. -/
theorem isTangentCohomology_of_linear [Module.Finite K Lm] [Module.Finite K L₀]
    [Module.Finite K L₁] (W : ℤ → ModuleCat.{u} K)
    (hW : ∀ i, Nonempty (W i ≅ dualCohomology (zeroDiffComplex (tripleFamily Lm L₀ L₁)) i)) :
    Prestack.IsTangentCohomology Y σ K W := by
  refine ⟨_, ⟨_, isCotangentSpace_of_linear hK hσ h,
    fun i => ⟨?_, (IsProjective.iff_projective _).2
      (projective_zeroDiffComplex hK (tripleFamily Lm L₀ L₁) i)⟩,
    (Set.finite_Icc (-1 : ℤ) 1).subset fun i hi => ?_, 𝟙 _, inferInstance⟩, hW⟩
  · match i with
    | Int.negSucc 0 => exact ‹Module.Finite K Lm›
    | Int.ofNat 0 => exact ‹Module.Finite K L₀›
    | Int.ofNat 1 => exact ‹Module.Finite K L₁›
    | Int.negSucc (_ + 1) => exact inferInstanceAs (Module.Finite K PUnit.{u + 1})
    | Int.ofNat (_ + 2) => exact inferInstanceAs (Module.Finite K PUnit.{u + 1})
  · by_contra h
    refine not_subsingleton_iff_nontrivial.2 hi (ModuleCat.subsingleton_of_isZero ?_)
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
    exact isZero_tripleFamily Lm L₀ L₁ i h

end LanglandsSpectral

end
