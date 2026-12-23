/-
Unique continuation of holomorphic open maps between Riemann surfaces with boundary.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.Continuation
import Canon.StatementNotions.OpenModuli.OpenClosedFamily

/-!
# Holomorphic open maps that agree near a point

## Main results

* `FurtherNotions.CircleCapping.eq_of_eventually_eq`: holomorphic open maps of a connected surface that
  agree near a point agree.
-/

open Filter Topology Manifold StatementNotions.OpenModuli
open scoped Manifold ContDiff

namespace FurtherNotions.CircleCapping

variable {S T : Type} [TopologicalSpace S] [PreconnectedSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace T] [T2Space T]
  [ChartedSpace (EuclideanHalfSpace 2) T] [IsManifold (𝓡∂ 2) ∞ T]

/-- **Unique continuation**: holomorphic open maps of a connected surface that agree near a point
agree. -/
theorem eq_of_eventually_eq {I : ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    {J : ∀ x : T, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hI : IsComplexFamily (n := 0) fun _ => I) (hJ : IsComplexFamily (n := 0) fun _ => J)
    {φ ψ : S → T} (hφ : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ)
    (hψ : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ ψ)
    (hφJ : ∀ x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x (I x v) = J (φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x v))
    (hψJ : ∀ x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x (I x v) = J (ψ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x v))
    {x₀ : S} (h₀ : φ =ᶠ[𝓝 x₀] ψ) : φ = ψ :=
  have b : ExtendedSimplex 0 := ⟨fun _ => 1, by simp⟩
  eq_of_eventuallyEq (hI.1 b) (hI.2.comp ((contMDiff_const (c := b)).prodMk contMDiff_id))
    (hJ.1 b) (hJ.2.comp ((contMDiff_const (c := b)).prodMk contMDiff_id))
    (hφ.mdifferentiable (by simp)) (hψ.mdifferentiable (by simp)) hφJ hψJ
    (fun x hx => ((hψ x).isInteriorPoint_iff (by simp)).1 hx) h₀

end FurtherNotions.CircleCapping
