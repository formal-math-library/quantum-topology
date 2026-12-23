/-
Pullback of paths of almost complex structures: the proofs and the official notion.
-/
import Canon.Lemmas.FloerAnalysis.CONT.StructureFamily
import Canon.Published2.AlmostComplexPath.Basic

/-!
# Pullback of paths of almost complex structures

The proofs pull a path on a symmetric product back along a diffeomorphism by carrying it along the
inverse.  This is the official pullback.
-/

open scoped Manifold ContDiff

namespace Published2.Links.AlmostComplexPath

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}

/-- **Pullbacks agree.**  For every diffeomorphism of symmetric products and every path of almost
complex structures on the second, the pullback in the proofs is the official one. -/
theorem pullbackPath_eq (Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d)
    (J : HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) :
    FloerAnalysis.pullbackPath Φ J = AlmostComplexPath.pullback Φ J := by
  refine funext fun s => funext fun x => ContinuousLinearMap.ext fun v => ?_
  refine (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective ?_
  exact (FloerAnalysis.intertwines_pullbackPath Φ J s x v).trans
    ((Φ.mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply _).symm

end Published2.Links.AlmostComplexPath
