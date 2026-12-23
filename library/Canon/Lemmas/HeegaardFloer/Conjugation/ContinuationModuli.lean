/-
Holomorphic strips of conjugate families of almost complex structures.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.Lemmas.HeegaardFloer.Conjugation.Count
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.HeegaardFloer.Conjugation.ContinuationModuli.Basic

/-!
# Continuation moduli spaces under conjugation

Let a diffeomorphism `Φ` carry the family `K_{s,t}` to the conjugate of the family `K'_{s,t}`,
that is `dΦ ∘ K_{s,t} = -K'_{1-s,t} ∘ dΦ`.  The reflection `z ↦ -z̄` of the disk keeps the time
`t` of the strip, so `u ↦ Φ ∘ u ∘ (z ↦ -z̄)` is a bijection of the disks holomorphic for the two
families, and the counts that define continuation maps agree.

## Main results

* `HeegaardFloer.Conjugation.continuationCount_symHomeomorph`: the counts agree.
-/

open Metric Set Complex
open scoped Manifold ContDiff ComplexConjugate

namespace HeegaardFloer
namespace Conjugation

open FloerAnalysis

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {h : S ≃ₜ S'} {a b : Fin d → Set S} {a' b' : Fin d → Set S'}
  {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {K' : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}

/-- **The counts of strips of index zero between two points and between their images agree**, for
families that correspond under conjugation. -/
theorem continuationCount_symHomeomorph (H : IsConjugateCurves h a b a' b') (z : S)
    (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K)
    (hK' : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K')
    (hconj : IntertwinesConjugateFamily (symDiffeomorph H.anti d) K K')
    (x y : SymmetricProductSpace S d) (n : ℤ) :
    continuationCount a' b' (h z) K' (symHomeomorph h d x) (symHomeomorph h d y) n =
      continuationCount a b z K x y n := by
  have himg : ∀ φ, diskEquiv (symHomeomorph h d) ''
        continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b) x y φ =
      continuationModuli 𝓘(ℝ, Fin d → ℂ) K' (torus a') (torus b') (symHomeomorph h d x)
        (symHomeomorph h d y) (H.classEquiv x y φ) := fun φ =>
    image_continuationModuli hconj hK hK' H.image_upper H.image_lower φ
  unfold continuationCount
  refine congrArg (fun k : ℕ => (k : ZMod 2)) ?_
  refine Eq.trans (congrArg ncard ?_)
    (ncard_image_of_injective _ (diskEquiv (symHomeomorph h d)).injective)
  ext u'
  constructor
  · rintro ⟨φ', hμ, hm, hu'⟩
    obtain ⟨φ, rfl⟩ := (H.classEquiv x y).surjective φ'
    rw [← himg] at hu'
    obtain ⟨u, hu, rfl⟩ := hu'
    exact ⟨u, ⟨φ, fun μ => (hasClassMaslovIndex_classEquiv_iff H φ μ).symm.trans (hμ μ),
      fun m => (hasClassMultiplicity_classEquiv_iff H z φ m).symm.trans (hm m), hu⟩, rfl⟩
  · rintro ⟨u, ⟨φ, hμ, hm, hu⟩, rfl⟩
    exact ⟨H.classEquiv x y φ, fun μ => (hasClassMaslovIndex_classEquiv_iff H φ μ).trans (hμ μ),
      fun m => (hasClassMultiplicity_classEquiv_iff H z φ m).trans (hm m),
      (himg φ).le ⟨u, hu, rfl⟩⟩

end Conjugation
end HeegaardFloer
