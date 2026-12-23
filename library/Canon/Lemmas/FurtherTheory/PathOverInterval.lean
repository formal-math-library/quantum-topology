/-
Lemmas only: the discs of a path of structures depend on the path over the unit interval.
-/
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive

/-!
# Discs of a path of structures

The holomorphic discs of a path of almost complex structures, with and without parametrisation,
depend on the path over `[0, 1]` only.

## Main results

* `FurtherTheory.moduliSpace_congr`, `FurtherTheory.unparametrizedModuli_congr`.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer

noncomputable section

namespace FurtherTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J J' : ℝ → ∀ p : X, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p}

/-- The discs of a path depend on the path over `[0, 1]` only. -/
theorem moduliSpace_congr (h : EqOn J J' (Icc 0 1)) (Tα Tβ : Set X) (x y : X)
    (φ : WhitneyClass Tα Tβ x y) :
    moduliSpace 𝓘(ℝ, E) J Tα Tβ x y φ = moduliSpace 𝓘(ℝ, E) J' Tα Tβ x y φ := by
  suffices H : ∀ {K K' : ℝ → ∀ p : X, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p},
      EqOn K K' (Icc 0 1) →
        moduliSpace 𝓘(ℝ, E) K Tα Tβ x y φ ⊆ moduliSpace 𝓘(ℝ, E) K' Tα Tβ x y φ from
    (H h).antisymm (H h.symm)
  intro K K' hK u ⟨hac, hW, hφ, hsm, heq⟩
  refine ⟨⟨fun s hs => hK hs ▸ hac.1 s hs, hac.2.congr fun a ha => ?_⟩, hW, hφ, hsm,
    fun z hz => ?_⟩
  · show _ = (⟨a.2.1, K a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)
    rw [hK ha.1]
  · rw [← hK (MultiplicityPositive.stripCoordinate_mem_Icc hz)]
    exact heq z hz

/-- The discs of a path modulo translation depend on the path over `[0, 1]` only. -/
theorem unparametrizedModuli_congr (h : EqOn J J' (Icc 0 1)) (Tα Tβ : Set X) (x y : X)
    (φ : WhitneyClass Tα Tβ x y) :
    unparametrizedModuli 𝓘(ℝ, E) J Tα Tβ x y φ =
      unparametrizedModuli 𝓘(ℝ, E) J' Tα Tβ x y φ := by
  unfold unparametrizedModuli
  rw [moduliSpace_congr h]

end FurtherTheory

end
