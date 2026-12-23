/-
Paths of almost complex structures as families over the strip.
-/
import Canon.FloerAnalysis.Continuation

/-!
# Paths of almost complex structures as families over the strip

A family over the strip that does not depend on time is one of almost complex structures exactly
when its path is, and this depends on the path over `[0, 1]` only.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.GenericPaths

section Model

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {q : (Fin d → S) → X} {a b : Fin d → Set S}
  {J J' : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

omit [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Being a path of almost complex structures depends on the path over `[0, 1]` only. -/
theorem isAlmostComplexPath_congr (hJ : ∀ s ∈ Icc (0 : ℝ) 1, J s = J' s)
    (h : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J' :=
  ⟨fun s hs => hJ s hs ▸ h.1 s hs, h.2.congr fun a ha => by simp only [hJ a.1 ha.1]⟩

/-- A family that does not depend on `t` is one of almost complex structures exactly when the
path is. -/
theorem isAlmostComplexFamily_const_iff :
    IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) (fun s _ => J s) ↔
      IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J := by
  refine ⟨fun h => ⟨fun s hs => h.1 s hs 0, ?_⟩, fun h => ⟨fun s hs _ => h.1 s hs, ?_⟩⟩
  · exact h.2.comp (((contMDiff_fst.prodMk_space contMDiff_const).prodMk
      contMDiff_snd).contMDiffOn
        (f := fun c : ℝ × TangentBundle 𝓘(ℝ, Fin d → ℂ) X => ((c.1, (0 : ℝ)), c.2)))
      fun c hc => ⟨⟨hc.1, mem_univ _⟩, mem_univ _⟩
  · exact h.2.comp (((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd).contMDiffOn
        (f := fun c : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) X => (c.1.1, c.2)))
      fun c hc => ⟨hc.1.1, mem_univ _⟩

end Model

end FloerAnalysis.GenericPaths

end
