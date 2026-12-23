import Canon.FloerAnalysis.Continuation
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Generic paths under conjugation

The conjugate path `s ↦ -F_* J_{1-s}` of a generic path of a diagram is a generic path of the
conjugate diagram: it lies in the conjugate of the neighbourhood of the complex structure, and
the reflection of the strip carries its moduli spaces and their linearised equations to those of
the path.  Since genericity sees a path over `0 ≤ s ≤ 1` only, the same holds for every nearly
symmetric path that is conjugate to a generic one there.
-/

open scoped Manifold ContDiff

open Set HeegaardFloer

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.GenericPaths

open _root_.FloerAnalysis

section Model

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {J J' : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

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

end FurtherProofs.DInvariant.FloerAnalysis.GenericPaths

end
