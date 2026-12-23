/-
Discs carried by holomorphic partial homeomorphisms.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# Carried discs

A partial homeomorphism that is holomorphic in both directions carries embedded discs to such discs.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.isDisc_comp`: the carried disc.
-/

open Set FloerAnalysis
open scoped Manifold ContDiff Topology

namespace FloerTheory.BorderedUniqueness.Lower

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- A disc in the source of a partial homeomorphism that is holomorphic in both directions is
carried to a disc. -/
theorem isDisc_comp {χ : ℂ → X} {O : Set ℂ} (hχ : BP.IsDisc χ O) {e : OpenPartialHomeomorph X Y}
    (he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source)
    (he' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target) (hsub : MapsTo χ O e.source) :
    BP.IsDisc (e ∘ χ) O := by
  have hsm := StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn e.open_source he
  refine ⟨hχ.isOpen, hsm.comp hχ.contMDiffOn hsub,
    fun z hz w hw h => hχ.injOn hz hw (e.injOn (hsub hz) (hsub hw) h), fun z hz => ?_⟩
  refine BP.det_mfderiv_comp_pos (hχ.mdifferentiableAt hz)
    ((hsm.contMDiffAt (e.open_source.mem_nhds (hsub hz))).mdifferentiableAt (by simp))
    (hχ.det_pos z hz) (BP.det_mfderiv_pos_of_complex
      (he.mdifferentiableAt (e.open_source.mem_nhds (hsub hz))) ?_)
  exact (show e.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) from ⟨he, he'⟩).mfderiv_injective (hsub hz)

end FloerTheory.BorderedUniqueness.Lower
