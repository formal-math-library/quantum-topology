/-
Diagrams of links read on another surface.
-/
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.Relocation
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.LINK.DiagramOf
import Canon.Lemmas.FloerAnalysis.LINK.Pushforward

/-!
# Diagrams of links read on another surface

The image of a diagram of a link under an orientation preserving diffeomorphism of surfaces, which
need not be holomorphic, is a diagram of the same link.

## Main results

* `FurtherNotions.KnotFloer.isDiagramOfLink_pushforward`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

open FloerAnalysis

/-- **The image of a diagram of a link is a diagram of that link.** -/
theorem isDiagramOfLink_pushforward {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {l r : ℕ} {comp : Fin l → Fin r} {P : Link.LinkPointed l}
    {L : Knot.Link (𝓡 3) M r} (hP : P.IsDiagramOfLink o L comp) {T : Type} [TopologicalSpace T]
    [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T]
    (h : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) (hh : IsOrientationPreservingOn h univ) :
    (P.pushforward h hh).IsDiagramOfLink o L comp := by
  obtain ⟨H₁, H₂, ι, hc, hL, hwz⟩ := hP
  have hι : ∀ {α : Type} (c : α → P.D.Surface), (ι ∘ h.symm) ∘ h ∘ c = ι ∘ c := fun c =>
    funext fun u => congrArg ι (h.symm_apply_apply (c u))
  refine ⟨H₁, H₂, ι ∘ h.symm, ?_, ?_, fun i => ?_⟩
  · simp only [hι]
    exact { hc with
      complexStructure := FloerTheory.GradingDefect.isSurfaceComplexStructure_comp_diffeomorph h.symm
        (BP.det_mfderiv_symm_pos h fun x => hh x (mem_univ x)) hc.complexStructure }
  · simp only [hι]
    exact hL
  · simpa using hwz i

end FurtherNotions.KnotFloer
