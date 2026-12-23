/-
Every multi-diagram on a marked surface is one of the surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.PulledData

/-!
# Pulled back multi-diagrams

An orientation preserving diffeomorphism from a surface `S` to that of a multi-diagram makes the
latter a marked surface of `S`.  The circles and basepoints, carried back to `S`, are a
multi-diagram there, and with the complex structure of the marked surface it is the given one.

## Main definitions

* `FurtherProofs.FloerNaturality.pulledMulti M ψ hψ`: the multi-diagram on `S`.

## Main results

* `FurtherProofs.FloerNaturality.markedMulti_pulledMulti`: on the marked surface it is `M`.
-/

open scoped Manifold ContDiff
open Set Function FloerAnalysis FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} (M : MultiDiagram N) {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] (ψ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface)
  (hψ : IsOrientationPreservingOn ψ univ)

/-- The multi-diagram `M`, carried back to the surface `S`. -/
abbrev pulledMulti : MultiDiagram N :=
  imageDiagram M ψ.symm (MOV.isOrientationPreservingOn_symm hψ)

/-- **A multi-diagram carried back** is the given one on the marked surface. -/
theorem markedMulti_pulledMulti :
    markedMulti (pulledMulti M ψ hψ) ⟨M.Surface, ψ, hψ⟩ = M := by
  have hc : (fun i k => ψ ∘ ψ.symm ∘ M.curve i k) = M.curve :=
    funext₂ fun i k => funext fun t => ψ.apply_symm_apply _
  have hw : ψ ∘ ψ.symm ∘ M.w = M.w := funext fun k => ψ.apply_symm_apply _
  cases M
  unfold markedMulti imageDiagram
  congr

end FurtherProofs.FloerNaturality
