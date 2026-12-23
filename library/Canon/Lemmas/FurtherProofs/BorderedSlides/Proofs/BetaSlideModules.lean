/-
The modules under slides of β-circles.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.PantsSite
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSlides

/-!
# Slides of β-circles and the modules

A slide of a β-circle is read in a small site of a nice diagram inside the pants of the slide.
There it keeps the type A module, and hence it does so for every provincially admissible diagram.

## Main results

* `FurtherProofs.BorderedSlides.haveNearModule_of_isBetaSlide`: the slides of β-circles.
-/

open BorderedFloer FloerTheory.BorderedMoves
open FurtherProofs.BorderedInvariance FurtherProofs.BorderedGlue

namespace FurtherProofs.BorderedSlides

variable {k : ℕ} [NeZero k] {Z : PointedMatchedCircle k} {S T : AnalyticBorderedDiagram Z}
  {C : AnalyticBorderedDiagram Z.reverse} [NeZero C.genus]

/-- **Slides of β-circles** keep the module near the puncture. -/
theorem haveNearModule_of_isBetaSlide (hC : C.IsAdmissible) (hS : S.IsProvinciallyAdmissible)
    (hT : T.IsProvinciallyAdmissible) (h : IsBetaSlide S T) : HaveNearModule S T := by
  obtain ⟨s, hs, i, j, p, ψ, O, hp, m, ha, hc, N, hN, A, σ, hA⟩ := exists_slidePants h
  obtain ⟨γ, n, w, ρ, φ, hφ, hb, hpoly, G, t, e, hhalf, hsite, ht, he, hreg⟩ :=
    hp.exists_site C (NeZero.pos k)
  have hS' := isProvinciallyAdmissible_shrinkTo hs hS
  obtain ⟨M, hM, -⟩ := haveNearModule_self hC hS
  have h₁ : HaveNearModule S (shrinkTo S hs) :=
    ⟨M, hM, hM.of_match (surfaceMatchOfSelf (A := (AlphaCurves.self S).shrink hs.1 hs.2)
      (B := (BetaCurves.self S).shrink hs.2) hs S.transverse)
      ⟨Equiv.refl _, fun _ => Set.image_id _⟩ ⟨Equiv.refl _, fun _ => Set.image_id _⟩
      fun _ => Set.image_id _⟩
  exact h₁.trans hS' (hp.haveNearModule hC hφ hb hpoly hhalf hsite ht he hreg hS' hT ha hc hN hA)

end FurtherProofs.BorderedSlides
