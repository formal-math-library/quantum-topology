/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Proofs.ClosedStep
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedSteps.Marked
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedSteps.Proofs.Isotopy
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Proofs.Circle
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Proofs.Saddle

/-!
# The maps of isotopies, births, deaths and saddles of tangles

Two consecutive frames of a movie of tangles are closed by the mirror image of the first frame of
the movie.  Their marks are matched as the step between them matches those of the tangles.  If the
step is an isotopy of the plane, a birth, a death or a saddle, then so is the closed step, and it
makes this matching.

## Main results

* `FurtherTheorems.TangleCobordism.areMapsOf_of_shows`.
-/

open AlgebraicTopology (eulerCharacteristic)
open Set KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G H : Frame ε}
  {u v : Fin G.numArcs ≃ Fin F.numArcs} {u' v' : Fin H.numArcs ≃ Fin F.numArcs}
  {he : EndsAgree F.tangle G.tangle u v} {he' : EndsAgree F.tangle H.tangle u' v'} {k l : ℕ}
  {T₁ : TangleB k l} {S : TangleCobordism F.tangle T₁} {r t : ℝ}
  {E : Knot.LinkCobordism (closedFrame he).link (closedFrame he').link}

/-- The maps assigned to an isotopy of the plane, a birth, a death or a saddle are maps of the
closed part of the cobordism that shows it, which has the Euler characteristic of such a change. -/
theorem areMapsOf_of_shows (hn : 0 < n) {R : G.diagram.Mark → H.diagram.Mark → Prop}
    {κ : Knot.MoveKind} (hs : S.Shows G H κ R r t) (hκ' : κ ≠ .reidemeister)
    (hE : IsClosedPart F.tangle S.carrier r t E) :
    AreMapsOf hn he he' E {f | TangleMovie.IsAssignedMap R n (some κ) f} ∧
      eulerCharacteristic E.surface = stepEulerCharacteristic κ := by
  obtain ⟨hrt, h0, h1, h2⟩ := hs
  have hG := h0.self_of_nhds
  have hH := h1.self_of_nhds
  have hA := staysInBox S (hasRays F.isPlaced.1)
  have hM := isClosedMarks_closedDatum he
  have hM' := isClosedMarks_closedDatum he'
  cases κ
  case isotopy =>
    obtain ⟨hR, s, hs, h3, h4⟩ := exists_markedIsotopy hM hM' hE hrt h0 h1 h2
    exact (isClosedStep_of_isMadeBy hn hs hκ' h3 h4 fun h => by cases h).areMapsOf (hR := hR)
  case reidemeister => exact absurd rfl hκ'
  case birth =>
    obtain ⟨hR, p, ρ, s, hs, h3, h4, h5⟩ := exists_markedBirth hM hM' hE hA hG.1 hG.2.1 h2
    have h6 : s.IsRealizedBy (closedFrame he) (closedFrame he') E := by
      unfold Knot.MovieStep.IsRealizedBy
      rw [hs]
      exact isBirthStep_iff.2 ⟨_, _, h3⟩
    exact (isClosedStep_of_isMadeBy hn hs hκ' h6
      (h3.isMadeBy hs hM.loopMarks_pos hM'.loopMarks_pos h4 h5) fun h => by cases h).areMapsOf
        (hR := hR)
  case death =>
    obtain ⟨hR, p, ρ, s, hs, h3, h4, h5⟩ := exists_markedDeath hM hM' hE hA hH.1 hH.2.1 h2
    have h6 : s.IsRealizedBy (closedFrame he) (closedFrame he') E := by
      unfold Knot.MovieStep.IsRealizedBy
      rw [hs]
      exact isDeathStep_iff.2 ⟨_, _, h3⟩
    exact (isClosedStep_of_isMadeBy hn hs hκ' h6
      (h3.isMadeBy hs hM.loopMarks_pos hM'.loopMarks_pos h4 h5) fun h => by cases h).areMapsOf
        (hR := hR)
  case saddle =>
    obtain ⟨hR, e, s, hs, h3, h4⟩ := exists_markedSaddle hM hM' hE hA hG.1 hG.2.1 h2
    have h6 : s.IsRealizedBy (closedFrame he) (closedFrame he') E := by
      unfold Knot.MovieStep.IsRealizedBy
      rw [hs]
      exact isSaddleStep_iff.2 ⟨_, h3⟩
    exact (isClosedStep_of_isMadeBy hn hs hκ' h6
      (h3.isMadeBy hs hM.loopMarks_pos hM'.loopMarks_pos h4) fun _ => h3.exists_arcs h4).areMapsOf
        (hR := hR)

end FurtherTheorems.TangleCobordism
