/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Proofs.Reidemeister
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Proofs.ShownStep
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.Proofs.MarkStep

/-!
# The maps of the steps of a movie of tangles

Every step of a movie of tangles has an assigned map.  An assigned map is a morphism of the
complexes of the marked diagrams, of the degrees of the closed cobordism of the step, and tensored
with the identity of the outside it has the class of this cobordism.

## Main results

* `FurtherTheorems.TangleCobordism.stepsHaveMaps`.
-/

namespace FurtherTheorems.TangleCobordism

/-- **The maps assigned to a step** exist, and they are maps of the closed cobordism of the step. -/
theorem stepsHaveMaps {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} (hn : 0 < n)
    (F : TangleMovie.Frame ε) : StepsHaveMaps hn F := by
  intro G H I c d c' d' he he' κ R S r t E hs hE
  rcases κ with _ | κ
  · exact areMapsOf_none hn hs hE
  · by_cases hκ : κ = .reidemeister
    · subst hκ
      exact areMapsOf_of_isReidemeisterStep hn hs hE
    · exact areMapsOf_of_shows hn hs hκ hE

end FurtherTheorems.TangleCobordism
