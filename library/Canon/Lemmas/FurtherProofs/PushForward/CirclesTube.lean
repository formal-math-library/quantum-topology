/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.StablePush

/-!
# The tubes around the units of the circles

## Main results

* `FurtherProofs.PushForward.exists_circlesTube`: the exponential of a small ball of the Lie
  algebra is an open embedding on any number of circles.
-/

open Topology
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

open KTheory KTheory.ConjugationTwisting

variable {n : Type} [Fintype n] [DecidableEq n] (G : Subgroup (Matrix.unitaryGroup n ℂ))
  [CompactSpace G]

/-- One radius gives tubes around the units of any number of circles. -/
theorem exists_circlesTube (d : ℕ) : ∃ ε : ℝ, 0 < ε ∧ IsOpenEmbedding (unitTube G d ε).1 ∧
    ∀ k, IsOpenEmbedding (circlesTube G d ε k).1 := by
  obtain ⟨ε, hε, hinj⟩ := exists_injOn_expGroup_ball (G := G)
  obtain ⟨j, hj, hjq, -⟩ := exists_expEmbedding_of_injOn (d := d) hε hinj
  have he : IsOpenEmbedding (unitTube G d ε).1 := by
    have h := hj.comp (Homeomorph.uniqueProd (FixedPoint G) (ThomSpace G d)).symm.isOpenEmbedding
    have h2 : ⇑j.1 ∘ ⇑(Homeomorph.uniqueProd (FixedPoint G) (ThomSpace G d)).symm =
        (unitTube G d ε).1 := funext fun v => hjq (default, v)
    rwa [h2] at h
  refine ⟨ε, hε, he, fun k => ?_⟩
  have hk : IsOpenEmbedding (Pi.map fun _ : Fin k => (unitTube G d ε).1) :=
    .of_isEmbedding_isOpenMap (.piMap fun _ => he.isEmbedding)
      (.piMap (fun _ => he.isOpenMap) (Set.toFinite _))
  exact hk

end FurtherProofs.PushForward
