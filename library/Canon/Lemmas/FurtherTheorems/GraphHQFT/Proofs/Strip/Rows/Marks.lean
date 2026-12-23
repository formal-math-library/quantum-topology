/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Lines

/-!
# Both marks occur in every strip

A row of triangles leads from the edge through the middle of a coupon to that through the middle of
an arc.  These edges have no vertex in common, so the row turns to both sides.
-/

namespace FurtherTheory.GraphHQFT.PlexusPresentation

open RibbonGraph RibbonGraphB

universe v'

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} (Q : PlexusPresentation P)
  (l : P.graph.Leg)

/-- **Both marks occur in every strip.** -/
theorem exists_mark_eq (b : Bool) : ∃ i, Q.mark l i = b := by
  by_contra! h
  have key : ∀ i : Fin (Q.number l + 1), Q.lineVertex l i b = Q.lineVertex l 0 b := fun i => by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hb : b = !Q.mark l i := Bool.eq_not.2 (h i).symm
      rw [← ih, hb, Q.lineVertex_succ_not]
  have h := Q.vertex_lastLine l false b true
  rw [lastLine, cond_false, key, show (0 : Fin (Q.number l + 1)) = Q.lastLine l true from rfl,
    Q.vertex_lastLine l true b true] at h
  have h' := injOn_strip (l.tip, true) (x₁ := (level true, outward b))
    ⟨level_mem true, outward_mem b⟩ (x₂ := (level false, outward b))
    ⟨level_mem false, outward_mem b⟩ h
  simp [level] at h'

end FurtherTheory.GraphHQFT.PlexusPresentation
