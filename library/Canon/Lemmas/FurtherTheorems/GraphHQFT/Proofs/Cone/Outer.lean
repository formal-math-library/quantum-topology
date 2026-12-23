/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Cover
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Degree

/-!
# The ends of the collar of the disc of the triangles at a vertex

## Main results

* `FurtherTheorems.GraphHQFT.Region.Star.outer_side`, `outer_barycenter`: the middles of the new copies
  of edges and triangles.
* `FurtherTheorems.GraphHQFT.Region.Star.edgeCentre_old_side`: the middles of the edges at the old
  vertex.
-/

open Function Set DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT FieldTheoryResults.DeltaSurface
  FieldTheoryResults.RimSystem
open FieldTheoryResults.Orbifold (freshPosition oldPosition)

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region.Star

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {w : P.around.W} {l : Fin 3}
  {ι α β : Type} (K : P.Star w l ι α β) [Fintype ι] {n : ℕ} {e : Fin n ≃ P.Index}
  {positive : Fin n → Bool} {mate : Fin n × Fin 3 → Fin n × Fin 3}
  (h : IsClosedPattern (fun i => P.rimFace (e i)) positive mate)
  {sgn : ι → Bool} (hs : ∀ i j, sgn (K.across h i j) = !sgn i) (after : Bool)

theorem succAbove_oldPosition : ∀ (after : Bool) (l : Fin 3) (j : Fin 2),
    (oldPosition after l).succAbove l = freshPosition after l ∧
      (oldPosition after l).succAbove (l.succAbove j) = sidePosition l j ∧
        ((l.succAbove j).succAbove 0 = l ∧ (l.succAbove j).succAbove 1 = l.succAbove j.rev ∨
          (l.succAbove j).succAbove 1 = l ∧ (l.succAbove j).succAbove 0 = l.succAbove j.rev) := by
  decide

/-- The new copy of a triangle. -/
theorem cell_map_old (i : ι) (q : stdSimplex ℝ (Fin 3)) :
    (K.collar h hs after).cell (K.tet h hs after i)
        (stdSimplex.map (oldPosition after l).succAbove q) =
      (K.pattern h hs).outer (K.discTri i q) := by
  refine Subtype.ext ((K.cell_tet h hs after i _).trans (Prod.ext ?_ ?_))
  · refine congrArg (K.discTri i) ?_
    rw [stdSimplex.map_comp_apply, show l.predAbove ∘ (oldPosition after l).succAbove = id from
      funext (FieldTheoryResults.Orbifold.position_spec after l).2.2.2.2.1, stdSimplex.map_id_apply]
  · refine Eq.trans ?_ (K.moved_discTri h hs i q).symm
    rw [← (succAbove_oldPosition after l 0).1]
    exact stdSimplex.map_succAbove_apply _ q l

theorem outer_barycenter (i : ι) : (K.pattern h hs).outer (K.discTri i stdSimplex.barycenter) =
    K.newFace h hs after (.inr i) :=
  (K.cell_map_old h hs after i _).symm

theorem outer_side [Nonempty ι] (i : ι) (j : Fin 2) :
    (K.pattern h hs).outer (K.discTri i (sideMiddlePoint (l.succAbove j))) =
      K.newEdge h hs after (some (K.edge i j)) := by
  obtain ⟨h₁, -, h₃⟩ := succAbove_oldPosition after l j
  have h₂ := (succAbove_oldPosition after l j.rev).2.1
  rw [← cell_map_old _ h hs after, ← edgeCentre_fresh_side, sideMiddlePoint_eq_edgeMiddle,
    map_edgeMiddle]
  rcases h₃ with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · rw [e₁, e₂, h₁, h₂]
    rfl
  · rw [e₁, e₂, h₁, h₂, edgeCentre_comm _ _ ((sidePosition_spec after l).2.2.1 _).1.symm]
    rfl

theorem edgeCentre_old_side (i : ι) (j : Fin 2) :
    (K.collar h hs after).edgeCentre (K.tet h hs after i) (oldPosition after l)
      (sidePosition l j.rev) =
        (K.pattern h hs).inner (K.discTri i (sideMiddlePoint (l.succAbove j))) := by
  obtain ⟨-, hne, hside, -⟩ := sidePosition_spec after l
  refine Subtype.ext ((K.cell_tet h hs after i _).trans (Prod.ext ?_ ?_))
  · exact congrArg (K.discTri i) (map_edgeMiddle_old_side l after j)
  · exact (edgeMiddle_apply (hside _).2.symm _).trans
      (if_neg (not_or.2 ⟨hne.symm, (hside _).1.symm⟩))

end FurtherTheorems.GraphHQFT.Region.Star

end
