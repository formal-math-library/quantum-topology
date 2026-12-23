/-
Elementary cobordisms beside a link that stays still.
-/
import Canon.Lemmas.Knot.Beside.Move
import Canon.Lemmas.Knot.Beside.Step

/-!
# An event beside a link

An elementary cobordism of a step takes place over a bounded part of the plane.  A frame
translated far enough away along the first axis stands still beside it, and the union is the
elementary cobordism of the step with the code of that frame beside it.

## Main results

* `FurtherTheory.MovieEvents.exists_isRealizedBy_beside_move`.
-/

open scoped Manifold ContDiff
open Set Diagram

noncomputable section

namespace FurtherTheory.MovieEvents

open Knot

variable {X Y P W W' : Σ Q : PD, Q.Orientation}

/-- An elementary cobordism of a step, with a translate of any frame standing still beside it, is
the elementary cobordism of the step beside the code of that frame. -/
theorem exists_isRealizedBy_beside_move {s : MovieStep X Y} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} (hs : s.IsRealizedBy F G E) (u : CodeUnion X P W)
    (u' : CodeUnion Y P W') (Z : Frame P) :
    ∃ (F' : Frame W) (G' : Frame W') (E' : LinkCobordism F'.link G'.link),
      F'.n = F.n + Z.n ∧ G'.n = G.n + Z.n ∧ (s.beside u u').IsRealizedBy F' G' E' := by
  obtain ⟨A, hA, hbeside⟩ := hs.exists_beside
  obtain ⟨B, hB, hEB⟩ := E.exists_isCompact_vertProj
  obtain ⟨K, hK⟩ := isBounded_iff_forall_norm_le.1 (hA.union hB).isBounded
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1
    (Z.link.isCompact_carrier.image contDiff_vertProj.continuous).isBounded
  set R : ℝ := |K| + |M| + 1 with hR
  set v : EuclideanSpace ℝ (Fin 3) := !₂[R, 0, 0] with hv
  have hfar : ∀ j t, (Z.move 0 v).diagram j t ∉ A ∪ B := by
    intro j t hmem
    have h1 : ‖(Z.move 0 v).diagram j t‖ ≤ K := hK _ hmem
    have h2 : ‖Z.diagram j t‖ ≤ M :=
      hM _ ⟨Z.link j t, mem_iUnion.2 ⟨j, t, rfl⟩, (Z.isProjectionOf.1 j t).symm⟩
    have e : (Z.move 0 v).diagram j t 0 = Z.diagram j t 0 + R := by
      simp [hv, PlaneDiagram.moved, planeRot, vertProj]
    have h3 : |(Z.move 0 v).diagram j t 0| ≤ ‖(Z.move 0 v).diagram j t‖ := by
      simpa using PiLp.norm_apply_le ((Z.move 0 v).diagram j t) 0
    have h4 : |Z.diagram j t 0| ≤ ‖Z.diagram j t‖ := by
      simpa using PiLp.norm_apply_le (Z.diagram j t) 0
    rw [e] at h3
    have := abs_le.1 (h3.trans h1)
    have := abs_le.1 (h4.trans h2)
    linarith [le_abs_self K, le_abs_self M]
  have hsep : ∀ p ∈ E.carrier, ∀ j t, vertProj p.1 ≠ (Z.move 0 v).diagram j t :=
    fun p hp j t e => hfar j t (Or.inr (e ▸ hEB p hp))
  have hE : E.AvoidsLink (Z.move 0 v).link := by
    intro p hp hmem
    obtain ⟨j, t, e⟩ := mem_iUnion.1 hmem
    exact hsep p hp j t (by rw [← e, (Z.move 0 v).isProjectionOf.1])
  obtain ⟨ε, hε, hbot⟩ := E.bottom'
  obtain ⟨ε', hε', htop⟩ := E.top'
  have hF : F.diagram.Apart (Z.move 0 v).diagram := fun i j a b e =>
    hsep (F.link i a, 0) (((hbot 0 hε).1 _).2 (mem_iUnion.2 ⟨i, a, rfl⟩)) j b
      (by rw [← e, F.isProjectionOf.1])
  have hG : G.diagram.Apart (Z.move 0 v).diagram := fun i j a b e =>
    hsep (G.link i a, 1) (((htop 1 (by linarith)).1 _).2 (mem_iUnion.2 ⟨i, a, rfl⟩)) j b
      (by rw [← e, G.isProjectionOf.1])
  exact ⟨F.beside u (Z.move 0 v) hF, G.beside u' (Z.move 0 v) hG, E.beside _ hE, rfl, rfl,
    hbeside u u' _ hF hG hE hsep fun j t h => hfar j t (Or.inl h)⟩

end FurtherTheory.MovieEvents
