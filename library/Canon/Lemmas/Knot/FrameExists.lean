/-
Every oriented code of a link diagram is shown by a frame.
-/
import Canon.Knot.Movie
import Canon.Lemmas.Diagram.PolygonRoundingIsotopy
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.Diagram.Realization.Main

/-!
# Frames of oriented codes

Every oriented code of a link diagram is drawn by a link in general position, so it is shown by a
frame of a movie.

## Main results

* `Knot.nonempty_frame`: every oriented code has a frame.
-/

open Diagram PD

namespace Diagram.PD.IsMarking

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- Two orientations of a placed code differ by the reversal of some components. -/
theorem exists_out_eq (h : P.IsMarking o D comp par) (o' : P.Orientation) :
    ∃ ε : Fin k → Bool, ∀ d, o'.out d = (o.out d != ε (comp d)) := by
  classical
  have key : ∀ d d', comp d = comp d' → (o'.out d != o.out d) = (o'.out d' != o.out d') := by
    intro d d' hd
    have hle : StateCircles.circleSetoid P.edge P.opp ≤ Setoid.ker fun d => o'.out d != o.out d :=
      StateCircles.circleSetoid_le
        (fun x => by
          change (o'.out x != o.out x) = (o'.out (P.edge x) != o.out (P.edge x))
          rw [o.out_edge, o'.out_edge]
          cases o.out x <;> cases o'.out x <;> rfl)
        fun x => by
          change (o'.out x != o.out x) = (o'.out (P.opp x) != o.out (P.opp x))
          rw [o.out_opp, o'.out_opp]
          cases o.out x <;> cases o'.out x <;> rfl
    exact hle (h.rel_of_comp_eq hd)
  refine ⟨fun i => decide (∃ d, comp d = i ∧ (o'.out d != o.out d) = true), fun d => ?_⟩
  have hd : decide (∃ d', comp d' = comp d ∧ (o'.out d' != o.out d') = true) =
      (o'.out d != o.out d) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact ⟨fun ⟨d', h', hd'⟩ => (key d' d h') ▸ hd', fun h' => ⟨d, rfl, h'⟩⟩
  refine Eq.trans ?_ (congrArg (o.out d != ·) hd.symm)
  cases o.out d <;> cases o'.out d <;> rfl

end Diagram.PD.IsMarking

namespace Knot

/-- **Every oriented code of a link diagram is shown by a frame**: it is the code of the diagram of
a link in general position. -/
theorem nonempty_frame (X : Σ P : PD, P.Orientation) : Nonempty (Frame X) := by
  obtain ⟨P, o'⟩ := X
  obtain ⟨k, m, v, hv⟩ := P.isPlanar.exists_isDiagramOfPolygons
  obtain ⟨o, L, ⟨D, ⟨comp, par, hm⟩, hD⟩, -⟩ := hv.exists_isDiagramOf_ambientIsotopic
  obtain ⟨ε, hε⟩ := hm.exists_out_eq o'
  obtain ⟨L', -, hL'⟩ := hD.reorient ε
  have hm' := hm.reorient ε hε
  exact ⟨{ n := k
           link := L'
           diagram := D.reorient ε
           isProjectionOf := hL'
           comp := comp
           par := _
           isMarking := hm'
           loop := (Finite.equivFinOfCardEq hm'.2.2.2.2.2.2.symm).symm }⟩

end Knot
