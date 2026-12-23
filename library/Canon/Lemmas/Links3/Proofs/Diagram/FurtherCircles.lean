import Canon.Bridge.Proofs.Diagram.Code
import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Diagram.Resolve
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.AddCircle

/-!
# Several further circles in the two codes of link diagrams

`Canon.LinkDiagram.addCircles D k` is the oriented code `D` with `k` further circles that meet
nothing.  It is the official code with a circle added `k` times, whichever way the two kinds of code
are translated.

## Main results

* `Published3.Links.LinkDiagram.ofUnoriented_addCircles`: planar codes read as official ones.
* `Published3.Links.LinkDiagram.exists_toLinkDiagram_addLoop`: official codes with directions read
  as oriented codes.
-/

namespace Published3.Links.LinkDiagram

open Diagram.PD

/-- **Further circles**: the code with `k` further circles is planar together with the code, and as
an official code it is the code with a disjoint circle added `k` times. -/
theorem ofUnoriented_addCircles (D : Canon.LinkDiagram) (k : ℕ) :
    ((D.addCircles k).IsPlanar ↔ D.IsPlanar) ∧ ∀ h h',
      ofUnoriented (D.addCircles k).toUnorientedDiagram h' =
        addLoop^[k] (ofUnoriented D.toUnorientedDiagram h) := by
  induction k with
  | zero => exact ⟨Iff.rfl, fun _ _ => rfl⟩
  | succ k ih =>
    refine ⟨ih.1, fun h h' => ?_⟩
    rw [Function.iterate_succ_apply', ← ih.2 h h']
    rfl

/-- **Further circles with directions**: the official code with a disjoint circle added `k` times
has directions with which it is read as the oriented code with `k` further circles. -/
theorem exists_toLinkDiagram_addLoop (P : Diagram.PD) (o : P.Orientation) (k : ℕ) :
    ∃ o' : (addLoop^[k] P).Orientation,
      (addLoop^[k] P).toLinkDiagram o' = (P.toLinkDiagram o).addCircles k := by
  induction k with
  | zero => exact ⟨o, rfl⟩
  | succ k ih =>
    obtain ⟨o', h⟩ := ih
    rw [Function.iterate_succ_apply']
    exact ⟨⟨o'.out, o'.out_edge, o'.out_opp, fun _ => true⟩,
      congrArg Canon.LinkDiagram.addCircle h⟩

end Published3.Links.LinkDiagram
