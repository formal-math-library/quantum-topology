import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Basic
import Canon.Published2.MarkedSurface.BoundsDisc

/-!
# Curves of a diagram that bound discs

In the proofs a component of a curve diagram may bound an embedded disc with a given number of
marked points, and it is a trivial loop when it is a loop and this number is at most one.  The
official notions are those of the set of points of the component, for every diagram and every
component.

## Main results

* `Published2.Links.MarkedSurface.boundsDisc_iff`: components that bound a disc.
* `Published2.Links.MarkedSurface.isTrivialLoop_iff`: trivial loops and loops around one marked
  point.
-/

open Set

namespace Published2.Links.MarkedSurface

variable {S : Canon.MarkedSurface} (D : Canon.MarkedSurface.CurveDiagram S) (i : Fin D.numCurves)

/-- **A component bounds a disc** with `k` marked points in the sense of the proofs if and only if
the set of its points does so officially. -/
theorem boundsDisc_iff (k : ℕ) : D.BoundsDisc i k ↔
    Published2.MarkedSurface.BoundsDisc (S.marked : Set S.carrier) k (D.component i) := by
  refine exists_congr fun f => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [inter_comm, ← (S.marked.finite_toSet.inter_of_left _).cast_ncard_eq, Nat.cast_inj]

/-- **A component is a trivial loop** in the sense of the proofs if and only if the set of its
points is a trivial loop or a puncture loop officially. -/
theorem isTrivialLoop_iff : D.IsTrivialLoop i ↔
    Published2.MarkedSurface.IsTrivialOrPunctureLoop (S.marked : Set S.carrier)
      (D.component i) := by
  rw [Canon.MarkedSurface.CurveDiagram.IsTrivialLoop, boundsDisc_iff, boundsDisc_iff]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact D.isTransverse.notMem_marked (by rw [h]; trivial)
  · by_contra hi
    have hi := Bool.eq_true_of_not_eq_false hi
    exact h.notMem_of_mem_left ⟨_, by
      rw [hi]; exact Canon.MarkedSurface.endParam_mem_paramDomain false, rfl⟩
      (D.isTransverse.end_mem_marked hi false)

end Published2.Links.MarkedSurface
