import Canon.Kontsevich.LoopExpansion.Proofs.NullType.RelativeSymmetry
import Canon.Lemmas.Links2.Proofs.Jacobi.ReverseSites

/-!
# Reversing a single interval or circle

For the components of null type the proofs of the loop expansion keep one site of a Jacobi diagram,
an interval or a circle, and reverse it by `SkeinStructure.NullType.reverseKept`. This is the
official orientation-reversal map `Jacobi.SupportSpace.reversal` of a support with one component.

## Main results

* `Published2.Links.Jacobi.eq_reverseKept_iff`
-/

namespace Published2.Links.Jacobi

open _root_.Jacobi

/-- **Reversing the only site is the official reversal of a support with one component**, a circle
or an interval, for all combinations of Jacobi diagrams in which every component has a leg. -/
theorem eq_reverseKept_iff {R : Type} [CommRing R] {closed : Unit → Bool}
    (hc : skeletonKinds closed () = .interval ∨ skeletonKinds closed () = .circle)
    (x y : TangleSpace R (skeletonKinds closed)) :
    y = SkeinStructure.NullType.reverseKept R _ hc x ↔
      SupportSpace.ofTangle y = SupportSpace.reversal R closed () (SupportSpace.ofTangle x) := by
  refine (eq_reverseSites_iff R (r := fun _ => true)
    (fun _ => by rcases hc with h | h <;> rw [h] <;> nofun) (List.nodup_singleton ()) (by simp)
    x y).trans ?_
  simp

end Published2.Links.Jacobi
