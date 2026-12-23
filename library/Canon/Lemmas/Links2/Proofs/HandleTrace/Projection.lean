/-
The quotient map onto the trace of a framed link, and its attaching map.
-/
import Canon.Lemmas.Kirby.Trace
import Canon.Published2.HandleTrace.Projection

/-!
# The projection and the attaching map of a trace

The trace of a framed link is the 4-ball with 2-handles attached.  The proofs write the quotient map
onto it and extend the attaching map by a constant to the whole handles.  Both are the official
ones.

## Main results

* `Published2.Links.HandleTrace.mk_eq_proj`: the quotient map is the projection onto the trace.
* `Published2.Links.HandleTrace.attach_eq_attachingMap`: on the attaching regions the two attaching
  maps are equal.
-/

open Metric

namespace Published2.Links.HandleTrace

variable {m : ℕ}
  (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- **The projection onto the trace.** The quotient map from the ball and the handles onto the trace
is the official projection. -/
theorem mk_eq_proj : Kirby.Trace.mk t = Published2.HandleTrace.proj t :=
  funext fun x => by rcases x with x | x <;> rfl

/-- **The attaching map.** On the attaching regions `∂D² × D²` of the handles the attaching map of
the proofs is the official one. -/
theorem attach_eq_attachingMap (i : Fin m) (a : Circle) (b : closedBall (0 : ℂ) 1) :
    Kirby.Trace.attach t (i, ⟨a, mem_closedBall_zero_iff.2 a.norm_coe.le⟩, b) =
      Published2.HandleTrace.attachingMap t (i, a, b) :=
  Kirby.Trace.attach_of_norm_eq_one t a.norm_coe

/-- Outside the attaching regions the attaching map of the proofs is the centre of the ball. -/
theorem attach_eq_zero {q : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1}
    (h : ‖(q.2.1 : ℂ)‖ ≠ 1) :
    Kirby.Trace.attach t q = ⟨0, mem_closedBall_self zero_le_one⟩ := by
  simp [Kirby.Trace.attach, h]

end Published2.Links.HandleTrace
