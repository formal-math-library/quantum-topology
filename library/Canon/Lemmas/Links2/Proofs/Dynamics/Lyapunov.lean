import Canon.Other.Proofs.Lemmas.Topology.Flow.Attractor
import Canon.Published2.Dynamics.GradientLike
import Canon.Published2.Dynamics.Stability

/-!
# Functions that decrease along the orbits of a flow, and stable points

The proofs about attractors ask of a function that, from each point that is not a rest point of the
flow, it is smaller at every later time.  A continuous function has this property exactly when it is
a strict Lyapunov function.  Their stable points are the Lyapunov stable ones.

## Main results

* `Published2.Links.Dynamics.restPoints_eq`: the rest points of the two definitions agree.
* `Published2.Links.Dynamics.isStrictLyapunov_iff`: the strict Lyapunov functions are the continuous
  functions `f` with `Canon.FlowAttractor.IsStrictlyDecreasing φ f`.
* `Published2.Links.Dynamics.isStable_iff`: stable points are Lyapunov stable points.
-/

namespace Published2.Links.Dynamics

variable {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X)

/-- The rest points of the proofs are those of `Published2.Dynamics.restPoints`. -/
theorem restPoints_eq : Canon.FlowAttractor.restPoints φ = Published2.Dynamics.restPoints φ :=
  rfl

/-- For every flow on a topological space, a strict Lyapunov function is the same as a continuous
function that decreases strictly, in the sense of `Canon.FlowAttractor.IsStrictlyDecreasing`, along
the orbits that are not rest points. -/
theorem isStrictLyapunov_iff {f : X → ℝ} :
    Published2.Dynamics.IsStrictLyapunov φ f ↔
      Continuous f ∧ Canon.FlowAttractor.IsStrictlyDecreasing φ f := by
  refine ⟨fun h => ⟨h.continuous, fun x hx t ht => ?_⟩, fun ⟨hf, h⟩ => ⟨hf, fun x hx s t hst => ?_⟩⟩
  · simpa only [φ.map_zero_apply] using h.strictAnti x hx ht
  · have hs : φ s x ∉ Canon.FlowAttractor.restPoints φ := fun hs => hx fun r => by
      have hxs : φ s x = x := by
        rw [← hs (-s), ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
      exact hxs ▸ hs r
    have := h _ hs _ (sub_pos.2 hst)
    rwa [← φ.map_add, sub_add_cancel] at this

/-- For every flow on a topological space, the stable points of the proofs are the Lyapunov stable
points of `Published2.Dynamics.IsLyapunovStable`. -/
theorem isStable_iff {p : X} :
    Canon.FlowAttractor.IsStable φ p ↔ Published2.Dynamics.IsLyapunovStable φ p :=
  forall₂_congr fun _ _ => exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h => ⟨fun x hx => by simpa only [φ.map_zero_apply] using h x hx 0 le_rfl, h⟩, And.right⟩

end Published2.Links.Dynamics
