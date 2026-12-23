/-
Two wordings of the notion of a set exhausted by balls.
-/
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.Basic
import Canon.Published2.BallExhaustion

/-!
# Sets exhausted by balls

The two notions of a set exhausted by balls say the same.
-/

namespace Published2.Links.BallExhaustion

/-- The two notions of a set exhausted by balls are equivalent. -/
theorem isBallExhausted_iff {X : Type*} [TopologicalSpace X] {n : ℕ} {U : Set X} :
    Canon.IsBallExhausted n U ↔ Published2.BallExhaustion.IsExhaustedByBalls n U :=
  forall₃_congr fun _ _ _ => exists_congr fun _ => and_congr_right fun _ => and_comm

end Published2.Links.BallExhaustion
