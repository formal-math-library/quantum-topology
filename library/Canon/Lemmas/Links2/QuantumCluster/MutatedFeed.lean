import Canon.Cluster.FeedTransformation
import Canon.Cluster.SaturatedModularGroup
import Mathlib.Tactic.Linarith

/-!
# The mutation of a feed is unique

The feeds which are mutations of a feed in a direction `k`, with the identity bijection of the index
sets, are the one given by the mutation rule with absolute values.
-/

open Cluster

namespace Published2.QuantumCluster

universe u

/-- A mutation of a feed with the identity bijection is the elementary mutation. -/
theorem eq_mutation_of_isMutation {I : Type u} [Finite I] {f g : RationalFeed I} {k : I}
    (h : f.IsMutation g k (Equiv.refl I)) :
    g = RationalFeed.ClusterTransformation.mutation f k := by
  refine RationalFeed.ext (funext₂ fun a b => ?_) (funext h.1)
  simp only [RationalFeed.ClusterTransformation.mutation,
    RationalFeed.ClusterTransformation.mutationMatrix, Matrix.of_apply]
  split_ifs with hab
  · exact h.2.1 a b hab
  obtain ⟨ha, hb⟩ := not_or.1 hab
  rcases le_or_gt (f.ε a k * f.ε k b) 0 with hle | hlt
  · have h0 : |f.ε a k| * f.ε k b + f.ε a k * |f.ε k b| = 0 := by
      rcases abs_cases (f.ε a k) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases (f.ε k b) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1, h2] <;> nlinarith
    rw [h0, Int.zero_ediv, add_zero]
    exact h.2.2.1 a b ha hb hle
  · have h0 : |f.ε a k| * f.ε k b + f.ε a k * |f.ε k b| = 2 * (|f.ε a k| * f.ε k b) := by
      rcases abs_cases (f.ε a k) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases (f.ε k b) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1, h2] <;> nlinarith
    rw [h0, Int.mul_ediv_cancel_left _ two_ne_zero]
    exact h.2.2.2 a b ha hb hlt

end Published2.QuantumCluster
