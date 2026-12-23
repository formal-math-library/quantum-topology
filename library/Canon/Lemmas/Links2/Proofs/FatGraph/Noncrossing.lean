import Canon.Combinatorics.NoncrossingPartition
import Canon.Lemmas.Surface.FatGraph.Splitting.Noncrossing

/-!
# Partitions of the darts of a fat graph without crossings

The proofs split the vertices of a fat graph along partitions of the darts at the vertices, no two
classes of which cross. Number the `n` darts at a vertex by `0, …, n - 1` in the order of the
rotation, beginning with any of them. Then these are the partitions that give, at every vertex, a
noncrossing partition of `0, …, n - 1` in the official sense.

* `Published2.Links.FatGraph.isVertexPartition_iff`: the comparison.
-/

namespace Published2.Links.FatGraph

open Surface Surface.FatGraph

variable {G : Surface.FatGraph}

/-- The number of darts at the vertex of a dart is the least number of steps after which the
rotation returns to the dart. -/
theorem valence_eq_minimalPeriod (a : G.Dart) : G.valence a = Function.minimalPeriod G.σ a := by
  have h : ∀ n : ℕ, Function.IsPeriodicPt G.σ n a ↔ (G.σ ^ n) a = a := fun n => by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]
  refine le_antisymm (steps_le (Function.minimalPeriod_pos_of_mem_periodicPts
    ⟨_, valence_pos a, (h _).2 (pow_steps (SameVertex.refl G a))⟩)
      ((h _).1 (Function.isPeriodicPt_minimalPeriod _ _))) ?_
  exact Function.IsPeriodicPt.minimalPeriod_le (valence_pos a)
    ((h _).2 (pow_steps (SameVertex.refl G a)))

/-- **Partitions without crossings.** A relation between the darts of a fat graph is a partition of
the darts at each vertex without crossings, as the proofs understand it, exactly if it is an
equivalence relation, relates only darts at one vertex, and gives, for every dart `a`, a noncrossing
partition of the numbers `i` of the darts `σ ^ i a` at the vertex of `a`. -/
theorem isVertexPartition_iff {R : G.Dart → G.Dart → Prop} :
    G.IsVertexPartition R ↔ ∃ r : Setoid G.Dart, ⇑r = R ∧ (∀ a b, r a b → G.σ.SameCycle a b) ∧
      ∀ a, (r.comap fun i : Fin (Function.minimalPeriod G.σ a) =>
        (G.σ ^ (i : ℕ)) a).IsNoncrossing := by
  constructor
  · intro h
    refine ⟨⟨R, h.equivalence⟩, rfl, fun a b => h.sameVertex,
      fun a i j k l hij hjk hkl hik hjl => ?_⟩
    have hN : ∀ i : Fin (Function.minimalPeriod G.σ a), (i : ℕ) < G.valence a := fun i =>
      i.2.trans_eq (valence_eq_minimalPeriod a).symm
    exact h.noncrossing hik hjl ((btw_pow_iff (hN i) (hN j) (hN k)).2 (.inl ⟨hij, hjk⟩))
      ((btw_pow_iff (hN k) (hN l) (hN i)).2 (.inr (.inr ⟨hij.trans hjk, hkl⟩)))
  · rintro ⟨r, rfl, hv, h⟩
    refine ⟨r.iseqv, hv _ _, fun {a b c d} hac hbd h₁ h₂ => ?_⟩
    obtain ⟨j, hj, rfl⟩ := SameVertex.exists_pow_lt h₁.1
    obtain ⟨k, hk, rfl⟩ := SameVertex.exists_pow_lt h₁.2.1
    obtain ⟨l, hl, rfl⟩ := SameVertex.exists_pow_lt (h₁.2.1.trans h₂.1)
    have h₁' := (btw_pow_iff (a := a) (i := 0) (valence_pos a) hj hk).1 h₁
    have h₂' := (btw_pow_iff (a := a) (k := 0) hk hl (valence_pos a)).1 h₂
    rw [valence_eq_minimalPeriod] at hj hk hl
    exact h a ⟨0, by omega⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩ (show 0 < j by omega) (show j < k by omega)
      (show k < l by omega) hac hbd

end Published2.Links.FatGraph
