import Canon.Lemmas.Links2.Graph.ExampleMap
import Canon.Lemmas.Links2.Graph.GraphMap

/-!
# A positive map of the rose with two petals, and a fold of a segment
-/

namespace Published2.GraphMap

/-- The self-map of the rose with the petals `a = false` and `b = true` that takes `a` to `a b` and
`b` to `a`. -/
def positiveMap : GraphMap (Graph.rose Bool) (Graph.rose Bool) where
  onVertex x := x
  onEdge
    | (false, true) => [(false, true), (true, true)]
    | (false, false) => [(true, false), (false, false)]
    | (true, true) => [(false, true)]
    | (true, false) => [(false, false)]
  isEdgePath_onEdge _ := Graph.isEdgePath_rose _ _ _
  onEdge_reverse
    | (false, true) => rfl
    | (false, false) => rfl
    | (true, true) => rfl
    | (true, false) => rfl

/-- The images of an edge under the powers of the positive map run through all petals in the same
direction as the edge. -/
theorem snd_eq_of_mem_iterate (n : ℕ) (e : Bool × Bool) :
    ∀ e' ∈ positiveMap.mapPath^[n] [e], e'.2 = e.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro e' he'
    rw [Function.iterate_succ_apply', mapPath, List.mem_flatMap] at he'
    obtain ⟨⟨i, s⟩, hd, he'⟩ := he'
    have hs : s = e.2 := ih _ hd
    rw [← hs]
    rcases i <;> rcases s <;>
      simp only [positiveMap, List.mem_cons, List.not_mem_nil, or_false] at he'
    · rcases he' with rfl | rfl <;> rfl
    · rcases he' with rfl | rfl <;> rfl
    · rw [he']
    · rw [he']

/-- The images of an edge under the powers of the positive map never turn back. -/
theorem isReduced_iterate_positiveMap (n : ℕ) (e : Bool × Bool) :
    Graph.IsReduced (Graph.rose Bool) (positiveMap.mapPath^[n] [e]) := by
  refine List.isChain_iff_forall_rel_of_append_cons_cons.2 fun a b p q h hb => ?_
  have ha := snd_eq_of_mem_iterate n e a (by simp [h])
  have hb' := snd_eq_of_mem_iterate n e b (by simp [h])
  rw [hb, ← ha] at hb'
  simp [Graph.rose] at hb'

/-- The map of a segment to itself that runs along it and back. -/
def foldMap : GraphMap Graph.segment Graph.segment where
  onVertex _ := false
  onEdge _ := [true, false]
  isEdgePath_onEdge _ := ⟨rfl, rfl, rfl⟩
  onEdge_reverse _ := rfl

/-- The fold takes no edge to a vertex. -/
theorem onEdge_foldMap_ne_nil (e : Bool) : foldMap.onEdge e ≠ [] :=
  List.cons_ne_nil _ _

/-- The map `a ↦ b a b⁻¹ a`, `b ↦ a` takes no edge to a vertex. -/
theorem onEdge_exampleMap_ne_nil (e : Bool × Bool) : exampleMap.onEdge e ≠ [] := by
  rcases e with ⟨_ | _, _ | _⟩ <;> exact List.cons_ne_nil _ _

end Published2.GraphMap
