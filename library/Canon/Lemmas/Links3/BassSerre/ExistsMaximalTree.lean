/-
Connected oriented graphs have maximal trees.
-/
import Canon.Lemmas.Links3.BassSerre.MaximalTree

/-!
# Connected oriented graphs have maximal trees

`Published3.BassSerre.exists_isMaximalTree`: a connected graph with a vertex has a maximal tree.
-/

namespace Published3.BassSerre

variable {V E : Type*} {tail head : E → V}

/-- A connected graph with a vertex has a maximal tree. -/
theorem exists_isMaximalTree [Nonempty V] (h : ∀ x y, Joined tail head Set.univ x y) :
    ∃ T, IsMaximalTree tail head T := by
  let S : SimpleGraph V := .fromRel fun x y => ∃ e, tail e = x ∧ head e = y
  have hS : S.Connected := by
    refine (SimpleGraph.connected_iff _).2 ⟨fun x y => ?_, ‹_›⟩
    induction h x y with
    | refl => exact .rfl
    | @tail y z _ h ih =>
      refine ih.trans ?_
      obtain ⟨e, -, h⟩ := h
      by_cases hyz : y = z
      · exact hyz ▸ .rfl
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
          ⟨hyz, h.imp (fun h => ⟨e, h⟩) fun h => ⟨e, h⟩⟩)
  obtain ⟨T, hTS, hT⟩ := hS.exists_isTree_le
  have hlink : ∀ s : T.edgeSet, ∃ e, s(tail e, head e) = s := fun ⟨s, hs⟩ => by
    induction s using Sym2.ind with
    | _ x y =>
      obtain ⟨-, ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 (hTS hs)
      exacts [⟨e, rfl⟩, ⟨e, Sym2.eq_swap⟩]
  choose f hf using hlink
  refine ⟨Set.range f, isMaximalTree_iff.2 ⟨‹_›, fun x y => ?_, ?_⟩⟩
  · have := hT.connected.preconnected x y
    rw [SimpleGraph.reachable_iff_reflTransGen] at this
    exact Relation.ReflTransGen.mono
      (fun x y hxy => ⟨f ⟨s(x, y), hxy⟩, ⟨_, rfl⟩, Sym2.eq_iff.1 (hf _)⟩) _ _ this
  · rintro _ ⟨s, rfl⟩ h
    have hb := SimpleGraph.isAcyclic_iff_forall_isBridge.1 hT.isAcyclic s.2
    rw [← hf s, SimpleGraph.isBridge_iff, SimpleGraph.reachable_iff_reflTransGen] at hb
    refine hb (Relation.ReflTransGen.mono (fun x y hxy => ?_) _ _ h)
    obtain ⟨e, ⟨⟨s', rfl⟩, hne⟩, hxy⟩ := hxy
    rw [SimpleGraph.deleteEdges_adj, ← SimpleGraph.mem_edgeSet, ← Sym2.eq_iff.2 hxy, hf s', hf s]
    exact ⟨s'.2, fun h => hne (congrArg f (Subtype.ext h))⟩

end Published3.BassSerre
