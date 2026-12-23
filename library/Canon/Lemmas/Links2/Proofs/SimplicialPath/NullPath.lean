/-
Contractible closed edge paths of listed tetrahedra.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Level
import Canon.Published2.SimplicialPath

/-!
# Contractible closed paths of labels

The bound on the number of moves between diagrams works with triangulations given by a list of
tetrahedra, each the list of its labels.  A path of labels contracts in the sense of these proofs
exactly when it is equivalent to the path with one vertex under the official elementary moves in the
simplicial complex of the list.

## Main results

* `Published2.Links.SimplicialPath.listedComplex`
* `Published2.Links.SimplicialPath.isNullPath_iff`
-/

open LowDimensionalTopology.Tower Published2.SimplicialPath

namespace Published2.Links.SimplicialPath

/-- The simplicial complex of a list of tetrahedra with labels up to `d.1`: its simplices are the
nonempty sets of labels of one tetrahedron, and the labels that occur in no tetrahedron are
isolated vertices. -/
def listedComplex (d : ℕ × List (List ℕ)) : AbstractSimplicialComplex (Fin (d.1 + 1)) where
  faces := {s | s.Nonempty ∧ (s.card = 1 ∨ ∃ l ∈ d.2, ∀ v ∈ s, (v : ℕ) ∈ l)}
  isRelLowerSet_faces := by
    rintro s ⟨hs, h⟩
    refine ⟨hs, fun t hts ht => ⟨ht, h.imp (fun h1 => ?_) ?_⟩⟩
    · exact le_antisymm ((Finset.card_le_card hts).trans_eq h1) ht.card_pos
    · exact fun ⟨l, hl, hv⟩ => ⟨l, hl, fun v hvt => hv v (hts hvt)⟩
  singleton_mem v := ⟨⟨v, by simp⟩, .inl (by simp)⟩

/-- The moves of paths across the listed tetrahedra are the official elementary moves. -/
theorem pathMove_iff (d : ℕ × List (List ℕ)) (w w' : List (Fin (d.1 + 1))) :
    PathMove (listFace d) w w' ↔ ElementaryMove (listedComplex d) w w' := by
  classical
  constructor
  · rintro (⟨u, v, a, b, c, l, hl, ha, hb, hc⟩ | ⟨u, v, a⟩)
    · have hs : ({a, b, c} : Finset (Fin (d.1 + 1))) ∈ listedComplex d :=
        ⟨⟨a, by simp⟩, .inr ⟨l, hl, by simp [ha, hb, hc]⟩⟩
      exact .triangle u v hs (by simp) (by simp) (by simp)
    · exact .repetition u v a
  · rintro (⟨l, r, v⟩ | ⟨l, r, ⟨-, h | ⟨m, hm, h⟩⟩, hu, hv, hw⟩)
    · exact .repeated l r v
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
      rw [Finset.mem_singleton] at hu hv hw
      subst hu hv hw
      exact .repeated l _ _
    · exact .face l r _ _ _ ⟨m, hm, h _ hu, h _ hv, h _ hw⟩

/-- Some number of moves across the listed tetrahedra takes one list of labels to another exactly
when official elementary moves do, made forwards and backwards. -/
theorem exists_movesWithin_iff (d : ℕ × List (List ℕ)) (w w' : List (Fin (d.1 + 1))) :
    (∃ n, MovesWithin (listFace d) n w w') ↔
      Relation.EqvGen (ElementaryMove (listedComplex d)) w w' := by
  constructor
  · rintro ⟨n, h⟩
    induction h with
    | refl n w => exact .refl w
    | head h _ ih =>
      refine .trans _ _ _ ?_ ih
      exact h.elim (fun h => .rel _ _ ((pathMove_iff d _ _).1 h))
        fun h => .symm _ _ (.rel _ _ ((pathMove_iff d _ _).1 h))
  · intro h
    induction h with
    | rel w w' h => exact ⟨1, .of_move ((pathMove_iff d _ _).2 h)⟩
    | refl w => exact ⟨0, .refl 0 w⟩
    | symm w w' _ ih => exact ih.imp fun _ h => h.symm
    | trans w w' w'' _ _ ih ih' =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨n, hn⟩ := ih'
      exact ⟨m + n, hm.trans hn⟩

/-- A list of labels contracts in the sense of the proofs exactly when it starts with some label `a`
and the official elementary moves in the complex of the listed tetrahedra, made forwards and
backwards, take it to the path with the single vertex `a`. -/
theorem isNullPath_iff (d : ℕ × List (List ℕ)) (w : List (Fin (d.1 + 1))) :
    IsNullPath d w ↔
      ∃ a, w.head? = some a ∧ Relation.EqvGen (ElementaryMove (listedComplex d)) w [a] :=
  exists_congr fun a => and_congr_right fun _ => exists_movesWithin_iff d w [a]

end Published2.Links.SimplicialPath
