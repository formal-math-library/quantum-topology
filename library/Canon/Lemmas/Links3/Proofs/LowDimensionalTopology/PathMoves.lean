/-
The moves of edge paths are the elementary homotopies of the library.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.LoopMap
import Canon.Published3.SimplicialComplex.EdgePathMoves

/-!
# Moves of edge paths

The bounded homotopies of edge paths behind the tower of triangulations use a relation between three
vertices that says that these lie in a common face.  Such relations are those of the simplicial
complexes, and the moves and the counts of moves are the ones of the library for this complex.

## Main results

* `Published3.Links.PathMoves.isFaceRel_iff`: the relations for the faces come from a complex.
* `Published3.Links.PathMoves.pathMove_iff`: the moves agree.
* `Published3.Links.PathMoves.movesWithin_iff`: the counts of moves agree.
-/

namespace Published3.Links.PathMoves

open SimplicialComplex Published2.SimplicialPath

variable {V : Type*} {F : V → V → V → Prop} {p p' : List V} {n : ℕ}

/-- The face relations are those that say of three vertices that they lie in a common simplex of a
simplicial complex. -/
theorem isFaceRel_iff : LowDimensionalTopology.Tower.IsFaceRel F ↔ ∃ K : PreAbstractSimplicialComplex V,
    ∀ a b c, F a b c ↔ ∃ s ∈ K, a ∈ s ∧ b ∈ s ∧ c ∈ s := by
  classical
  refine ⟨fun hF => ?_, fun ⟨K, hK⟩ => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · have key {a b c : V} (h : F a b c) : ∀ x ∈ ({a, b, c} : Finset V), ∀ y ∈ ({a, b, c} : Finset V),
        ∀ z ∈ ({a, b, c} : Finset V), F x y z := by
      have h2 := hF.rot h
      have h3 := hF.swap h2
      have h4 := hF.rot h3
      have h5 := hF.swap h4
      have h6 := hF.rot h5
      have h7 {x y z : V} (h : F x y z) : F x y x := hF.rot (hF.dup h)
      have h8 {x y z : V} (h : F x y z) : F y x x := hF.swap (h7 h)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) z (rfl | rfl | rfl) <;>
        first
        | assumption
        | exact hF.dup ‹_›
        | exact h7 ‹_›
        | exact h8 ‹_›
        | exact hF.dup (hF.dup ‹_›)
    refine ⟨{ faces := {s | s.Nonempty ∧ ∃ a b c, F a b c ∧ s ⊆ {a, b, c}}
              isRelLowerSet_faces := fun s ⟨hs, a, b, c, h, hsub⟩ =>
                ⟨hs, fun t ht hne => ⟨hne, a, b, c, h, ht.trans hsub⟩⟩ },
      fun a b c => ⟨fun h => ⟨{a, b, c}, ⟨⟨a, by simp⟩, a, b, c, h, subset_rfl⟩, by simp⟩, ?_⟩⟩
    rintro ⟨s, ⟨-, x, y, z, h, hs⟩, ha, hb, hc⟩
    exact key h a (hs ha) b (hs hb) c (hs hc)
  all_goals obtain ⟨s, hs, ha, hb, hc⟩ := (hK _ _ _).1 h
  exacts [(hK _ _ _).2 ⟨s, hs, hb, ha, hc⟩, (hK _ _ _).2 ⟨s, hs, ha, hc, hb⟩,
    (hK _ _ _).2 ⟨s, hs, ha, ha, hb⟩]

variable {K : PreAbstractSimplicialComplex V}

/-- The path moves for the faces of a complex are the elementary moves of edge paths. -/
theorem pathMove_iff (hK : ∀ a b c, F a b c ↔ ∃ s ∈ K, a ∈ s ∧ b ∈ s ∧ c ∈ s) :
    LowDimensionalTopology.Tower.PathMove F p p' ↔ ElementaryMove K.addSingletons p p' where
  mp h := by
    cases h with
    | face l l' a b c h =>
      obtain ⟨s, hs, ha, hb, hc⟩ := (hK _ _ _).1 h
      exact .triangle l l' (Or.inl hs) ha hb hc
    | repeated l l' a => exact .repetition l l' a
  mpr h := by
    cases h with
    | repetition l l' a => exact .repeated l l' a
    | triangle l l' hs ha hb hc =>
      obtain hs | ⟨x, rfl⟩ := hs
      · exact .face l l' _ _ _ ((hK _ _ _).2 ⟨_, hs, ha, hb, hc⟩)
      · obtain rfl := Finset.mem_singleton.1 ha
        obtain rfl := Finset.mem_singleton.1 hb
        obtain rfl := Finset.mem_singleton.1 hc
        exact .repeated l _ _

/-- Two edge paths in a complex are related by at most `n` elementary moves if and only if `n` path
moves, forwards or backwards, take one to the other. -/
theorem movesWithin_iff (hK : ∀ a b c, F a b c ↔ ∃ s ∈ K, a ∈ s ∧ b ∈ s ∧ c ∈ s) :
    LowDimensionalTopology.Tower.MovesWithin F n p p' ↔ MovesWithin K.addSingletons n p p' where
  mp h := by
    unfold MovesWithin
    induction h with
    | refl => simp
    | @head n p p' p'' h _ ih =>
      have h' : (SimpleGraph.fromRel (ElementaryMove K.addSingletons)).edist p p' ≤ 1 := by
        rw [SimpleGraph.edist_le_one_iff_adj_or_eq, or_iff_not_imp_right]
        exact fun hp => ⟨hp, h.imp (pathMove_iff hK).1 (pathMove_iff hK).1⟩
      rw [Nat.cast_succ, add_comm]
      exact SimpleGraph.edist_triangle.trans (add_le_add h' ih)
  mpr h := by
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) h)
    have key {p p' : List V}
        (w : (SimpleGraph.fromRel (ElementaryMove K.addSingletons)).Walk p p') :
        LowDimensionalTopology.Tower.MovesWithin F w.length p p' := by
      induction w with
      | nil => exact .refl _ _
      | cons h _ ih => exact .head (h.2.imp (pathMove_iff hK).2 (pathMove_iff hK).2) ih
    exact (key w).mono (by exact_mod_cast hw.trans_le h)

end Published3.Links.PathMoves
