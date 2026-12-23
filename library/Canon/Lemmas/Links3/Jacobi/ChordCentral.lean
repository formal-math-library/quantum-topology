import Canon.Jacobi.StringLinkAlgebra
import Canon.Lemmas.Jacobi.ChordSlide
import Canon.Lemmas.Jacobi.StrandChordDiagrams

/-!
# An isolated chord on a strand is central

A chord with neighbouring feet on a strand can be moved along the strand across all the legs of a
diagram.  So the diagram made of one chord with both feet on one strand commutes with every element
of the algebra of Jacobi diagrams for string links.
-/

noncomputable section

namespace Published3

open Jacobi TangleDiagram TangleSpace

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] {κ : S → SiteKind}

/-- A chord with both feet on the strand `i` gives the same class when it stands before and when it
stands after a diagram. -/
theorem of_stack_chord_comm (i : S) (hi : κ i = SiteKind.interval) (E : TangleDiagram S) :
    of k κ ((SmallDiagram.strandChord i i).stack E) =
      of k κ (E.stack (SmallDiagram.strandChord i i)) := by
  let F : TangleDiagram S := (SmallDiagram.strandChord i i).stack E
  let a : F.L := Sum.inl (0 : Fin 2)
  let b : F.L := Sum.inl (1 : Fin 2)
  let r : List F.L := (E.legs i).map Sum.inr
  have hF : F.legs i = a :: b :: r := by
    change (((if i = i then [(0 : Fin 2)] else []) ++ if i = i then [1] else []).map Sum.inl ++ r :
      List F.L) = _
    rw [if_pos rfl, if_pos rfl]
    rfl
  have hab : F.graph.pair (Sum.inr a) = Sum.inr b := by
    refine (stack_pair_inl (SmallDiagram.strandChord i i) E (Sum.inr (0 : Fin 2))).trans ?_
    rfl
  have hperm : ([] ++ r ++ a :: b :: []).Perm (F.legs i) := by
    rw [hF, List.nil_append]
    exact List.perm_append_comm (l₁ := r) (l₂ := [a, b])
  have key := of_setLegs_chord_slide (k := k) (κ := κ) F (Or.inl hi) hab r [] [] hperm
  rw [List.nil_append, List.append_nil, List.nil_append, ← hF, setLegs_self] at key
  rw [← key]
  refine of_iso ⟨Equiv.sumComm _ _, Equiv.sumComm _ _,
    Diagram.sum_comm E.graph (SmallDiagram.strandChord i i).graph, fun t => ?_⟩
  refine SiteKind.SameLegs.of_eq _ (Eq.trans ?_
    (legs_sumComm (E.legs t) ((SmallDiagram.strandChord i i).legs t)).symm)
  by_cases ht : t = i
  · subst ht
    refine (setLegs_legs_self F hperm).trans ?_
    change [] ++ r ++ [a, b] = (E.legs t).map (Sum.inr : E.L → Fin 2 ⊕ E.L) ++
      ((if t = t then [(0 : Fin 2)] else []) ++ if t = t then [1] else []).map Sum.inl
    rw [if_pos rfl, if_pos rfl]
    rfl
  · refine (setLegs_legs_of_ne F _ ht).trans ?_
    change ((if t = i then [(0 : Fin 2)] else []) ++ if t = i then [1] else []).map Sum.inl ++
        (E.legs t).map Sum.inr = (E.legs t).map (Sum.inr : E.L → Fin 2 ⊕ E.L) ++
      ((if t = i then [(0 : Fin 2)] else []) ++ if t = i then [1] else []).map Sum.inl
    rw [if_neg ht, if_neg ht]
    exact (List.append_nil _).symm

end Published3

end
