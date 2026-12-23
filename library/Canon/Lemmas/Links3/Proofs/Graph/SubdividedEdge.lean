import Canon.Lemmas.Graph.Classed.Subdivide
import Canon.Published3.Graph.SubdivideEdge

/-!
# Cutting an edge of a multigraph in two

The proofs on Tutte sums give a finite multigraph by two maps that send the edges to their ends, and
they cut an edge in two by the maps `Graph.subdivideSource` and `Graph.subdivideTarget`.  These are
maps of ends of the official graph with the edge subdivided.

## Main result

* `Published3.Links.SubdividedEdge.subdivideEdge_ofEnds`
-/

namespace Published3.Links.SubdividedEdge

variable {V E : Type*}

/-- The multigraph in which the edge `e` joins `s e` and `t e`. -/
def ofEnds (s t : E → V) : Graph V E where
  vertexSet := Set.univ
  IsLink e x y := s(x, y) = s(s e, t e)
  isLink_symm _ _ := ⟨fun _ _ h => Sym2.eq_swap.trans h⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h h' :=
    (Sym2.eq_iff.1 (h.trans h'.symm)).imp And.left And.left
  left_mem_of_isLink _ _ _ _ := trivial

/-- The two ways to add an element, here the new vertex or the new edge. -/
def addOne (α : Type*) : Option α ≃ α ⊕ Fin 1 :=
  (Equiv.optionEquivSumPUnit.{0} α).trans ((Equiv.refl α).sumCongr (Equiv.ofUnique PUnit (Fin 1)))

/-- **Cutting an edge in two.**  The maps of ends of the proofs give the official multigraph with
the edge `i` subdivided: the edge `i` runs from `s i` to the new vertex, and the new edge joins
`t i` and the new vertex. -/
theorem subdivideEdge_ofEnds [DecidableEq E] (s t : E → V) (i : E) :
    subdivideEdge (G := ofEnds s t) (e := i) (x := s i) (y := t i) rfl =
      ofEnds (fun e => (addOne V).symm (Graph.subdivideSource s t i (addOne E e)))
        fun e => (addOne V).symm (Graph.subdivideTarget t i (addOne E e)) := by
  refine Graph.ext (Set.eq_univ_of_forall fun v => ?_) fun e x y => ?_
  · rcases v with _ | v
    exacts [.inl rfl, .inr ⟨v, trivial, rfl⟩]
  · rcases e with _ | e
    · rfl
    · by_cases he : e = i
      · subst he
        simp [subdivideEdge, ofEnds, addOne, Graph.subdivideSource, Graph.subdivideTarget]
      · simp [subdivideEdge, ofEnds, addOne, Graph.subdivideSource, Graph.subdivideTarget, he,
          or_and_right, exists_or, and_assoc]

end Published3.Links.SubdividedEdge
