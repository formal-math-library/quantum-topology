import Canon.Lemmas.Jacobi.Strands.Plane.Merge
import Canon.Published2.JacobiRelation

/-!
# Two named legs that come together at a new vertex

`Jacobi.Strands.mergeDiagram a i p q h l R` is the graph of the official diagram
`Published2.JacobiRelation.attachLeg D p q h`, in which the legs `p` and `q` of a diagram `D` with
the graph `R` come together at a new vertex: the new vertex is called `a`, its slots are turned by
`i`, and its leg is called `l`.

## Main result

* `Published3.Links.MergedNamedLegs.mergeDiagram_eq`
-/

namespace Published3.Links.MergedNamedLegs

open _root_.Jacobi _root_.Jacobi.Diagram _root_.Jacobi.TangleDiagram

/-- New names for all legs but one. -/
def renameLegs {L M : Type*} (g : L ≃ M) (q : L) : {x // x ≠ q} ≃ {x // x ≠ g q} :=
  g.subtypeEquiv fun _ => g.injective.ne_iff.symm

/-- New names of the vertices and the legs, before or after two legs come together. -/
theorem halfEdgeEquiv_fuseEquiv {V W L M : Type*} [DecidableEq L] [DecidableEq M] (f : V ≃ W)
    (g : L ≃ M) (p q : L) (h : p ≠ q) (x : HalfEdge V L ⊕ Fin 2) :
    halfEdgeEquiv f.optionCongr (renameLegs g q) (fuseEquiv p q h x) =
      fuseEquiv (g p) (g q) (g.injective.ne h) (x.map (halfEdgeEquiv f g) id) := by
  rcases x with (_ | x) | i
  · rfl
  · by_cases hq : x = q
    · simp [fuseEquiv, hq]
    · by_cases hp : x = p <;> simp [fuseEquiv, hp, hq, h, renameLegs]
  · fin_cases i <;> simp [fuseEquiv, renameLegs]

variable {S : Type} {t m : ℕ}

/-- **Merged legs.** For a diagram `D` with names `f` and `g` for its vertices and legs, the merged
graph of the proofs is the graph of the first diagram of the STU relation, with the names `a` and
`l` for the new vertex and its leg, and with the slots of the new vertex turned by `i`. -/
theorem mergeDiagram_eq (D : TangleDiagram S) (f : D.V ≃ Fin t) (g : D.L ≃ Fin (m + 2)) (p q : D.L)
    (h : p ≠ q) (a : Fin (t + 1)) (i : Fin 3) (l : Fin (m + 1)) :
    Strands.mergeDiagram a i (g p) (g q) (g.injective.ne h) l (D.graph.map (halfEdgeEquiv f g)) =
      (Published2.JacobiRelation.attachLeg D p q h).graph.map
        ((halfEdgeEquiv (f.optionCongr.trans (finSuccEquiv' a).symm)
          ((renameLegs g q).trans (Strands.mergeLegs (g p) (g q) (g.injective.ne h) l))).trans
            (Invariance.slotShift a i)) := by
  set T := (halfEdgeEquiv (f.optionCongr.trans (finSuccEquiv' a).symm)
    ((renameLegs g q).trans (Strands.mergeLegs (g p) (g q) (g.injective.ne h) l))).trans
      (Invariance.slotShift a i)
  have key (x : HalfEdge D.V D.L ⊕ Fin 2) : T (fuseEquiv p q h x) =
      Strands.mergeEquiv a i (g p) (g q) (g.injective.ne h) l (x.map (halfEdgeEquiv f g) id) := by
    refine Eq.trans ?_ (congrArg ((halfEdgeEquiv (finSuccEquiv' a).symm
      (Strands.mergeLegs (g p) (g q) (g.injective.ne h) l)).trans (Invariance.slotShift a i))
        (halfEdgeEquiv_fuseEquiv f g p q h x))
    rcases fuseEquiv p q h x with x | x <;> rfl
  refine Diagram.ext fun z => ?_
  obtain ⟨x, rfl⟩ := ((fuseEquiv p q h).trans T).surjective z
  trans T (fuseEquiv p q h (Equiv.sumCongr D.graph.pair (Equiv.swap 0 1) x))
  · rw [Equiv.trans_apply, key, key]
    rcases x with x | x
    · refine (Strands.mergeDiagram_pair a i (g p) (g q) (g.injective.ne h) l _ _).trans ?_
      rw [map_pair_apply]
      rfl
    · simp [ofPerm, Strands.mergeDiagram]
  · exact congrArg (fun y => T (fuseEquiv p q h (Equiv.sumCongr D.graph.pair (Equiv.swap 0 1) y)))
      (((fuseEquiv p q h).trans T).symm_apply_apply x).symm

end Published3.Links.MergedNamedLegs
