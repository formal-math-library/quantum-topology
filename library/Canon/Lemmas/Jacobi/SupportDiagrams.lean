import Canon.Jacobi.SupportDiagram
import Canon.Jacobi.Operations
import Canon.Lemmas.Jacobi.SmallDiagrams

/-!
# Small chord diagrams with support a 1-manifold

Chord diagrams used as examples and as test objects for the space of chord diagrams with support
a 1-manifold: the diagrams without univalent vertices on a trivalent graph, the Jacobi diagrams on
a skeleton seen as chord diagrams, one chord on or between two components, and a family of
parallel chords.
-/

namespace Jacobi

namespace TangleDiagram

variable {X : Type}

/-- A Jacobi diagram on a skeleton, as a chord diagram with that support. -/
def toSupport (D : TangleDiagram X) : ListedDiagram X :=
  .mk (V := D.V) (L := D.L) (graph := D.graph) (legs := D.legs) (legs_nodup := D.legs_nodup)
    (legs_disjoint := D.legs_disjoint) (legs_cover := D.legs_cover)

end TangleDiagram

namespace ListedDiagram

/-- The chord diagram without univalent vertices whose dashed graph is a given trivalent graph. -/
def ofClosed (X : Type) {n : ℕ} (G : Diagram (Fin n) Empty) : ListedDiagram X :=
  .mk (V := Fin n) (L := Empty) (graph := G) (legs := fun _ => [])
    (legs_nodup := fun _ => List.nodup_nil) (legs_disjoint := fun _ _ _ => List.disjoint_nil_left _)
    (legs_cover := fun l => l.elim)

/-- The chord diagram with empty dashed graph. -/
def empty (X : Type) : ListedDiagram X :=
  .mk (V := Empty) (L := Empty)
    (graph :=
      { pair := Equiv.refl _
        pair_pair := fun _ => rfl
        pair_ne := by
          rintro (⟨v, _⟩ | l)
          · exact v.elim
          · exact l.elim })
    (legs := fun _ => []) (legs_nodup := fun _ => List.nodup_nil)
    (legs_disjoint := fun _ _ _ => List.disjoint_nil_left _) (legs_cover := fun l => l.elim)

/-- The chord diagram on two components whose dashed graph is one chord, with both ends on the
component `b`. -/
def chordOn (b : Bool) : ListedDiagram Bool :=
  .mk (V := Empty) (L := Fin 2) (graph := SmallDiagram.strut.graph)
    (legs := fun x => if x = b then [0, 1] else []) (legs_nodup := fun x => by split_ifs <;> decide)
    (legs_disjoint := fun x y hxy => by
      by_cases hx : x = b
      · have hy : y ≠ b := fun hy => hxy (hx.trans hy.symm)
        simp [hy]
      · simp [hx])
    (legs_cover := fun l => ⟨b, by fin_cases l <;> simp⟩)

/-- The chord diagram on two components whose dashed graph is one chord joining the two
components: its end `i` lies on the component `false`, the other end on the component `true`. -/
def chordBetween (i : Fin 2) : ListedDiagram Bool :=
  .mk (V := Empty) (L := Fin 2) (graph := SmallDiagram.strut.graph)
    (legs := fun x => if x = false then [i] else [Equiv.swap 0 1 i])
    (legs_nodup := fun x => by split_ifs <;> simp)
    (legs_disjoint := fun x y hxy => by
      cases x <;> cases y <;> first | exact absurd rfl hxy | (fin_cases i <;> simp))
    (legs_cover := fun l => by
      fin_cases i <;> fin_cases l
      · exact ⟨false, by simp⟩
      · exact ⟨true, by simp⟩
      · exact ⟨true, by simp⟩
      · exact ⟨false, by simp⟩)

/-- The chord diagram on one component with `n` chords, the chord `i` joining the `i`-th and the
`(n + i)`-th univalent vertex along the component. -/
def manyChords (n : ℕ) : ListedDiagram Unit :=
  .mk (V := Empty) (L := Fin n × Bool)
    (graph :=
      { pair := Equiv.sumCongr (Equiv.refl _)
          ((Equiv.refl (Fin n)).prodCongr (Function.Involutive.toPerm not Bool.not_not))
        pair_pair := by
          rintro (⟨v, _⟩ | ⟨i, b⟩)
          · exact v.elim
          · cases b <;> rfl
        pair_ne := by
          rintro (⟨v, _⟩ | ⟨i, b⟩)
          · exact v.elim
          · cases b <;> simp [Function.Involutive.toPerm] })
    (legs := fun _ => (List.finRange n).map (fun i => (i, false))
      ++ (List.finRange n).map (fun i => (i, true)))
    (legs_nodup := fun _ => by
      refine List.Nodup.append ((List.nodup_finRange n).map fun a b h => (Prod.mk.inj h).1)
        ((List.nodup_finRange n).map fun a b h => (Prod.mk.inj h).1) ?_
      intro a ha hb
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, -, h⟩ := List.mem_map.mp hb
      exact Bool.noConfusion (Prod.mk.inj h).2)
    (legs_disjoint := fun x y h => absurd (Subsingleton.elim x y) h)
    (legs_cover := fun l => ⟨(), by
      obtain ⟨i, b⟩ := l
      cases b <;> simp⟩)

/-- The chord diagram on two components with two chords that join them: the chord `i` joins the
univalent vertex `(i, false)` on the component `false` to the univalent vertex `(i, true)` on the
component `true`. On `false` the chords are met in the order `0`, `1`; on `true` in the same order,
or, when `crossed` is true, in the order `1`, `0`. -/
def twoChordsBetween (crossed : Bool) : ListedDiagram Bool :=
  .mk (V := Empty) (L := Fin 2 × Bool) (graph := (manyChords 2).graph)
    (legs := fun x => if x = false then [(0, false), (1, false)]
      else if crossed then [(1, true), (0, true)] else [(0, true), (1, true)])
    (legs_nodup := fun x => by cases x <;> cases crossed <;> decide)
    (legs_disjoint := fun x y hxy => by
      cases x <;> cases y <;> cases crossed <;>
        first | exact absurd rfl hxy | simp [List.Disjoint])
    (legs_cover := fun l => by
      obtain ⟨i, b⟩ := l
      cases b
      · exact ⟨false, by fin_cases i <;> simp⟩
      · exact ⟨true, by cases crossed <;> fin_cases i <;> simp⟩)

end ListedDiagram

end Jacobi
