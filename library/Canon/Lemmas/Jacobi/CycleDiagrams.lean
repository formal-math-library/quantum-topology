import Canon.Lemmas.Jacobi.Linked
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases

/-!
# Small Jacobi diagrams with and without cycles

The lollipop (a loop at a trivalent vertex that carries one leg), the double edge (two trivalent
vertices joined by two edges, each with one leg) and the tree with two trivalent vertices and
four legs, as diagrams with legs on any sites. They serve as test objects for cycles and trees.
-/

namespace Jacobi

namespace SmallDiagram

/-- The graph of the lollipop: the slots `0` and `1` of the one trivalent vertex are joined by a
loop and its slot `2` is joined to the one leg. -/
def lollipopGraph : Diagram Unit Unit where
  pair := Equiv.swap (Sum.inl ((), 0)) (Sum.inl ((), 1)) * Equiv.swap (Sum.inl ((), 2)) (Sum.inr ())
  pair_pair := by decide
  pair_ne := by decide

/-- The lollipop with its leg at the site `a`: a loop at a trivalent vertex, which carries one
leg. -/
def lollipop {S : Type} [DecidableEq S] (a : S) : TangleDiagram S where
  V := Unit
  L := Unit
  graph := lollipopGraph
  legs s := if s = a then [()] else []
  legs_nodup s := by split_ifs <;> simp
  legs_disjoint s t hst := by
    intro x hx hx'
    have h1 : s = a := by
      by_contra h
      simp [h] at hx
    have h2 : t = a := by
      by_contra h
      simp [h] at hx'
    exact hst (h1.trans h2.symm)
  legs_cover l := ⟨a, by simp⟩
  linked_leg _ := ⟨(), Relation.ReflTransGen.single ⟨Sum.inl ((), 2), rfl, by decide⟩⟩

/-- The graph of the double edge: the slots `0` and the slots `1` of the two trivalent vertices
are joined, and slot `2` of the vertex `i` is joined to the leg `i`. -/
def doubleEdgeGraph : Diagram (Fin 2) (Fin 2) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0))
    * Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 1))
    * Equiv.swap (Sum.inl (0, 2)) (Sum.inr 0) * Equiv.swap (Sum.inl (1, 2)) (Sum.inr 1)
  pair_pair := by decide
  pair_ne := by decide

/-- The double edge with its legs at the sites `a` and `b`: two trivalent vertices joined by two
edges, the vertex `0` carrying the leg `0`, placed at `a`, and the vertex `1` the leg `1`, placed
at `b`. -/
def doubleEdge {S : Type} [DecidableEq S] (a b : S) : TangleDiagram S where
  V := Fin 2
  L := Fin 2
  graph := doubleEdgeGraph
  legs s := (if s = a then [0] else []) ++ (if s = b then [1] else [])
  legs_nodup s := by split_ifs <;> decide
  legs_disjoint s t hst := by
    intro x hx hx'
    fin_cases x
    · have h1 : s = a := by
        by_contra h
        split_ifs at hx <;> simp_all
      have h2 : t = a := by
        by_contra h
        split_ifs at hx' <;> simp_all
      exact hst (h1.trans h2.symm)
    · have h1 : s = b := by
        by_contra h
        split_ifs at hx <;> simp_all
      have h2 : t = b := by
        by_contra h
        split_ifs at hx' <;> simp_all
      exact hst (h1.trans h2.symm)
  legs_cover l := by
    fin_cases l
    · exact ⟨a, by simp⟩
    · exact ⟨b, by simp⟩
  linked_leg v := ⟨v, Relation.ReflTransGen.single ⟨Sum.inl (v, 2), rfl, by
    fin_cases v <;> decide⟩⟩

end SmallDiagram

end Jacobi
