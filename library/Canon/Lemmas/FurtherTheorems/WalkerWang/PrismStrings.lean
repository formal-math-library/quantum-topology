/-
Strings that start on the same edge of a prism.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.Prism

/-!
# Strings on the edges of a prism

## Main definitions

* `FurtherTheorems.WalkerWang.Prism.turnLeft`, `FurtherTheorems.WalkerWang.Prism.turnRight`: the strings
  along the two faces beside an edge, to the next edge.
* `FurtherTheorems.WalkerWang.Prism.triangle`, `FurtherTheorems.WalkerWang.Prism.openTriangle`: the closed
  string round a triangle, and the same string cut open at a vertex.
* `FurtherTheorems.WalkerWang.Prism.below`, `FurtherTheorems.WalkerWang.Prism.left`,
  `FurtherTheorems.WalkerWang.Prism.right`, `FurtherTheorems.WalkerWang.Prism.rightAndOn`: strings that
  start side by side on the edge from `0` to `1`, in this order from the left.
-/

namespace FurtherTheorems.WalkerWang.Prism

open CombinatorialMapB LatticeConjectures FurtherNotions.BoundaryStrings

/-- The string that comes along the edge of the dart `d` beside the face on its left, and follows
this face to the next edge. -/
def turnLeft (d : Fin 18) : StringPath faces where
  start := ⟨d, false, true, (0 : Fin 2)⟩
  inner := []
  stop := ⟨graph.flip (turn 2 d), false, true, (0 : Fin 2)⟩
  source := graph.vert (graph.flip d)
  target := graph.vert (graph.flip (turn 2 d))
  ends_mid := ⟨rfl, rfl⟩
  source_eq := rfl
  target_eq := rfl
  isChain := List.isChain_pair.2 (Or.inl (by revert d; decide +kernel))
  once := by revert d; decide +kernel
  closed_or_open := by revert d; decide +kernel

/-- The string that comes along the edge of the dart `d` beside the face on its right, and follows
this face to the next edge. -/
def turnRight (d : Fin 18) : StringPath faces where
  start := ⟨d, false, true, (1 : Fin 2)⟩
  inner := []
  stop := ⟨graph.flip (turn 1 d), false, true, (1 : Fin 2)⟩
  source := graph.vert (graph.flip d)
  target := graph.vert (graph.flip (turn 1 d))
  ends_mid := ⟨rfl, rfl⟩
  source_eq := rfl
  target_eq := rfl
  isChain := List.isChain_pair.2 (Or.inl (by revert d; decide +kernel))
  once := by revert d; decide +kernel
  closed_or_open := by revert d; decide +kernel

/-- The path through the given points. -/
abbrev ofPoints {Q : Type} {K : PlaquetteCurves graph Q} (x : graph.SidePoint K.mid K.corner)
    (l : List (graph.SidePoint K.mid K.corner)) (y : graph.SidePoint K.mid K.corner)
    (ends_mid : x.2.1 = false ∧ y.2.1 = false := by decide +kernel)
    (isChain : (x :: (l ++ [y])).IsChain fun x y =>
      y = K.next x ∨ ∃ d top i j, K.next x = ⟨d, false, top, i⟩ ∧ y = ⟨d, false, top, j⟩ := by
        decide +kernel)
    (once : (x :: l).Pairwise fun x y =>
      x.2.1 = false → y.2.1 = false → graph.edge x.1 ≠ graph.edge y.1 := by decide +kernel)
    (closed_or_open : y = x ∨ ∀ z ∈ x :: l, (z.2.1 = false → graph.edge z.1 ≠ graph.edge y.1) ∧
      graph.vert z.1 ≠ graph.vert (graph.flip x.1) ∧ graph.vert z.1 ≠ graph.vert y.1 := by
        decide +kernel) : StringPath K where
  start := x
  inner := l
  stop := y
  source := _
  target := _
  ends_mid := ends_mid
  source_eq := rfl
  target_eq := rfl
  isChain := isChain
  once := once
  closed_or_open := closed_or_open

/-- The closed string round the inner triangle. -/
def triangle : StringPath faces :=
  ofPoints ⟨1, false, true, (1 : Fin 2)⟩
    [⟨7, false, true, (1 : Fin 2)⟩, ⟨4, false, true, (1 : Fin 2)⟩] ⟨1, false, true, (1 : Fin 2)⟩

/-- The same string cut open at the vertex `1`, at which it starts and ends. -/
def openTriangle : StringPath faces :=
  ofPoints ⟨1, false, true, (1 : Fin 2)⟩ [⟨7, false, true, (1 : Fin 2)⟩]
    ⟨4, false, true, (1 : Fin 2)⟩

/-- A string that goes below the graph at the vertex `1` and ends at the vertex `4`. -/
def below : StringPath curves :=
  ofPoints ⟨5, false, true, (0 : Fin 5)⟩ [⟨4, true, false, (0 : Fin 1)⟩]
    ⟨13, false, false, (0 : Fin 1)⟩

/-- A string that ends on the edge from `1` to `2`. -/
def left : StringPath curves :=
  ofPoints ⟨5, false, true, (1 : Fin 5)⟩ [] ⟨8, false, true, (0 : Fin 4)⟩

/-- A string that ends on the edge from `1` to `2`, on the right of `left`. -/
def right : StringPath curves :=
  ofPoints ⟨5, false, true, (3 : Fin 5)⟩ [] ⟨8, false, true, (2 : Fin 4)⟩

/-- The same string continued to the vertex `5`. -/
def rightAndOn : StringPath curves :=
  ofPoints ⟨5, false, true, (3 : Fin 5)⟩ [⟨8, false, true, (2 : Fin 4)⟩]
    ⟨16, false, true, (1 : Fin 3)⟩

end FurtherTheorems.WalkerWang.Prism
