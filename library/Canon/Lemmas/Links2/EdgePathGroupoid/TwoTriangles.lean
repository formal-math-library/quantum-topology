/-
Two closed edge paths of the complete graph on four vertices that do not commute.
-/
import Canon.Lemmas.Combinatorics.WalkHomotopy.Calculus
import Mathlib.GroupTheory.Perm.Fin

/-!
# Two triangles with a common vertex

If each edge of a graph carries an element of a group, inverse for the two directions, then the
product of these elements along an edge path depends only on the homotopy class of the path in the
complex without two-cells.  With values in the permutations of three letters this tells apart the two
orders in which one can run round two triangles of the complete graph on four vertices.

## Main results

* `Published2.TwoTriangles.value_eq`: homotopic edge paths have the same product.
* `Published2.TwoTriangles.first`, `Published2.TwoTriangles.second`: the two triangles.
-/

open SimpleGraph

namespace Published2.TwoTriangles

/-- Two of the edges carry a transposition, the others carry the identity. -/
def label (a b : Fin 4) : Equiv.Perm (Fin 3) :=
  if s(a, b) = s(1, 2) then Equiv.swap 0 1 else if s(a, b) = s(2, 3) then Equiv.swap 1 2 else 1

/-- The product of the labels along an edge path. -/
def value : {u v : Fin 4} → (⊤ : SimpleGraph (Fin 4)).Walk u v → Equiv.Perm (Fin 3)
  | _, _, .nil => 1
  | u, _, @Walk.cons _ _ _ w _ _ p => label u w * value p

theorem value_append {u v w : Fin 4} (p : (⊤ : SimpleGraph (Fin 4)).Walk u v)
    (q : (⊤ : SimpleGraph (Fin 4)).Walk v w) : value (p.append q) = value p * value q := by
  induction p with
  | nil => simp [value]
  | cons h p ih => simp [value, ih, mul_assoc]

/-- Homotopic edge paths have the same value. -/
theorem value_eq {u v : Fin 4} {p q : (⊤ : SimpleGraph (Fin 4)).Walk u v}
    (h : WalkHomotopic (fun _ => ∅) p q) : value p = value q := by
  induction h with
  | refl p => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | @backtrack a b _ p h q =>
    have hab : ∀ a b : Fin 4, label a b * label b a = 1 := by decide
    simp [value_append, value, ← mul_assoc (label _ _), hab]
  | cell p hc q => exact hc.elim

/-- Once round the first triangle. -/
def first : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
  .cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
    (.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
      (.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 0) .nil))

/-- Once round the second triangle. -/
def second : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
  .cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2)
    (.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 3)
      (.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 3 0) .nil))

end Published2.TwoTriangles
