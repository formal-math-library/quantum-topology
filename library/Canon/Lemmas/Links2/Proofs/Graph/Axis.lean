/-
Axes in trees, in two versions.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.Axis
import Canon.Lemmas.Links2.Proofs.Graph.FreeTree
import Canon.Published2.Graph.Axis

/-!
# Axes in trees

The proofs about words in amalgams describe an axis of an element by its directed edges and by the
translation length, in a tree given by the ends of its edges.  These data are the official axes in
this tree.

## Main definition

* `Published2.Links.Graph.axisEquiv`: the two kinds of axes correspond.
-/

namespace Published2.Links.Graph

open Published2.Graph TreeSpelling

variable {G E V : Type*} [Group G] [MulAction G E] [MulAction G V]

/-- An element of the group moves the oriented edges in the same way in both versions. -/
theorem dartEquiv_moveDart (g : G) (s : E × Bool) :
    dartEquiv E (moveDart g s) = g • dartEquiv E s := by
  obtain ⟨e, _ | _⟩ := s <;> rfl

/-- The axes of an element in the sense of the proofs are its official axes, with their translation
lengths. -/
def axisEquiv (T : FreeTree G E V) (w : G) :
    Axis T w ≃ {p : ℕ × (ℤ → E ⊕ E) // IsAxis (ofEnds T.ends) w p.1 p.2} where
  toFun A := ⟨(A.period, fun i => dartEquiv E (A.dart i)), by
    have : Nonempty V := ⟨T.tail (A.dart 0)⟩
    exact {
      toIsTree := (isEdgeFreeTree T).toIsTree
      toIsAction := (isEdgeFreeTree T).toIsAction
      source_succ := fun n => by
        rw [source_dartEquiv, target_dartEquiv]
        exact A.tail_succ n
      succ_ne_reverse := fun n => (fst_ne_iff T.toEdgeForest (A.tail_succ n)).1 (A.reduced n).symm
      length_pos := A.period_pos
      smul_eq := fun n => by rw [← dartEquiv_moveDart, A.moveDart_dart] }⟩
  invFun p :=
    have h (n : ℤ) : T.tail ((dartEquiv E).symm (p.1.2 (n + 1))) =
        T.head ((dartEquiv E).symm (p.1.2 n)) := by
      have := p.2.source_succ n
      rwa [← (dartEquiv E).apply_symm_apply (p.1.2 (n + 1)),
        ← (dartEquiv E).apply_symm_apply (p.1.2 n), source_dartEquiv, target_dartEquiv] at this
    { period := p.1.1
      period_pos := p.2.length_pos
      dart := fun i => (dartEquiv E).symm (p.1.2 i)
      tail_succ := h
      reduced := fun i => ((fst_ne_iff T.toEdgeForest (h i)).2 (by
        simpa using p.2.succ_ne_reverse i)).symm
      moveDart_dart := fun i => (dartEquiv E).injective (by
        rw [dartEquiv_moveDart, Equiv.apply_symm_apply, Equiv.apply_symm_apply, p.2.smul_eq]) }
  left_inv A := by
    cases A
    simp
  right_inv p := Subtype.ext (Prod.ext rfl (funext fun i => (dartEquiv E).apply_symm_apply _))

end Published2.Links.Graph
