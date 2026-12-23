import Canon.Jacobi.TreeDiagram
import Canon.Jacobi.Operations
import Canon.Lemmas.Jacobi.Linked
import Canon.Lemmas.Jacobi.Fuse
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Components of a uni-trivalent graph and the merging of two legs

What happens to the components and the cycles of the graph of a Jacobi diagram when two legs are
merged at a new trivalent vertex: vertices of one component stay in one component, a cycle
survives, and if the two legs lie in one component, the new graph has a cycle.

## Main definitions

* `Jacobi.TangleDiagram.fuseVertex D q`: the vertex of the diagram with the leg `q` merged into
  another leg that takes the place of a vertex of `D`.

## Main results

* `Jacobi.Diagram.exists_walk_of_linked`: two different vertices of one component are joined by a
  walk that never turns back.
* `Jacobi.TangleDiagram.hasCycle_fuse`: a cycle survives the merging of two legs.
* `Jacobi.TangleDiagram.linked_fuse`: merging two legs keeps vertices in one component.
* `Jacobi.TangleDiagram.linked_fuseVertex_inr`: the new trivalent vertex lies in the component
  of the leg that the other one was merged into.
* `Jacobi.TangleDiagram.hasCycle_fuse_of_linked`: merging two legs of one component gives a
  cycle.
-/

namespace Jacobi

namespace Diagram

variable {V L W M : Type*}

/-- Two different vertices of one component are joined by a walk that never turns back: it
leaves the first vertex through a half-edge `x`, and the edge of its last half-edge `z` ends at
the second vertex. -/
theorem exists_walk_of_linked (D : Diagram V L) {a b : V ⊕ L} (h : D.Linked a b)
    (hab : a ≠ b) :
    ∃ x z : HalfEdge V L, vertexOf x = a ∧ vertexOf (D.pair z) = b ∧
      Relation.ReflTransGen D.Step x z := by
  induction h with
  | refl => exact absurd rfl hab
  | @tail c b _ hcb ih =>
    obtain ⟨y, hy, hyb⟩ := hcb
    by_cases hac : a = c
    · exact ⟨y, y, hy.trans hac.symm, hyb, Relation.ReflTransGen.refl⟩
    · obtain ⟨x, z, hx, hz, hxz⟩ := ih hac
      by_cases hyz : y = D.pair z
      · have hzb : vertexOf z = b := by
          rw [← hyb, hyz, D.pair_pair]
        rcases Relation.ReflTransGen.cases_tail hxz with rfl | ⟨z', hxz', hz'z⟩
        · exact absurd (hx.symm.trans hzb) hab
        · exact ⟨x, z', hx, hz'z.1.symm.trans hzb, hxz'⟩
      · exact ⟨x, y, hx, hyb, Relation.ReflTransGen.tail hxz ⟨hy.trans hz.symm, hyz⟩⟩

end Diagram

namespace TangleDiagram

open Diagram

variable {S : Type}

/-- The vertex of the diagram with the leg `q` merged into another leg that takes the place of a
vertex of `D`: the trivalent vertices and the legs other than `q` stay, and `q` becomes the new
trivalent vertex. -/
def fuseVertex (D : TangleDiagram S) (q : D.L) : D.V ⊕ D.L → Option D.V ⊕ {l : D.L // l ≠ q}
  | Sum.inl v => Sum.inl (some v)
  | Sum.inr l => if h : l ≠ q then Sum.inr ⟨l, h⟩ else Sum.inl none

variable (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q)

/-- The merged leg becomes the new trivalent vertex. -/
theorem fuseVertex_inr_self : D.fuseVertex q (Sum.inr q) = Sum.inl none :=
  dif_neg (not_not.mpr rfl)

/-- Another leg stays a leg. -/
theorem fuseVertex_inr_of_ne {l : D.L} (h : l ≠ q) :
    D.fuseVertex q (Sum.inr l) = Sum.inr ⟨l, h⟩ :=
  dif_pos h

/-- A step of a walk on a diagram is a step of the walk on the diagram with two legs merged. -/
theorem step_fuse {a b : HalfEdge D.V D.L} (hab : D.graph.Step a b) :
    (D.fuse p q hpq).graph.Step (fuseEquiv p q hpq (Sum.inl a))
      (fuseEquiv p q hpq (Sum.inl b)) := by
  refine ⟨?_, fun e => ?_⟩
  · rw [fuse_pair_emb]
    have h1 := hab.1
    have h2 := hab.2
    rcases b with ⟨v, i⟩ | lb <;> rcases hpa : D.graph.pair a with ⟨w, j⟩ | la <;>
      rw [hpa] at h1 h2
    · obtain rfl : v = w := Sum.inl_injective h1
      rfl
    · exact absurd h1 (by simp [vertexOf])
    · exact absurd h1 (by simp [vertexOf])
    · exact absurd (congrArg Sum.inr (Sum.inr_injective h1)) h2
  · rw [fuse_pair_emb] at e
    exact hab.2 (Sum.inl_injective ((fuseEquiv p q hpq).injective e))

/-- A diagram with a cycle still has a cycle after two of its legs are merged. -/
theorem hasCycle_fuse (h : D.graph.HasCycle) : (D.fuse p q hpq).graph.HasCycle := by
  obtain ⟨x, hx⟩ := h
  exact ⟨_, Relation.TransGen.lift (fun y => fuseEquiv p q hpq (Sum.inl y))
    (fun _ _ hab => step_fuse D hpq hab) _ _ hx⟩

/-- The vertex of the image of a half-edge in the diagram with two legs merged lies in the
component of the image of its vertex. -/
theorem linked_vertexOf_fuseEquiv (x : HalfEdge D.V D.L) :
    (D.fuse p q hpq).graph.Linked (vertexOf (fuseEquiv p q hpq (Sum.inl x)))
      (D.fuseVertex q (vertexOf x)) := by
  rcases x with ⟨v, i⟩ | l
  · exact Linked.refl _ _
  · by_cases hq : l = q
    · subst hq
      rw [fuseEquiv_inl_inr_right]
      exact Linked.of_eq (fuseVertex_inr_self D).symm
    · by_cases hp : l = p
      · subst hp
        rw [fuseEquiv_inl_inr_left]
        have h1 := (D.fuse l q hpq).graph.linked_pair (Sum.inl (none, 0))
        rw [fuse_pair_none_zero] at h1
        exact h1.trans (Linked.of_eq (fuseVertex_inr_of_ne D hpq).symm)
      · rw [fuseEquiv_inl_inr_of_ne p q hpq hq hp]
        exact Linked.of_eq (fuseVertex_inr_of_ne D hq).symm

/-- Merging two legs keeps vertices in one component. -/
theorem linked_fuse {a b : D.V ⊕ D.L} (h : D.graph.Linked a b) :
    (D.fuse p q hpq).graph.Linked (D.fuseVertex q a) (D.fuseVertex q b) := by
  obtain ⟨x, rfl⟩ := exists_vertexOf_eq a
  obtain ⟨y, rfl⟩ := exists_vertexOf_eq b
  have key := Linked.map (E := (D.fuse p q hpq).graph)
    (fun x => fuseEquiv p q hpq (Sum.inl x)) (fun x => fuse_pair_emb D hpq x)
    (fun x y hxy => (linked_vertexOf_fuseEquiv D hpq x).trans
      ((Linked.of_eq (congrArg (D.fuseVertex q) hxy)).trans
        (linked_vertexOf_fuseEquiv D hpq y).symm))
    h x y rfl rfl
  exact (linked_vertexOf_fuseEquiv D hpq x).symm.trans
    (key.trans (linked_vertexOf_fuseEquiv D hpq y))

/-- In the diagram with the leg `q` merged into `p`, the new trivalent vertex, which takes the
place of `q`, lies in the component of the leg `p`. -/
theorem linked_fuseVertex_inr :
    (D.fuse p q hpq).graph.Linked (D.fuseVertex q (Sum.inr p)) (D.fuseVertex q (Sum.inr q)) := by
  have h1 := (D.fuse p q hpq).graph.linked_pair (Sum.inl (none, 0))
  rw [fuse_pair_none_zero] at h1
  rw [fuseVertex_inr_self, fuseVertex_inr_of_ne D hpq]
  exact h1.symm

/-- Merging two legs that lie in one component gives a cycle: a walk from the one to the other,
closed through the new vertex. -/
theorem hasCycle_fuse_of_linked (h : D.graph.Linked (Sum.inr p) (Sum.inr q)) :
    (D.fuse p q hpq).graph.HasCycle := by
  obtain ⟨x, z, hx, hz, hxz⟩ := D.graph.exists_walk_of_linked h
    (fun e => hpq (Sum.inr_injective e))
  have hx' : x = Sum.inr p := by
    rcases x with ⟨v, i⟩ | l
    · exact absurd hx (by simp [vertexOf])
    · exact congrArg Sum.inr (Sum.inr_injective hx)
  have hz' : D.graph.pair z = Sum.inr q := by
    rcases hpz : D.graph.pair z with ⟨v, i⟩ | l
    · rw [hpz] at hz
      exact absurd hz (by simp [vertexOf])
    · rw [hpz] at hz
      exact congrArg Sum.inr (Sum.inr_injective hz)
  subst hx'
  have hwalk : Relation.ReflTransGen (D.fuse p q hpq).graph.Step
      (fuseEquiv p q hpq (Sum.inl (Sum.inr p))) (fuseEquiv p q hpq (Sum.inl z)) :=
    Relation.ReflTransGen.lift (fun y => fuseEquiv p q hpq (Sum.inl y))
      (fun _ _ hab => step_fuse D hpq hab) _ _ hxz
  have hp1 : (D.fuse p q hpq).graph.pair (fuseEquiv p q hpq (Sum.inl z)) = Sum.inl (none, 1) := by
    rw [fuse_pair_emb, hz', fuseEquiv_inl_inr_right]
    rfl
  have hstep : (D.fuse p q hpq).graph.Step (fuseEquiv p q hpq (Sum.inl z))
      (fuseEquiv p q hpq (Sum.inl (Sum.inr p))) := by
    refine ⟨?_, ?_⟩
    · rw [hp1, fuseEquiv_inl_inr_left]
      rfl
    · rw [hp1, fuseEquiv_inl_inr_left]
      exact fun e => absurd (show (2 : Fin 3) = 1 from congrArg Prod.snd (Sum.inl_injective e))
        (by decide)
  exact ⟨_, Relation.TransGen.tail' hwalk hstep⟩

end TangleDiagram

end Jacobi
