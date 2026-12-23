import Canon.Knot.LabelledGraph
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.GreatWeb
import Canon.Published2.LabelledWeb

/-!
# Labelled graphs

A labelled graph has signed vertices, signed labels and a pairing of the endpoints that obeys the
parity rule. The proofs write the signs as truth values and the pairing as a map without fixed
points; the official structure has units of the integers and a permutation.

## Main definitions

* `Published2.Links.LabelledGraph.graphEquiv`: the two kinds of labelled graphs correspond.

## Main results

* `Published2.Links.LabelledGraph.cyclesSeparate_iff`: the condition that simple cycles separate.
* `Published2.Links.LabelledGraph.cross_iff`: the faces on the two sides of an edge.
-/

namespace Published2.Links.LabelledGraph

variable {V : Type*} {m : ℕ}

/-- The sign of a truth value, `1` for true. -/
def signOf (b : Bool) : ℤˣ := if b then 1 else -1

theorem signOf_eq_one_iff {b : Bool} : signOf b = 1 ↔ b := by
  cases b <;> decide

theorem decide_signOf (b : Bool) : decide (signOf b = 1) = b := by
  cases b <;> decide

theorem signOf_decide (u : ℤˣ) : signOf (decide (u = 1)) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

theorem signOf_mul_ne {a b c d : Bool} :
    (a == b) ≠ (c == d) ↔ signOf c * signOf d = -(signOf a * signOf b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- **Labelled graphs of the two kinds correspond**, with the same pairing of the endpoints and the
same signs. -/
def graphEquiv (V : Type*) (m : ℕ) : Canon.LabelledGraph V m ≃ Knot.LabelledGraph V m where
  toFun Γ :=
    { partner := Γ.edgePerm
      partner_partner := Γ.edge_edge
      vertexSign := fun v => signOf (Γ.sign v)
      labelSign := fun i => signOf (Γ.parity i)
      parity_rule := fun d => signOf_mul_ne.1 (Γ.parity_rule d) }
  invFun Γ :=
    { edge := Γ.partner
      edge_edge := Γ.partner_partner
      edge_ne := fun d h => by
        have := Γ.parity_rule d
        rw [h] at this
        rcases Int.units_eq_one_or (Γ.vertexSign d.1 * Γ.labelSign d.2) with e | e <;>
          rw [e] at this <;> revert this <;> decide
      sign := fun v => decide (Γ.vertexSign v = 1)
      parity := fun i => decide (Γ.labelSign i = 1)
      parity_rule := fun d => signOf_mul_ne.2 (by
        simp only [signOf_decide]
        exact Γ.parity_rule d) }
  left_inv Γ := by
    cases Γ
    simp [decide_signOf, Canon.LabelledGraph.edgePerm]
  right_inv Γ := by
    cases Γ
    simp only [signOf_decide, Canon.LabelledGraph.edgePerm, Knot.LabelledGraph.mk.injEq, and_true]
    exact Equiv.ext fun _ => rfl

variable (Γ : Canon.LabelledGraph V m) {G : Type*} (reg : V × ZMod m → G)

theorem ccwCorner_graphEquiv (d : V × ZMod m) : (graphEquiv V m Γ).ccwCorner d = Γ.after d :=
  Prod.ext rfl (if_congr signOf_eq_one_iff rfl rfl)

theorem cwCorner_graphEquiv (d : V × ZMod m) : (graphEquiv V m Γ).cwCorner d = Γ.before d :=
  Prod.ext rfl (if_congr signOf_eq_one_iff rfl rfl)

/-- **Every simple cycle separates the faces in the one sense exactly when it does in the other**,
for every labelled graph and every assignment of faces to corners. The official condition includes
that the assignment agrees along edges, which the proofs state separately. -/
theorem cyclesSeparate_iff :
    (∀ d, reg (Γ.after d) = reg (Γ.before (Γ.edge d))) ∧ Γ.CyclesSeparate reg ↔
      (graphEquiv V m Γ).CyclesSeparate reg := by
  simp only [Knot.LabelledGraph.CyclesSeparate, Knot.LabelledGraph.IsFaceMap,
    Knot.LabelledGraph.IsSimpleCycle, and_imp, ccwCorner_graphEquiv, cwCorner_graphEquiv]
  exact Iff.rfl

/-- **Two faces on the two sides of one of some edges** in the sense of the proofs are the faces
that are officially adjacent across these edges, for every set of edges. -/
theorem cross_iff (A : Set (V × ZMod m)) (a b : G) :
    Γ.Cross reg A a b ↔ LabelledWeb.AreAdjacentAcross (graphEquiv V m Γ) reg A a b := by
  simp only [LabelledWeb.AreAdjacentAcross, Knot.LabelledGraph.Crosses, ccwCorner_graphEquiv,
    cwCorner_graphEquiv, Canon.LabelledGraph.Cross]
  rw [← exists_or]
  exact exists_congr fun d => by tauto

end Published2.Links.LabelledGraph
