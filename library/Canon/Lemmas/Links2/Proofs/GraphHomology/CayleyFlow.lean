/-
Flows of words on a Cayley graph as official chains.
-/
import Canon.Lemmas.Combinatorics.CayleyFlow
import Canon.Published2.GraphHomology.RelationCycle

/-!
# Flows on a Cayley graph and chains

The flow of an element `w` of the free group gives every edge `(h, a)` of the Cayley graph, from
`h` to `h (ν a)`, the number of times that a word for `w` runs over it, counted with signs.  The
official chain of `w` gives a number to both orientations of an edge.  The flow is its restriction
to the positive orientations.

## Main results

* `Published2.Links.GraphHomology.flow_apply`: the flow of an element of the free group.
* `Published2.Links.GraphHomology.kerFlow_apply`: the flow of a relation.
-/

open Published2.GraphHomology

namespace Published2.Links.GraphHomology

variable {β G : Type*} [Group G] (ν : β → G)

/-- **The flow of an element of the free group agrees with its official chain**: for every family
`ν` of elements of a group, every vertex `g` and every element `w` of the free group, the flow of
`w` from `g` at the edge `(h, a)` is the coefficient of this edge, oriented from `h` to `h (ν a)`,
in the chain of the Cayley graph that `w` traces from `g`. -/
theorem flow_apply (g : G) (w : FreeGroup β) (h : G) (a : β) :
    CayleyFlow.flow ν g w (h, a) = (cayleyChain ν g w).1 (h, a, true) := by
  classical
  induction w using FreeGroup.induction_on generalizing g with
  | C1 => simp [CayleyFlow.flow_one]
  | of b => simp [CayleyFlow.flow_of, cayleyChain_of, Finsupp.single_apply]
  | inv_of b ih =>
    have h1 := cayleyChain_inv ν (g * (ν b)⁻¹) (.of b)
    rw [FreeGroup.lift_apply_of, inv_mul_cancel_right] at h1
    rw [CayleyFlow.flow_inv, h1, FreeGroup.lift_apply_of]
    exact congrArg Neg.neg (ih _)
  | mul v w hv hw =>
    rw [CayleyFlow.flow_mul, cayleyChain_mul]
    exact congrArg₂ (· + ·) (hv _) (hw _)

/-- **The flow of a relation agrees with its official cycle**: for every family `ν` of elements of a
group and every relation `r` among them, the value of the flow of `r` at the edge `(h, a)` is the
coefficient of this edge, oriented from `h` to `h (ν a)`, in the cycle of the Cayley graph that
belongs to `r`. -/
theorem kerFlow_apply (r : Additive (FreeGroup.lift ν).ker) (h : G) (a : β) :
    CayleyFlow.kerFlow ν r (h, a) = (relationCycle ν r).1 (h, a, true) :=
  flow_apply ν 1 r.toMul.1 h a

end Published2.Links.GraphHomology
