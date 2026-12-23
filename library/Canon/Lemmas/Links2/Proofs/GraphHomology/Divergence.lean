/-
The divergence of a flow on a Cayley graph as the official boundary map.
-/
import Canon.Lemmas.Combinatorics.CellBoundary
import Canon.Lemmas.Links2.GraphHomology.CayleyChain

/-!
# Divergence and boundary on a Cayley graph

A flow on the Cayley graph of a family `ν` gives an integer to every edge `(h, a)`, from `h` to
`h (ν a)`, and is zero on all but finitely many of them.  An official chain gives an integer to each
orientation of an edge, and these two are opposite.  So flows and chains are the same, and the
divergence of a flow is the boundary of its chain with the opposite sign.

## Main definitions

* `Published2.Links.GraphHomology.flowChain ν`: the isomorphism between flows and chains.

## Main results

* `Published2.Links.GraphHomology.boundary_flowChain`: the divergence of a flow is minus the
  boundary of its chain.
-/

open Published2.GraphHomology Published2.Graph

namespace Published2.Links.GraphHomology

variable {β G : Type*} [Group G] (ν : β → G)

/-- The isomorphism between the flows on the Cayley graph and its official chains.  The value of a
flow at `(h, a)` is the value of the chain at this edge, oriented from `h` to `h (ν a)`. -/
noncomputable def flowChain : (G × β →₀ ℤ) ≃+ chains ℤ (cayley ν) where
  toFun z := ⟨fun e => if e.2.2 then z (e.1, e.2.1) else -z (e.1, e.2.1), by
    refine ((z.support.finite_toSet.prod (Set.finite_univ (α := Bool))).image
      fun p => (p.1.1, p.1.2, p.2)).subset fun e he => ⟨((e.1, e.2.1), e.2.2), ⟨?_, trivial⟩, rfl⟩
    by_contra h
    simp_all, fun e => by rcases e with ⟨h, a, _ | _⟩ <;> simp [cayley]⟩
  invFun c := .ofSupportFinite (fun e => c.1 (e.1, e.2, true))
    (c.2.1.preimage fun _ _ _ _ h => by simp_all [Prod.ext_iff])
  left_inv z := Finsupp.ext fun e => rfl
  right_inv c := Subtype.ext <| funext fun e => by
    rcases e with ⟨h, a, _ | _⟩
    · exact (c.2.2 (h, a, true)).symm
    · rfl
  map_add' z w := Subtype.ext <| funext fun e => by
    rcases e with ⟨h, a, _ | _⟩
    · exact neg_add (z (h, a)) (w (h, a))
    · rfl

/-- The chain of the flow through a single edge is the chain that the generator traces. -/
theorem flowChain_single (e : G × β) :
    flowChain ν (.single e 1) = cayleyChain ν e.1 (.of e.2) := by
  classical
  refine Subtype.ext (funext fun d => ?_)
  rw [cayleyChain_of]
  rcases d with ⟨h, a, _ | _⟩
  · change -Finsupp.single e 1 (h, a) = _
    by_cases h' : e = (h, a) <;> simp_all [Finsupp.single_apply, Prod.ext_iff]
  · change Finsupp.single e 1 (h, a) = _
    by_cases h' : e = (h, a) <;> simp_all [Finsupp.single_apply, Prod.ext_iff]

/-- **The divergence is the official boundary map, with the opposite sign**: for every family `ν` of
elements of a group and every flow `z` on its Cayley graph, the divergence of `z` at a vertex is
minus the value there of the boundary of the chain of `z`. -/
theorem boundary_flowChain (z : G × β →₀ ℤ) :
    boundary ℤ (cayley ν) (flowChain ν z) = -⇑(PictureCurvature.divergence ν z) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp [hz, hw, add_comm]
  | single e k =>
    have h : Finsupp.single e k = k • Finsupp.single e 1 := by simp
    rw [h, map_zsmul, map_zsmul, map_zsmul, flowChain_single, boundary_cayleyChain,
      FreeGroup.lift_apply_of, PictureCurvature.divergence_single]
    ext x
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    ring

end Published2.Links.GraphHomology
