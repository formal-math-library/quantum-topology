/-
The boundary of a set of group elements is the inner vertex boundary in the Cayley graph.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Cut
import Canon.Published3.Combinatorics.InnerVertexBoundary
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Boundaries in Cayley graphs

`LowDimensionalTopology.boundary S Ω` consists of the elements of `Ω` that a step `g ↦ s * g` with `s ∈ S`
takes out of `Ω`.  The steps are the edges of the Cayley graph of the opposite group, since there
`s` stands on the right.

* `Published3.Links.InnerVertexBoundary.boundary_eq`: for a set `S` closed under inverses this is
  the inner vertex boundary of `Ω` in the Cayley graph.
* `Published3.Links.InnerVertexBoundary.boundary_union_inv`: for any `S` the inner vertex boundary
  in the Cayley graph is the boundary for the steps in `S ∪ S⁻¹`.
-/

namespace Published3.Links.InnerVertexBoundary

open MulOpposite Pointwise

variable {K : Type*} [Group K]

/-- The Cayley graph whose edges are the steps `g ↦ s * g` with `s ∈ S`. -/
def stepGraph (S : Finset K) : SimpleGraph K :=
  (SimpleGraph.mulCayley (op '' (S : Set K))).comap op

/-- Two elements are joined when they differ and a step leads from one to the other. -/
theorem stepGraph_adj (S : Finset K) (g h : K) :
    (stepGraph S).Adj g h ↔ g ≠ h ∧ ∃ s ∈ S, s * g = h ∨ s * h = g := by
  rw [stepGraph, SimpleGraph.comap_adj, SimpleGraph.mulCayley_adj']
  simp only [ne_eq, op_inj, Set.exists_mem_image, Finset.mem_coe, ← op_mul, @eq_comm K g]

open scoped Classical in
/-- **The inner vertex boundary in the Cayley graph** of any finite set `S` is the boundary for the
steps in `S` and their inverses. -/
theorem boundary_union_inv (S : Finset K) (Ω : Set K) :
    LowDimensionalTopology.boundary (S ∪ S⁻¹) Ω = innerVertexBoundary (stepGraph S) Ω := by
  ext g
  simp only [LowDimensionalTopology.boundary, innerVertexBoundary, Set.mem_ofPred_eq, stepGraph_adj]
  refine and_congr_right fun hg => ⟨?_, ?_⟩
  · rintro ⟨s, hs, h⟩
    refine ⟨s * g, ⟨fun e => h (e ▸ hg), ?_⟩, h⟩
    rcases Finset.mem_union.1 hs with hs | hs
    · exact ⟨s, hs, Or.inl rfl⟩
    · exact ⟨s⁻¹, Finset.mem_inv'.1 hs, Or.inr (inv_mul_cancel_left s g)⟩
  · rintro ⟨h, ⟨-, s, hs, rfl | rfl⟩, hh⟩
    · exact ⟨s, Finset.mem_union_left _ hs, hh⟩
    · exact ⟨s⁻¹, Finset.mem_union_right _ (Finset.inv_mem_inv hs), by rwa [inv_mul_cancel_left]⟩

/-- **The boundary of the proofs is the inner vertex boundary** in the Cayley graph, when the
finite set of steps is closed under inverses. -/
theorem boundary_eq {S : Finset K} (hS : ∀ s ∈ S, s⁻¹ ∈ S) (Ω : Set K) :
    LowDimensionalTopology.boundary S Ω = innerVertexBoundary (stepGraph S) Ω := by
  classical
  rw [← boundary_union_inv, Finset.union_eq_left.2 fun s hs => ?_]
  simpa using hS _ (Finset.mem_inv'.1 hs)

end Published3.Links.InnerVertexBoundary
