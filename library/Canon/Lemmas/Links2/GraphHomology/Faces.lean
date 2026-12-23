import Canon.Lemmas.Links2.GraphHomology.Cycles
import Canon.Published2.FatGraph.Face

/-!
# The boundaries of the faces of a fat graph

## Main results

* `Published2.GraphHomology.sub_faceOf_mem_cycles`: for a function `a` on the faces of a fat graph,
  the difference of the values of `a` on the two sides of the links is a cycle.
-/

open Finsupp

namespace Published2.GraphHomology

variable {V L : Type*} {R : Type*} [CommRing R] (Γ : FatGraph V L)

/-- The boundary of a face turns, at the end of a link, into the next link. -/
theorem faceOf_reverse_next (i : L) :
    FatGraph.faceOf Γ (Γ.reverse (Γ.next i)) = FatGraph.faceOf Γ i :=
  congrArg Sum.inl (Quotient.sound (s := Equiv.Perm.SameCycle.setoid Γ.facePerm)
    (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl Γ.facePerm i)))

/-- The difference of the values of a function on the faces on the two sides of the links is a
cycle: at each vertex the links are permuted by passing to the next one, and the face on one side of
a link lies on the other side of the next one. -/
theorem sub_faceOf_mem_cycles (a : FatGraph.Face Γ → R) :
    (fun i => a (FatGraph.faceOf Γ i) - a (FatGraph.faceOf Γ (Γ.reverse i))) ∈
      cycles R Γ.toLinkGraph := by
  classical
  have := Γ.finite_links
  have := Fintype.ofFinite L
  refine mem_cycles.2 ⟨⟨Set.toFinite _, fun i => by simp [Γ.reverse_reverse]⟩, fun x => ?_⟩
  have h1 : ∀ c : L → R, ∑ᶠ (i) (_ : Γ.target i = x), c i = ∑ i, if Γ.target i = x then c i else 0 :=
    fun c => by
      rw [finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun i _ => by by_cases h : Γ.target i = x <;> simp [h]
  have h2 : ∀ i, (if Γ.target i = x then
        a (FatGraph.faceOf Γ i) - a (FatGraph.faceOf Γ (Γ.reverse i)) else 0) =
      (if Γ.target i = x then a (FatGraph.faceOf Γ i) else 0) -
        if Γ.target i = x then a (FatGraph.faceOf Γ (Γ.reverse i)) else 0 := fun i => by
    split_ifs <;> simp
  rw [h1, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib, sub_eq_zero,
    ← Equiv.sum_comp Γ.next fun i =>
      if Γ.target i = x then a (FatGraph.faceOf Γ (Γ.reverse i)) else 0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Γ.target_next, faceOf_reverse_next]

end Published2.GraphHomology
