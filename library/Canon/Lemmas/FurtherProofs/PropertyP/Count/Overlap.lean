/-
The number of regions in which a point lies.
-/
import Mathlib.Data.Set.Card

/-!
# The number of regions in which a point lies

Let two families of regions be disjoint off disjoint domains.  Then every point lies in at most
three of the unions of two regions with the same index.

## Main results

* `FurtherProofs.PropertyP.ncard_setOf_mem_le_one`
* `FurtherProofs.PropertyP.ncard_union_le_three`
-/

open Set Function

namespace FurtherProofs.PropertyP

variable {ι X : Type*} [Finite ι]

/-- Every point lies in at most one of disjoint regions. -/
theorem ncard_setOf_mem_le_one {S : ι → Set X} (hS : Pairwise fun i j => Disjoint (S i) (S j))
    (x : X) : {i | x ∈ S i}.ncard ≤ 1 :=
  (ncard_le_one (toFinite _)).2 fun _ hi _ hj => by_contra fun h =>
    (hS h).notMem_of_mem_left hi hj

/-- Every point lies in at most three unions of regions. -/
theorem ncard_union_le_three {D A B : ι → Set X} (hD : Pairwise fun i j => Disjoint (D i) (D j))
    (hA : Pairwise fun i j => Disjoint (A i \ D i) (A j \ D j))
    (hB : Pairwise fun i j => Disjoint (B i \ D i) (B j \ D j)) (x : X) :
    {i | x ∈ A i ∪ B i}.ncard ≤ 3 := by
  have h1 : {i | x ∈ A i ∪ B i} ⊆ ({i | x ∈ D i} ∪ {i | x ∈ A i \ D i}) ∪ {i | x ∈ B i \ D i} := by
    intro i hi
    by_cases h : x ∈ D i
    · exact .inl (.inl h)
    · exact hi.imp (fun hi => .inr ⟨hi, h⟩) fun hi => ⟨hi, h⟩
  exact (ncard_le_ncard h1 (toFinite _)).trans ((ncard_union_le _ _).trans
    (add_le_add ((ncard_union_le _ _).trans (add_le_add (ncard_setOf_mem_le_one hD x)
      (ncard_setOf_mem_le_one hA x))) (ncard_setOf_mem_le_one hB x)))

end FurtherProofs.PropertyP
