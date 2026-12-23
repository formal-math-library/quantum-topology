/-
Forests of arcs.
-/
import Canon.Lemmas.Jordan.ArcFamilyStraightening

/-!
# Forests of arcs

A finite union of closed sets without holes has no holes when each of the sets meets the others in
one point at most.

## Main results

* `Jordan.isLogTrivial_biUnion`
-/

open Set ContinuousLog

namespace Jordan

/-- A finite union of closed logarithmically trivial sets is logarithmically trivial when each of
them meets the others in one point at most. -/
theorem isLogTrivial_biUnion {X ι : Type*} [TopologicalSpace X] {K : ι → Set X} {p : ι → X}
    (hK : ∀ i, IsLogTrivial (K i)) (hKc : ∀ i, IsClosed (K i))
    (h : ∀ i j, i ≠ j → K i ∩ K j ⊆ {p i}) (T : Finset ι) : IsLogTrivial (⋃ i ∈ T, K i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using isLogTrivial_empty
  | insert i T hi ih =>
    rw [Finset.set_biUnion_insert]
    refine fun f hf hf0 => HasLogOn.union (hKc i) (isClosed_biUnion_finset fun j _ => hKc j)
      (Set.Subsingleton.isPreconnected (subsingleton_singleton.anti (t := {p i}) ?_))
      (hK i f (hf.mono subset_union_left) fun z hz => hf0 z (Or.inl hz))
      (ih f (hf.mono subset_union_right) fun z hz => hf0 z (Or.inr hz))
    rintro x ⟨hx, hx'⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
    exact h i j (fun e => hi (e ▸ hj)) ⟨hx, hxj⟩

end Jordan
