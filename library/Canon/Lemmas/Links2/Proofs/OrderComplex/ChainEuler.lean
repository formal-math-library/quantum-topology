/-
The signed count of the chains of simplices and the reduced Euler characteristic.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.DerivedLink
import Canon.Published2.OrderComplex
import Canon.Published2.ReducedEuler

/-!
# The signed count of chains

The proofs count the chains in a finite set `X` of simplices, the empty chain included, with the
sign `(-1) ^ n` for a chain of `n` simplices (`Canon.Ends.chainEuler`).  A chain of `n` simplices is
a simplex of dimension `n - 1` of the order complex of `X`.  So the count is the reduced Euler
characteristic of the order complex with the opposite sign.

## Main results

* `Published2.Links.OrderComplex.chainEuler_eq`
-/

open Published2.OrderComplex

namespace Published2.Links.OrderComplex

/-- **Counting chains.**  For every finite set `X` of finite sets the signed count of the chains of
`X` in the proofs is the negative of the reduced Euler characteristic of the order complex of `X`,
ordered by inclusion. -/
theorem chainEuler_eq {α : Type*} [DecidableEq α] (X : Finset (Finset α)) :
    Canon.Ends.chainEuler X =
      -reducedEulerChar (orderComplex {s // s ∈ X}).toPreAbstractSimplicialComplex := by
  have h : ((X.powerset.filter fun C => ∀ a ∈ C, ∀ b ∈ C, Canon.Ends.Comparable a b :
      Finset (Finset (Finset α))) : Set (Finset (Finset α))) =
      Finset.map (Function.Embedding.subtype _) '' insert ∅ (orderComplex {s // s ∈ X}).faces := by
    ext C
    constructor
    · intro hC
      obtain ⟨hC1, hC2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hC)
      have hm : ∀ w ∈ C, w ∈ X := fun w hw => Finset.mem_powerset.1 hC1 hw
      refine ⟨C.subtype (· ∈ X), ?_, Finset.subtype_map_of_mem hm⟩
      rcases (C.subtype (· ∈ X)).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, fun a ha b hb _ => hC2 a (Finset.mem_subtype.1 ha) b
          (Finset.mem_subtype.1 hb)⟩
    · rintro ⟨s, hs, rfl⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun w hw => ?_, fun a ha b hb => ?_⟩
      · obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hw
        exact w.2
      · obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 ha
        obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 hb
        have hs' : IsChain (· ≤ ·) (s : Set {s // s ∈ X}) :=
          hs.elim (fun h => by simp [h]) fun h => h.2
        exact hs'.total ha' hb'
  rw [Canon.Ends.chainEuler, ← finsum_mem_coe_finset, h,
    finsum_mem_image (Finset.map_injective _).injOn, reducedEulerChar, ← finsum_mem_neg_distrib]
  · simp_rw [Finset.card_map, pow_succ, mul_neg_one, neg_neg]
  · exact Set.toFinite _

end Published2.Links.OrderComplex
