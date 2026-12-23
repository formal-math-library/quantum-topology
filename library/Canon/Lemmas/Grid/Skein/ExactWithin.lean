/-
Lemmas only: exactness of a differential within a set of generators.
-/
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Exactness within a set of generators

For an endomorphism `D` of the free module on `α` and a set `s` of generators, `D` is exact within
`s` (`Finsupp.IsExactWithin`) when the subquotient spanned by `s` has no homology: what is a cycle
read on `s` is a boundary read on `s`.  We record how this passes through extensions, and the
argument by which two extensions of a common part whose connecting maps compose to zero make that
part exact (`Finsupp.IsExactWithin.of_comp_eq_zero`).
-/

open Finsupp

namespace Finsupp

variable {α k : Type*} [CommRing k]

/-- Every cycle read on `s` is a boundary read on `s`. -/
def IsExactWithin (D : (α →₀ k) →ₗ[k] (α →₀ k)) (s : Set α) : Prop :=
  ∀ z ∈ supported k k s, (∀ x ∈ s, D z x = 0) → ∃ w ∈ supported k k s, ∀ x ∈ s, D w x = z x

variable {D D' : (α →₀ k) →ₗ[k] (α →₀ k)} {A B s : Set α}

/-- A chain vanishes outside a set that supports it. -/
theorem apply_eq_zero_of_mem_supported {z : α →₀ k} (hz : z ∈ supported k k s) {x : α}
    (hx : x ∉ s) : z x = 0 := by
  by_contra h
  exact hx ((mem_supported k z).1 hz (mem_support_iff.2 h))

open Classical in
/-- A chain on a union is a chain on each part. -/
theorem exists_add_eq_of_mem_supported_union {z : α →₀ k} (hz : z ∈ supported k k (A ∪ B)) :
    ∃ a ∈ supported k k A, ∃ b ∈ supported k k B, a + b = z := by
  rw [supported_union, Submodule.mem_sup] at hz
  exact hz

/-- Differentials that agree on `s` are exact within it together. -/
theorem IsExactWithin.congr (h : IsExactWithin D s)
    (he : ∀ z ∈ supported k k s, ∀ x ∈ s, D z x = D' z x) : IsExactWithin D' s := by
  intro z hz hD
  obtain ⟨w, hw, hwz⟩ := h z hz fun x hx => (he z hz x hx).trans (hD x hx)
  exact ⟨w, hw, fun x hx => (he w hw x hx).symm.trans (hwz x hx)⟩

/-- Two parts that do not see one another are exact together. -/
theorem IsExactWithin.union_of_orthogonal (hA : IsExactWithin D A) (hB : IsExactWithin D B)
    (hAB : Disjoint A B) (h₁ : ∀ z ∈ supported k k A, ∀ x ∈ B, D z x = 0)
    (h₂ : ∀ z ∈ supported k k B, ∀ x ∈ A, D z x = 0) : IsExactWithin D (A ∪ B) := by
  intro z hz hD
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_eq_of_mem_supported_union hz
  obtain ⟨u, hu, hua⟩ := hA a ha fun x hx => by
    simpa [h₂ b hb x hx] using hD x (.inl hx)
  obtain ⟨v, hv, hvb⟩ := hB b hb fun x hx => by
    simpa [h₁ a ha x hx] using hD x (.inr hx)
  refine ⟨u + v, add_mem (supported_mono Set.subset_union_left hu)
    (supported_mono Set.subset_union_right hv), fun x hx => ?_⟩
  rcases hx with hx | hx
  · simp [h₂ v hv x hx, hua x hx,
      apply_eq_zero_of_mem_supported hb (hAB.notMem_of_mem_left hx)]
  · simp [h₁ u hu x hx, hvb x hx,
      apply_eq_zero_of_mem_supported ha (hAB.notMem_of_mem_right hx)]

/-- An extension of exact parts is exact. -/
theorem IsExactWithin.union (hA : IsExactWithin D A) (hB : IsExactWithin D B)
    (hAB : Disjoint A B) (hs : ∀ z ∈ supported k k (A ∪ B), D z ∈ supported k k (A ∪ B))
    (hsq : ∀ z, D (D z) = 0) (h : ∀ z ∈ supported k k B, ∀ x ∈ A, D z x = 0) :
    IsExactWithin D (A ∪ B) := by
  intro z hz hD
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_eq_of_mem_supported_union hz
  obtain ⟨u, hu, hua⟩ := hA a ha fun x hx => by
    simpa [h b hb x hx] using hD x (.inl hx)
  have hu' : u ∈ supported k k (A ∪ B) := supported_mono Set.subset_union_left hu
  have hr : a + b - D u ∈ supported k k B := by
    refine (mem_supported k _).2 fun x hx => ?_
    rcases (mem_supported k _).1 (sub_mem hz (hs u hu')) hx with hxA | hxB
    · refine absurd ?_ (mem_support_iff.1 hx)
      simp [hua x hxA, apply_eq_zero_of_mem_supported hb (hAB.notMem_of_mem_left hxA)]
    · exact hxB
  obtain ⟨v, hv, hvb⟩ := hB _ hr fun x hx => by
    simpa [map_sub, hsq] using hD x (.inr hx)
  refine ⟨u + v, add_mem hu' (supported_mono Set.subset_union_right hv), fun x hx => ?_⟩
  rcases hx with hx | hx
  · simp [h v hv x hx, hua x hx, apply_eq_zero_of_mem_supported hb (hAB.notMem_of_mem_left hx)]
  · simp [hvb x hx]

/-- A quotient of exact parts is exact. -/
theorem IsExactWithin.quotient (hs : IsExactWithin D (A ∪ B)) (hB : IsExactWithin D B)
    (hAB : Disjoint A B) (hsq : ∀ z, D (D z) = 0)
    (hcl : ∀ z ∈ supported k k (A ∪ B), D z ∈ supported k k (A ∪ B))
    (h : ∀ z ∈ supported k k B, ∀ x ∈ A, D z x = 0) : IsExactWithin D A := by
  intro z hz hD
  have hz' : z ∈ supported k k (A ∪ B) := supported_mono Set.subset_union_left hz
  have hDz : D z ∈ supported k k B := (mem_supported k _).2 fun x hx =>
    ((mem_supported k _).1 (hcl z hz') hx).resolve_left fun hxA =>
      mem_support_iff.1 hx (hD x hxA)
  obtain ⟨e, he, hez⟩ := hB _ hDz fun x _ => by simp [hsq]
  obtain ⟨w, hw, hwz⟩ := hs (z - e) (sub_mem hz' (supported_mono Set.subset_union_right he))
    fun x hx => by
      rcases hx with hx | hx
      · simp [hD x hx, h e he x hx]
      · simp [hez x hx]
  obtain ⟨u, hu, v, hv, rfl⟩ := exists_add_eq_of_mem_supported_union hw
  refine ⟨u, hu, fun x hx => ?_⟩
  simpa [h v hv x hx, apply_eq_zero_of_mem_supported he (hAB.notMem_of_mem_left hx)]
    using hwz x (.inl hx)

/-- A subobject is exact as soon as the sum and the quotient are. -/
theorem IsExactWithin.subobject (hs : IsExactWithin D (A ∪ B)) (hA : IsExactWithin D A)
    (hAB : Disjoint A B) (hsq : ∀ z, D (D z) = 0)
    (hcl : ∀ z ∈ supported k k (A ∪ B), D z ∈ supported k k (A ∪ B))
    (h : ∀ z ∈ supported k k B, ∀ x ∈ A, D z x = 0) : IsExactWithin D B := by
  intro z hz hD
  have hz' : z ∈ supported k k (A ∪ B) := supported_mono Set.subset_union_right hz
  obtain ⟨w, hw, hwz⟩ := hs z hz' fun x hx => hx.elim (fun hx => h z hz x hx) (hD x)
  obtain ⟨u, hu, v, hv, rfl⟩ := exists_add_eq_of_mem_supported_union hw
  obtain ⟨u', hu', hu'z⟩ := hA u hu fun x hx => by
    simpa [h v hv x hx, apply_eq_zero_of_mem_supported hz (hAB.notMem_of_mem_left hx)]
      using hwz x (.inl hx)
  have hu'' : u' ∈ supported k k (A ∪ B) := supported_mono Set.subset_union_left hu'
  refine ⟨u + v - D u', (mem_supported k _).2 fun x hx => ?_, fun x hx => ?_⟩
  · rcases (mem_supported k _).1 (sub_mem hw (hcl u' hu'')) hx with hxA | hxB
    · refine absurd ?_ (mem_support_iff.1 hx)
      simp [hu'z x hxA, apply_eq_zero_of_mem_supported hv (hAB.notMem_of_mem_left hxA)]
    · exact hxB
  · simpa [map_sub, hsq] using hwz x (.inr hx)

/-- **Composable connecting maps.** Let `D` extend `R` by the subobject `A`, and let `D'` extend
`A'` by the subobject `R`, agreeing with `D` on `R`, both exact.  If the connecting maps
`A' → R → A` compose to zero then `A` is exact. -/
theorem IsExactWithin.of_comp_eq_zero {A' R : Set α} (hD : IsExactWithin D (A ∪ R))
    (hD' : IsExactWithin D' (A' ∪ R)) (hAR : Disjoint A R)
    (hsq : ∀ z, D (D z) = 0)
    (hcl : ∀ z ∈ supported k k (A ∪ R), D z ∈ supported k k (A ∪ R))
    (hsub : ∀ z ∈ supported k k A, ∀ x ∈ R, D z x = 0)
    (hsub' : ∀ z ∈ supported k k R, ∀ x ∈ A', D' z x = 0)
    (hagree : ∀ z ∈ supported k k R, ∀ x ∈ R, D z x = D' z x)
    (hcomp : ∀ a ∈ supported k k A', ∀ f ∈ supported k k R, (∀ x ∈ R, f x = D' a x) →
      ∀ x ∈ A, D f x = 0) :
    IsExactWithin D A := by
  classical
  intro z hz hDz
  obtain ⟨w, hw, hwz⟩ := hD z (supported_mono Set.subset_union_left hz) fun x hx =>
    hx.elim (hDz x) (hsub z hz x)
  obtain ⟨a, ha, m, hm, rfl⟩ := exists_add_eq_of_mem_supported_union hw
  obtain ⟨w', hw', hwm⟩ := hD' m (supported_mono Set.subset_union_right hm) fun x hx => by
    rcases hx with hx | hx
    · exact hsub' m hm x hx
    · rw [← hagree m hm x hx]
      simpa [hsub a ha x hx, apply_eq_zero_of_mem_supported hz (hAR.notMem_of_mem_right hx)]
        using hwz x (.inr hx)
  obtain ⟨a', ha', m', hm', rfl⟩ := exists_add_eq_of_mem_supported_union hw'
  -- the part on `R` of the image of `a'`, and the part on `A` of the image of `m'`
  set f := (D' a').filter (· ∈ R) with hf
  set g := (D m').filter (· ∈ A) with hg
  have hf' : f ∈ supported k k R := by
    rw [mem_supported, hf, support_filter]; exact fun x hx => (Finset.mem_filter.1 hx).2
  have hg' : g ∈ supported k k A := by
    rw [mem_supported, hg, support_filter]; exact fun x hx => (Finset.mem_filter.1 hx).2
  have hm'' := hcl m' (supported_mono Set.subset_union_right hm')
  have hmeq : m = f + D m' - g := by
    ext x
    by_cases hxR : x ∈ R
    · have hxA := hAR.notMem_of_mem_right hxR
      simp [hf, hg, hxR, hxA, hagree m' hm' x hxR, ← hwm x (.inr hxR)]
    · rw [apply_eq_zero_of_mem_supported hm hxR]
      by_cases hxA : x ∈ A
      · simp [hf, hg, hxR, hxA]
      · simp [hf, hg, hxR, hxA,
          apply_eq_zero_of_mem_supported hm'' (by simp [hxA, hxR] : x ∉ A ∪ R)]
  refine ⟨a - g, sub_mem ha hg', fun x hx => ?_⟩
  have h0 := hwz x (.inl hx)
  rw [map_add, hmeq, map_sub, map_add, hsq] at h0
  simpa [hcomp a' ha' f hf' (fun y hy => by simp [hf, hy]) x hx, ← sub_eq_add_neg] using h0

end Finsupp
