import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.NoetherianSpace

/-!
# Stratifications

A Noetherian space has arbitrarily fine stratifications into irreducible subsets. The strata can
have every property that holds on all small open parts of every irreducible closed subset.

## Main definitions

* `FurtherNotions.WebsterWilliamson.IsStratification`

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isStratification`: stratifications with such a property.
* `FurtherNotions.WebsterWilliamson.IsStratification.exists_finer`: every stratification has a finer one
  with such a property.
-/

open Set TopologicalSpace

namespace FurtherNotions.WebsterWilliamson

variable {X : Type*} [TopologicalSpace X]

/-- A stratification of a space is a finite partition into locally closed subsets, the strata, such
that the closure of each stratum is a union of strata. -/
structure IsStratification (P : Set (Set X)) : Prop where
  finite : P.Finite
  exists_mem (x : X) : ∃ s ∈ P, x ∈ s
  eq_of_mem {s t : Set X} (hs : s ∈ P) (ht : t ∈ P) {x : X} (hx : x ∈ s) (hx' : x ∈ t) : s = t
  isLocallyClosed {s : Set X} (hs : s ∈ P) : IsLocallyClosed s
  subset_closure {s t : Set X} (hs : s ∈ P) (ht : t ∈ P) (h : (t ∩ closure s).Nonempty) :
    t ⊆ closure s

/-- A nonempty open part of an irreducible subset is irreducible. -/
theorem isIrreducible_inter {Z U : Set X} (hZ : IsIrreducible Z) (hU : IsOpen U)
    (h : (Z ∩ U).Nonempty) : IsIrreducible (Z ∩ U) :=
  ⟨h, fun u v hu hv ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩ ↦ by
    obtain ⟨z, hz, hzu, hzv⟩ := hZ.2 _ _ (hU.inter hu) (hU.inter hv) ⟨x, hx.1, hx.2, hxu⟩
      ⟨y, hy.1, hy.2, hyv⟩
    exact ⟨z, ⟨hz, hzu.1⟩, hzu.2, hzv.2⟩⟩

variable [NoetherianSpace X] {p : Set X → Prop}

/-- Let a property hold on all small open parts of every irreducible closed subset. Finitely many
closed subsets are unions of strata of a stratification into irreducible subsets with this
property. -/
theorem exists_isStratification
    (hp : ∀ Z : Set X, IsClosed Z → IsIrreducible Z → ∃ W, IsOpen W ∧ (Z ∩ W).Nonempty ∧
      ∀ W' ⊆ W, IsOpen W' → (Z ∩ W').Nonempty → p (Z ∩ W')) {C : Set (Set X)} (hC : C.Finite)
    (h : ∀ Z ∈ C, IsClosed Z) : ∃ Q, IsStratification Q ∧ (∀ s ∈ Q, IsIrreducible s ∧ p s) ∧
      ∀ Z ∈ C, ∀ s ∈ Q, (s ∩ Z).Nonempty → s ⊆ Z := by
  suffices key : ∀ (A : Closeds X) (C : Set (Set X)), C.Finite → (∀ Z ∈ C, IsClosed Z) →
      ∃ Q : Set (Set X), Q.Finite ∧ (∀ s ∈ Q, s ⊆ A ∧ IsLocallyClosed s ∧ IsIrreducible s ∧ p s) ∧
        (∀ x ∈ A, ∃ s ∈ Q, x ∈ s) ∧ (∀ s ∈ Q, ∀ t ∈ Q, (t ∩ s).Nonempty → s = t) ∧
        (∀ s ∈ Q, ∀ t ∈ Q, (t ∩ closure s).Nonempty → t ⊆ closure s) ∧
        ∀ Z ∈ C, ∀ s ∈ Q, (s ∩ Z).Nonempty → s ⊆ Z by
    obtain ⟨Q, h₁, h₂, h₃, h₄, h₅, h₆⟩ := key ⊤ C hC h
    exact ⟨Q, ⟨h₁, fun x ↦ h₃ x trivial, fun hs ht x hx hx' ↦ h₄ _ hs _ ht ⟨x, hx', hx⟩,
      fun hs ↦ (h₂ _ hs).2.1, fun hs ht ↦ h₅ _ hs _ ht⟩, fun s hs ↦ (h₂ s hs).2.2, h₆⟩
  intro A
  induction A using WellFoundedLT.induction with | ind A ih
  intro C hC h
  obtain hA | hA := (A : Set X).eq_empty_or_nonempty
  · exact ⟨∅, finite_empty, by simp, fun x hx ↦ (hA.le hx).elim, by simp, by simp, by simp⟩
  obtain ⟨I, hI, hcl, hirr, hsup⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible A.isClosed
  obtain ⟨Z, hZ, hmax⟩ := hI.exists_maximalFor id I (by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h, hsup] at hA)
  have hf : ({Y ∈ I ∪ C | ¬ Z ⊆ Y}).Finite := (hI.union hC).subset (sep_subset _ _)
  have hfc : ∀ Y ∈ {Y ∈ I ∪ C | ¬ Z ⊆ Y}, IsClosed Y := fun Y hY ↦ hY.1.elim (hcl Y) (h Y)
  obtain ⟨W, hW, ⟨w, hwZ, hwW⟩, hpW⟩ := hp Z (hcl Z hZ) (hirr Z hZ)
  let U := (⋃₀ {Y ∈ I ∪ C | ¬ Z ⊆ Y})ᶜ
  have hU : IsOpen U := (sUnion_eq_biUnion ▸ hf.isClosed_biUnion hfc).isOpen_compl
  have hZU : (Z ∩ U).Nonempty := by
    by_contra h'
    obtain ⟨Y, hY, hZY⟩ := isIrreducible_iff_sUnion_isClosed.1 (hirr Z hZ) hf.toFinset
      (fun Y hY ↦ hfc Y (hf.mem_toFinset.1 hY)) (by
        rw [hf.coe_toFinset]
        exact fun x hx ↦ by_contra fun hx' ↦ h' ⟨x, hx, hx'⟩)
    exact (hf.mem_toFinset.1 hY).2 hZY
  obtain ⟨z, hzZ, hzV⟩ := (hirr Z hZ).2 _ _ hU hW hZU ⟨w, hwZ, hwW⟩
  have hV := hU.inter hW
  have hZA : Z ⊆ A := hsup ▸ subset_sUnion_of_mem hZ
  have hAV : ∀ x ∈ A, x ∈ U → x ∈ Z := fun x hx hxU ↦ by
    obtain ⟨Y, hY, hxY⟩ : x ∈ ⋃₀ I := hsup ▸ hx
    exact hmax hY (by_contra fun h ↦ hxU ⟨Y, ⟨.inl hY, h⟩, hxY⟩) hxY
  let B : Closeds X := ⟨A ∩ (U ∩ W)ᶜ, A.isClosed.inter hV.isClosed_compl⟩
  have hB : B < A := lt_of_le_of_ne (fun x hx ↦ hx.1) fun h ↦
    (h.ge (hZA hzZ) : z ∈ (A : Set X) ∩ (U ∩ W)ᶜ).2 hzV
  obtain ⟨Q, h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih B hB (insert Z C) (hC.insert Z)
    (forall_mem_insert.2 ⟨hcl Z hZ, h⟩)
  have hdis {s} (hs : s ∈ Q) {x} (hx : x ∈ s) : x ∉ U ∩ W := ((h₂ s hs).1 hx).2
  refine ⟨insert (Z ∩ (U ∩ W)) Q, h₁.insert _, forall_mem_insert.2 ⟨⟨inter_subset_left.trans hZA,
    ⟨_, Z, hV, hcl Z hZ, inter_comm _ _⟩, isIrreducible_inter (hirr Z hZ) hV ⟨z, hzZ, hzV⟩,
      hpW _ inter_subset_right hV ⟨z, hzZ, hzV⟩⟩,
    fun s hs ↦ ⟨(h₂ s hs).1.trans inter_subset_left, (h₂ s hs).2⟩⟩, fun x hx ↦ ?_, ?_, ?_,
    fun Y hY ↦ forall_mem_insert.2 ⟨fun ⟨x, hx, hxY⟩ ↦ inter_subset_left.trans
      (by_contra fun h' ↦ hx.2.1 ⟨Y, ⟨.inr hY, h'⟩, hxY⟩), h₆ Y (mem_insert_of_mem _ hY)⟩⟩
  · by_cases hxV : x ∈ U ∩ W
    · exact ⟨_, mem_insert _ _, hAV x hx hxV.1, hxV⟩
    · obtain ⟨s, hs, hxs⟩ := h₃ x ⟨hx, hxV⟩
      exact ⟨s, mem_insert_of_mem _ hs, hxs⟩
  · rintro s (rfl | hs) t (rfl | ht) ⟨x, hxt, hxs⟩
    · rfl
    · exact (hdis ht hxt hxs.2).elim
    · exact (hdis hs hxs hxt.2).elim
    · exact h₄ s hs t ht ⟨x, hxt, hxs⟩
  · rintro s (rfl | hs) t (rfl | ht) ⟨x, hxt, hx⟩
    · exact subset_closure
    · have hxZ := closure_minimal inter_subset_left (hcl Z hZ) hx
      exact (h₆ Z (mem_insert _ _) t ht ⟨x, hxt, hxZ⟩).trans
        (subset_closure_inter_of_isPreirreducible_of_isOpen (hirr Z hZ).2 hV ⟨z, hzZ, hzV⟩)
    · exact ((closure_minimal (h₂ s hs).1 B.isClosed hx).2 hxt.2).elim
    · exact h₅ s hs t ht ⟨x, hxt, hx⟩

/-- Every stratification has a finer one into irreducible subsets with a property that holds on all
small open parts of every irreducible closed subset. -/
theorem IsStratification.exists_finer
    (hp : ∀ Z : Set X, IsClosed Z → IsIrreducible Z → ∃ W, IsOpen W ∧ (Z ∩ W).Nonempty ∧
      ∀ W' ⊆ W, IsOpen W' → (Z ∩ W').Nonempty → p (Z ∩ W')) {P : Set (Set X)}
    (hP : IsStratification P) : ∃ Q, IsStratification Q ∧ (∀ s ∈ Q, ∃ t ∈ P, s ⊆ t) ∧
      ∀ s ∈ Q, IsIrreducible s ∧ p s := by
  obtain ⟨Q, hQ, hpQ, h⟩ := exists_isStratification hp
    (C := closure '' P ∪ (fun t ↦ closure t \ t) '' P)
    ((hP.finite.image _).union (hP.finite.image _)) (by
      rintro _ (⟨t, -, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact isClosed_closure
      · exact isOpen_compl_iff.1 (isLocallyClosed_iff_isOpen_coborder.1 (hP.isLocallyClosed ht)))
  refine ⟨Q, hQ, fun s hs ↦ ?_, hpQ⟩
  obtain ⟨x, hx⟩ := (hpQ s hs).1.1
  obtain ⟨t, ht, hxt⟩ := hP.exists_mem x
  refine ⟨t, ht, fun y hy ↦ by_contra fun hyt ↦ ?_⟩
  have h₁ := h _ (.inl ⟨t, ht, rfl⟩) s hs ⟨x, hx, _root_.subset_closure hxt⟩
  exact (h _ (.inr ⟨t, ht, rfl⟩) s hs ⟨y, hy, h₁ hy, hyt⟩ hx).2 hxt

end FurtherNotions.WebsterWilliamson
