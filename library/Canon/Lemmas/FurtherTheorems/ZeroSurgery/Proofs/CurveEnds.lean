/-
The ends of compact one-manifolds.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.CrossSum

/-!
# The ends of a compact one-manifold

A compact one-manifold has twice as many ends as its Euler characteristic, and at most two if it is
connected.

## Main results

* `Canon.ncard_eq_sum_components`
* `Canon.OneManifoldBoundary.exists_ncard_eq`
* `Canon.OneManifoldBoundary.ncard_le_two`
-/

noncomputable section

open Set

namespace Canon

/-- The number of points of a finite set is the sum over the components of the space. -/
theorem ncard_eq_sum_components {X : Type*} [TopologicalSpace X]
    (hfin : (range (connectedComponent : X → Set X)).Finite) {E : Set X} (hE : E.Finite) :
    E.ncard = ∑ C ∈ hfin.toFinset, (E ∩ C).ncard := by
  classical
  rw [ncard_eq_toFinset_card _ hE, Finset.card_eq_sum_card_fiberwise (f := connectedComponent)
    (t := hfin.toFinset) fun x _ => by simp]
  refine Finset.sum_congr rfl fun C hC => ?_
  obtain ⟨x, rfl⟩ := hfin.mem_toFinset.1 hC
  rw [ncard_eq_toFinset_card _ (hE.inter_of_left _)]
  congr 1
  ext y
  simp only [Finset.mem_filter, Finite.mem_toFinset, mem_inter_iff, and_congr_right_iff]
  exact fun _ => ⟨fun h => h ▸ mem_connectedComponent, fun h => (connectedComponent_eq h).symm⟩

namespace OneManifoldBoundary

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] {φ : Z → ℝ}

/-- A component is a circle without ends, or an arc with two ends. -/
private theorem exists_ncard_component (hZ : OneManifoldBoundary φ) (x : Z) :
    ∃ a : ℕ, a ≤ 1 ∧ HasEulerChar (connectedComponent x) a ∧
      ({y | φ y = 0} ∩ connectedComponent x).Finite ∧
      ({y | φ y = 0} ∩ connectedComponent x).ncard = 2 * a := by
  rcases hZ.arc_or_circle x with ⟨e, he⟩ | ⟨⟨ψ⟩, h0⟩
  · have : ContractibleSpace (Icc (0 : ℝ) 1) :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    have h2 : {y | φ y = 0} ∩ connectedComponent x =
        {(e ⟨0, by simp⟩).1, (e ⟨1, by simp⟩).1} := by
      ext y
      constructor
      · rintro ⟨hy0, hy⟩
        obtain ⟨t, ht⟩ := e.surjective ⟨y, hy⟩
        refine ((he t).1 (by rw [ht]; exact hy0)).imp (fun h => ?_) fun h => ?_
        · rw [show (⟨0, by simp⟩ : Icc (0 : ℝ) 1) = t from Subtype.ext h.symm, ht]
        · rw [show (⟨1, by simp⟩ : Icc (0 : ℝ) 1) = t from Subtype.ext h.symm, ht]
          rfl
      · rintro (rfl | rfl)
        · exact ⟨(he _).2 (.inl rfl), Subtype.coe_prop _⟩
        · exact ⟨(he _).2 (.inr rfl), Subtype.coe_prop _⟩
    refine ⟨1, le_rfl, by simpa using hasEulerChar_of_contractible.of_homeomorph e, ?_, ?_⟩
    · rw [h2]
      exact toFinite _
    · rw [h2, ncard_pair fun h => ?_]
      have := congrArg Subtype.val (e.injective (Subtype.ext h))
      norm_num at this
  · have h2 : {y | φ y = 0} ∩ connectedComponent x = ∅ :=
      eq_empty_of_forall_notMem fun y hy => (h0 y hy.2).ne' hy.1
    exact ⟨0, zero_le_one, by simpa using hasEulerChar_circle.of_homeomorph ψ.symm,
      by rw [h2]; exact finite_empty, by rw [h2, ncard_empty]⟩

/-- A compact one-manifold has twice as many ends as its Euler characteristic. -/
theorem exists_ncard_eq (hZ : OneManifoldBoundary φ) :
    {x | φ x = 0}.Finite ∧ ∃ a : ℕ, HasEulerChar Z a ∧ {x | φ x = 0}.ncard = 2 * a := by
  choose a ha1 ha hfin hcard using hZ.exists_ncard_component
  have hE : {x | φ x = 0}.Finite := by
    refine (hZ.finite_components.biUnion (t := fun C => {x | φ x = 0} ∩ C) ?_).subset
      fun x hx => mem_biUnion (mem_range_self x) ⟨hx, mem_connectedComponent⟩
    rintro _ ⟨x, rfl⟩
    exact hfin x
  have h2 (x) : ({y | φ y = 0} ∩ connectedComponent x).ncard / 2 = a x := by
    rw [hcard, Nat.mul_div_cancel_left _ two_pos]
  refine ⟨hE, ∑ C ∈ hZ.finite_components.toFinset, ({y | φ y = 0} ∩ C).ncard / 2, ?_, ?_⟩
  · rw [Nat.cast_sum]
    exact hasEulerChar_of_components hZ.finite_components
      (fun C => (({y | φ y = 0} ∩ C).ncard / 2 : ℕ)) fun x => by rw [h2]; exact ha x
  · rw [ncard_eq_sum_components hZ.finite_components hE, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hC => ?_
    obtain ⟨x, rfl⟩ := hZ.finite_components.mem_toFinset.1 hC
    rw [h2, hcard]

/-- A connected compact one-manifold has at most two ends. -/
theorem ncard_le_two [PreconnectedSpace Z] (hZ : OneManifoldBoundary φ) :
    {x | φ x = 0}.ncard ≤ 2 := by
  rcases isEmpty_or_nonempty Z with h | ⟨⟨x⟩⟩
  · simp [eq_empty_of_isEmpty]
  · obtain ⟨a, ha, -, -, h⟩ := hZ.exists_ncard_component x
    rw [PreconnectedSpace.connectedComponent_eq_univ, inter_univ] at h
    omega

end OneManifoldBoundary

end Canon

end
