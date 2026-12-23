/-
Pieces of products, and first facts on fibred and characteristic submanifolds.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.FibredComponents
import Canon.Lemmas.FurtherTheory.Manifold3.ProductBundle

/-!
# Fibred pieces of products

In the product of a surface and an interval, the part over a compact set is an interval bundle piece
for the two ends.  A union of disjoint fibred submanifolds is fibred, a connected set is
irredundant, and if the whole of a connected manifold is fibred, it is the characteristic
submanifold, the only one.

## Main results

* `FurtherTheory.isIntervalBundlePiece_over`.
* `FurtherTheory.isFibredSubmanifold_union`.
* `FurtherTheory.isIsotopicInto_compl`.
* `FurtherTheory.isCharacteristicSubmanifold_iff_eq_univ`.
* `FurtherTheory.surjective_components`.
-/

open Set Topology TopManifold Manifold3

namespace FurtherTheory

/-- The product over a compact set is an interval bundle piece. -/
theorem isIntervalBundlePiece_over {F : Type*} [TopologicalSpace F] [T2Space F] {A : Set F}
    (hA : IsCompact A) :
    IsIntervalBundlePiece {p : F × unitInterval | p.2 = 0 ∨ p.2 = 1} {p | p.1 ∈ A} :=
  exists_intervalBundle_over hA rfl

/-! ### Fibred submanifolds -/

variable {M : Type*} [TopologicalSpace M] {P A B C : Set M}

/-- A closed and open connected piece is a fibred submanifold without frontier. -/
theorem isFibredSubmanifold_of_isClopen (hA : IsClopen A) (hc : IsPreconnected A)
    (h : A.Nonempty → IsIntervalBundlePiece P A ∨ IsSeifertPiece P A) :
    IsFibredSubmanifold P A := by
  refine ⟨hA.1, by rw [hA.2.interior_eq, hA.1.closure_eq], fun x hx => ?_, ∅, by simp, by simp,
    by simpa using hA.frontier_eq⟩
  rw [Subset.antisymm (connectedComponentIn_subset _ _)
    (hc.subset_connectedComponentIn hx subset_rfl)]
  exact h ⟨x, hx⟩

/-- If the whole of a connected manifold is fibred, it is one piece. -/
theorem isPiece_univ [PreconnectedSpace M] [Nonempty M] (h : IsFibredSubmanifold P univ) :
    IsIntervalBundlePiece P univ ∨ IsSeifertPiece P univ := by
  have h1 := h.2.2.1 (Classical.arbitrary M) trivial
  rwa [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at h1

/-- The frontier of the union of two disjoint closed sets is that of both. -/
theorem frontier_union_of_disjoint (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) :
    frontier (A ∪ B) = frontier A ∪ frontier B := by
  have key : ∀ {A B : Set M}, IsClosed A → IsClosed B → Disjoint A B →
      frontier A ⊆ frontier (A ∪ B) := fun {A B} hA hB hd x hx =>
    ⟨closure_mono subset_union_left hx.1, fun h => hx.2 (interior_maximal
      (fun y hy => (interior_subset hy.1).resolve_right hy.2) (isOpen_interior.sdiff hB)
      ⟨h, disjoint_left.1 hd (hA.frontier_subset hx)⟩)⟩
  refine Subset.antisymm ((frontier_union_subset A B).trans
    (union_subset_union inter_subset_left inter_subset_right))
    (union_subset (key hA hB hd) (union_comm B A ▸ key hB hA hd.symm))

/-- Disjoint fibred submanifolds have a fibred union. -/
theorem isFibredSubmanifold_union (hA : IsFibredSubmanifold P A) (hB : IsFibredSubmanifold P B)
    (hd : Disjoint A B) : IsFibredSubmanifold P (A ∪ B) := by
  classical
  have key : ∀ {A B : Set M}, IsClosed A → IsClosed B → Disjoint A B → ∀ x ∈ A,
      connectedComponentIn (A ∪ B) x = connectedComponentIn A x := fun {A B} hA hB hd x hx => by
    refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (Or.inl hx)) ?_) (connectedComponentIn_mono x subset_union_left)
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
      A B hA hB (connectedComponentIn_subset _ _)
      (by rw [hd.inter_eq, inter_empty])).resolve_right fun h => ?_
    exact disjoint_left.1 hd hx (h (mem_connectedComponentIn (Or.inl hx)))
  have hfr := frontier_union_of_disjoint hA.1 hB.1 hd
  obtain ⟨hA1, hA2, hA3, 𝒜, hA4, hA5, hA6⟩ := hA
  obtain ⟨hB1, hB2, hB3, ℬ, hB4, hB5, hB6⟩ := hB
  have hsub𝒜 : ∀ K ∈ 𝒜, K ⊆ A := fun K hK =>
    ((subset_biUnion_of_mem (u := fun K => K) hK).trans hA6.symm.subset).trans hA1.frontier_subset
  have hsubℬ : ∀ K ∈ ℬ, K ⊆ B := fun K hK =>
    ((subset_biUnion_of_mem (u := fun K => K) hK).trans hB6.symm.subset).trans hB1.frontier_subset
  refine ⟨hA1.union hB1, ?_, fun x hx => ?_, 𝒜 ∪ ℬ, fun K hK => ?_, ?_, ?_⟩
  · exact Subset.antisymm (closure_minimal interior_subset (hA1.union hB1)) (union_subset
      (hA2.symm.subset.trans (closure_mono (interior_mono subset_union_left)))
      (hB2.symm.subset.trans (closure_mono (interior_mono subset_union_right))))
  · rcases hx with hx | hx
    · rw [key hA1 hB1 hd x hx]; exact hA3 x hx
    · rw [union_comm, key hB1 hA1 hd.symm x hx]; exact hB3 x hx
  · exact (Finset.mem_union.1 hK).elim (hA4 K) (hB4 K)
  · rw [Finset.coe_union, pairwiseDisjoint_union]
    exact ⟨hA5, hB5, fun K hK L hL _ => hd.mono (hsub𝒜 K hK) (hsubℬ L hL)⟩
  · rw [Finset.set_biUnion_union, ← hA6, ← hB6, hfr]

/-! ### Isotopies -/

/-- The identity moves a set into a larger one. -/
theorem isIsotopicInto_of_subset (h : A ⊆ B) : IsIsotopicInto P A B :=
  ⟨fun _ => Homeomorph.refl _, continuous_snd, rfl, fun _ => by simp, by simpa using h⟩

/-- The inverse isotopy moves the rest of the larger set out of the smaller one. -/
theorem isIsotopicInto_compl [CompactSpace M] [T2Space M] (h : IsIsotopicInto P A B) :
    IsIsotopicInto P (closure Bᶜ) (closure Aᶜ) := by
  obtain ⟨f, hf, h0, hP, hAB⟩ := h
  let e : unitInterval × M ≃ unitInterval × M :=
    { toFun := fun p => (p.1, f p.1 p.2)
      invFun := fun p => (p.1, (f p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have he : Continuous e := continuous_fst.prodMk hf
  refine ⟨fun t => (f t).symm, continuous_snd.comp he.homeoOfEquivCompactToT2.symm.continuous,
    by simp only [h0]; rfl, fun t => ?_, ?_⟩
  · conv_lhs => rw [← hP t]
    rw [← image_comp, (f t).symm_comp_self, image_id]
  · rw [(f 1).symm.image_closure, (f 1).symm.image_compl]
    refine closure_mono (compl_subset_compl.2 fun x hx => ⟨f 1 x, hAB ⟨x, hx, rfl⟩, ?_⟩)
    simp

/-- A connected set cannot move into the union of none of its components. -/
theorem isIrredundant_of_isPreconnected (hC : IsPreconnected C) : IsIrredundant P C :=
  fun x hx ⟨_f, _, _, _, hf⟩ =>
    (hf ⟨x, hx, rfl⟩).2 (hC.subset_connectedComponentIn hx subset_rfl (hf ⟨x, hx, rfl⟩).1)

/-- If the whole of a connected manifold is fibred, then it is the characteristic submanifold, and
the only one. -/
theorem isCharacteristicSubmanifold_iff_eq_univ [PreconnectedSpace M] (hP : IsIncompressiblePair P)
    (hM : Nonempty M → IsIntervalBundlePiece P univ ∨ IsSeifertPiece P univ) :
    IsCharacteristicSubmanifold P C ↔ C = univ := by
  have hu : IsFibredSubmanifold P univ := isFibredSubmanifold_of_isClopen isClopen_univ
    isPreconnected_univ fun h => hM ⟨h.some⟩
  refine ⟨fun hC => ?_, fun h => ?_⟩
  · obtain ⟨f, -, -, -, hf⟩ := hC.2.2.2 univ hu
    rwa [image_univ, (f 1).surjective.range_eq, univ_subset_iff] at hf
  · subst h
    exact ⟨hP, hu, ⟨isIrredundant_of_isPreconnected isPreconnected_univ,
      SkeinStructure.Guts.isFull_of_isClopen isClopen_univ⟩,
      fun _ _ => isIsotopicInto_of_subset (subset_univ _)⟩

/-- If there are no essential annuli and the whole of a connected manifold is not fibred, then the
characteristic submanifold is empty. -/
theorem isCharacteristicSubmanifold_iff_eq_empty [PreconnectedSpace M] [Nonempty M]
    (hP : IsIncompressiblePair P) (hA : ∀ A, ¬ IsEssentialAnnulus P A)
    (hI : ¬ IsIntervalBundlePiece P univ) (hS : ¬ IsSeifertPiece P univ) :
    IsCharacteristicSubmanifold P C ↔ C = ∅ := by
  have key : ∀ C, IsFibredSubmanifold P C → C = ∅ := fun C hC => by
    have h0 : frontier C = ∅ := by
      obtain ⟨𝒜, h𝒜, -, hfr⟩ := hC.2.2.2
      refine hfr.trans <| eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨A, hA', -⟩ := mem_iUnion₂.1 hx
      exact hA A (h𝒜 A hA')
    refine (isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2 h0)).resolve_right fun hu => ?_
    subst hu
    exact (isPiece_univ hC).elim hI hS
  refine ⟨fun hC => key C hC.2.1, fun h => ?_⟩
  subst h
  exact ⟨hP, isFibredSubmanifold_of_isClopen isClopen_empty isPreconnected_empty
      fun h => h.ne_empty rfl |>.elim,
    ⟨isIrredundant_of_isPreconnected isPreconnected_empty,
      SkeinStructure.Guts.isFull_of_isClopen isClopen_empty⟩,
    fun C' hC' => isIsotopicInto_of_subset (key C' hC').subset⟩

/-- An isotopy taking one characteristic submanifold into another reaches every component of the
second. -/
theorem surjective_components {C₂ : Set M}
    (hC : IsCharacteristicSubmanifold P C) (hC₂ : IsCharacteristicSubmanifold P C₂)
    {f : unitInterval → M ≃ₜ M} (hf : Continuous fun p : unitInterval × M => f p.1 p.2)
    (h0 : f 0 = Homeomorph.refl M) (hP : ∀ t, f t '' P = P) (hfC : MapsTo (f 1) C C₂) :
    Function.Surjective ((f 1).continuous.restrict hfC).connectedComponentsMap := by
  intro a
  obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe a
  by_contra hno
  refine hC₂.2.2.1.1 x hx (SkeinStructure.Guts.isIsotopicInto_trans (hC.2.2.2 _ hC₂.2.1)
    ⟨f, hf, h0, hP, ?_⟩)
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨hfC hy, fun hc => hno ⟨(⟨y, hy⟩ : ↥C), ?_⟩⟩
  rw [connectedComponentIn_eq_image hx] at hc
  obtain ⟨z, hz, e⟩ := hc
  obtain rfl : z = ⟨f 1 y, hfC hy⟩ := Subtype.ext e
  exact ConnectedComponents.coe_eq_coe'.2 hz

end FurtherTheory
