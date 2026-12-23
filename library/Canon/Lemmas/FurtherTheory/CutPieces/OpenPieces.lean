/-
What is left of a closed surface when it is cut along disjoint curves.
-/
import Canon.Lemmas.FurtherTheory.CutPieces.ClosedPieces
import Canon.Lemmas.FurtherTheory.CutPieces.Collapse
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.TorusType

/-!
# The pieces of a cut surface

## Main results

* `FurtherTheory.CutPieces.exists_pieces`: the complement of the cores of `k` disjoint annuli in a
  closed surface of genus `g` is a disjoint union of open surfaces of types `(h j, 0, n j)`; the
  numbers `n j` add up to `2 k` and the numbers `1 - h j` to `1 - g + k`.
-/

open Set Function Topology

noncomputable section

namespace FurtherTheory.CutPieces

open Surface

/-- The interior of a compact surface in a surface without boundary is an open surface. -/
theorem isOfType_interior {X : Type*} [TopologicalSpace X] (hX : ∀ x : X, IsPlanarAt x)
    {K : Set X} {h n : ℕ} (hK : IsOfType ↥K h n 0) : IsOfType ↥(interior K) h 0 n := by
  rw [← image_isPlanarAt_eq_interior fun x _ => hX x]
  exact hK.setOf_isPlanarAt.of_homeomorph (IsEmbedding.subtypeVal.homeomorphImage _)

/-- **The pieces of a cut surface.**  The complement of the cores of `k` disjoint annuli in a closed
surface of genus `g` is a finite disjoint union of open surfaces of types `(h j, 0, n j)`.  The
numbers `n j` of ends add up to `2 k` and the numbers `1 - h j` to `1 - g + k`. -/
theorem exists_pieces {S : Type*} [TopologicalSpace S] {g : ℕ} (hS : IsOfType S g 0 0)
    {ι : Type*} [Finite ι] {b : ι → Circle × ℝ → S} (hb : ∀ i, IsOpenEmbedding (b i))
    (hd : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) :
    ∃ (J : Type) (_ : Fintype J) (K : J → Set S) (h n : J → ℕ),
      (∀ j, IsOpen (K j)) ∧ Pairwise (Disjoint on K) ∧
      ⋃ j, K j = (⋃ i, range fun z : Circle => b i (z, 0))ᶜ ∧
      (∀ j, IsOfType ↥(K j) (h j) 0 (n j)) ∧
      ∑ j, n j = 2 * Nat.card ι ∧ ∑ j, (1 - h j : ℤ) = 1 - g + Nat.card ι := by
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hS (isOfType_of_homeomorph_standard (.refl _))
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  let b' : ι → Circle × ℝ → standard g := fun i => e ∘ b i
  have hb' : ∀ i, IsOpenEmbedding (b' i) := fun i => e.isOpenEmbedding.comp (hb i)
  have hd' : Pairwise fun i j => Disjoint (range (b' i)) (range (b' j)) := fun i j hij => by
    change Disjoint (range (e ∘ b i)) (range (e ∘ b j))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff e.injective).2 (hd hij)
  obtain ⟨J, hJ, K, h, n, hK, hKd, hKu, hKt, hn, hh⟩ := exists_closedPieces hb' hd'
  obtain ⟨φ⟩ := nonempty_homeomorph_compl_cores hb' hd'
  set Q : Set (standard g) := (⋃ i, b' i '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ with hQ
  have hX : ∀ x : standard g, IsPlanarAt x := fun x => StandardModel.exists_chart g x
  have hQo : IsOpen Q := (isClosed_iUnion_of_finite fun i =>
    ((isCompact_univ.prod isCompact_Icc).image (hb' i).continuous).isClosed).isOpen_compl
  have hint : ⋃ j, interior (K j) = Q := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨j, hx⟩ hxQ
      obtain ⟨i, hxi⟩ := mem_iUnion.1 hxQ
      have hcl : x ∈ closure (b' i '' (univ ×ˢ Ioo (-1 : ℝ) 1)) := by
        refine image_closure_subset_closure_image (hb' i).continuous ?_
        rwa [closure_prod_eq, closure_univ, closure_Ioo (by norm_num)]
      obtain ⟨y, hy, hyi⟩ := mem_closure_iff.1 hcl _ isOpen_interior hx
      have hyK : y ∈ ⋃ j, K j := mem_iUnion.2 ⟨j, interior_subset hy⟩
      rw [hKu] at hyK
      exact hyK (mem_iUnion.2 ⟨i, hyi⟩)
    · intro hx
      have hxK : x ∈ ⋃ j, K j := by
        rw [hKu]
        refine fun h => hx ?_
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨i, image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) hi⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hxK
      refine ⟨j, mem_interior.2 ⟨Q ∩ (⋃ i : {i // i ≠ j}, K i)ᶜ, ?_, hQo.inter
        (isClosed_iUnion_of_finite fun i : {i // i ≠ j} => hK i).isOpen_compl, hx, fun h => ?_⟩⟩
      · rintro y ⟨hyQ, hy⟩
        have hyK : y ∈ ⋃ j, K j := by
          rw [hKu]
          refine fun h => hyQ ?_
          obtain ⟨i, hi⟩ := mem_iUnion.1 h
          exact mem_iUnion.2 ⟨i, image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) hi⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 hyK
        by_cases hij : i = j
        · exact hij ▸ hi
        · exact absurd (mem_iUnion.2 ⟨⟨i, hij⟩, hi⟩) hy
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hKd i.2) hi hj
  have hUo : IsOpen (⋃ i, range fun z : Circle => b' i (z, 0))ᶜ :=
    (isClosed_iUnion_of_finite fun i => (isCompact_range
      ((hb' i).continuous.comp (by fun_prop : Continuous fun z : Circle => (z, (0 : ℝ))))).isClosed)
      |>.isOpen_compl
  let ψ : ↥Q → S := fun x => e.symm (φ x)
  have hψ : IsOpenEmbedding ψ :=
    e.symm.isOpenEmbedding.comp (hUo.isOpenEmbedding_subtypeVal.comp φ.isOpenEmbedding)
  refine ⟨J, hJ, fun j => ψ '' (Subtype.val ⁻¹' interior (K j)), h, n, fun j => ?_,
    fun i j hij => ?_, ?_, fun j => ?_, hn, hh⟩
  · exact hψ.isOpenMap _ (isOpen_interior.preimage continuous_subtype_val)
  · exact (disjoint_image_iff hψ.injective).2
      (((hKd hij).mono interior_subset interior_subset).preimage _)
  · rw [← image_iUnion, ← preimage_iUnion, hint, Subtype.coe_preimage_self, image_univ]
    have hU : ∀ y, y ∈ (⋃ i, range fun z : Circle => b i (z, 0))ᶜ ↔
        e y ∈ (⋃ i, range fun z : Circle => b' i (z, 0))ᶜ := fun y => by
      simp only [mem_compl_iff, mem_iUnion, mem_range, b', comp_apply, e.injective.eq_iff]
    ext y
    rw [hU]
    constructor
    · rintro ⟨x, rfl⟩
      simp only [ψ, e.apply_symm_apply]
      exact (φ x).2
    · intro hy
      exact ⟨φ.symm ⟨e y, hy⟩, by simp [ψ]⟩
  · have h1 : Subtype.val '' (Subtype.val ⁻¹' interior (K j) : Set ↥Q) = interior (K j) := by
      rw [Subtype.image_preimage_coe, inter_eq_right, ← hint]
      exact subset_iUnion (fun j => interior (K j)) j
    exact (isOfType_interior hX (hKt j)).of_homeomorph <| (Homeomorph.setCongr h1.symm).trans <|
      (IsEmbedding.subtypeVal.homeomorphImage _).symm.trans (hψ.isEmbedding.homeomorphImage _)

end FurtherTheory.CutPieces

end
