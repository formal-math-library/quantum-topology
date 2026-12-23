/-
The compact part of a bordism, to which the bordism is homotopy equivalent.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Basic
import Canon.Lemmas.Topology.OpenEnds

/-!
# The compact part of a bordism

A bordism deforms into the complement of its ends beyond the times `-1` and `1`.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.exists_homotopyEquiv`: an embedding onto this complement is
  a homotopy equivalence.
-/

open Function Set Topology

namespace FurtherProofs.InstantonKnot.Bordism

variable {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
  (X : Bordism N N')

/-- **The compact part of a bordism**: the bordism deforms into the complement of its ends beyond
the times `-1` and `1`. -/
theorem deformsInto_compl : DeformsInto univ
    ((⋃ i, X.incoming i '' {p | p.1 < -1}) ∪ ⋃ k, X.outgoing k '' {p | 1 < p.1})ᶜ := by
  have hi (i : ι) : Prod.fst ⁻¹' Iic (-1) ⊆ (X.incoming i).source := fun p (hp : p.1 ≤ -1) => by
    rw [X.source_incoming]
    exact hp.trans_lt neg_one_lt_zero
  have hk (k : κ) : Prod.fst ⁻¹' Ici 1 ⊆ (X.outgoing k).source := fun p (hp : 1 ≤ p.1) => by
    rw [X.source_outgoing]
    exact one_pos.trans_le hp
  let E : ι ⊕ κ → Set X.Space := Sum.elim (fun i => X.incoming i '' (Prod.fst ⁻¹' Iic (-1)))
    fun k => X.outgoing k '' (Prod.fst ⁻¹' Ici 1)
  let U : ι ⊕ κ → Set X.Space := Sum.elim
    (fun i => X.incoming i '' (Prod.fst ⁻¹' (Iic (-1) \ {-1})))
    fun k => X.outgoing k '' (Prod.fst ⁻¹' (Ici 1 \ {1}))
  have hU : ∀ j, IsOpen (U j) := by
    rintro (i | k)
    · refine ((X.incoming i).isOpen_image_iff_of_subset_source
        ((preimage_mono sdiff_subset).trans (hi i))).2 ?_
      rw [Iic_sdiff_right]
      exact isOpen_Iio.preimage continuous_fst
    · refine ((X.outgoing k).isOpen_image_iff_of_subset_source
        ((preimage_mono sdiff_subset).trans (hk k))).2 ?_
      rw [Ici_sdiff_left]
      exact isOpen_Ioi.preimage continuous_fst
  have hE (j : ι ⊕ κ) : E j ⊆ Sum.elim (fun i => (X.incoming i).target)
      (fun k => (X.outgoing k).target) j := by
    rcases j with i | k
    · exact (image_mono (hi i)).trans (X.incoming i).image_source_eq_target.le
    · exact (image_mono (hk k)).trans (X.outgoing k).image_source_eq_target.le
  have h := deformsInto_compl_iUnion (Sum.rec X.isClosed_incoming X.isClosed_outgoing) hU
    (Sum.rec (fun i => image_mono (preimage_mono sdiff_subset))
      fun k => image_mono (preimage_mono sdiff_subset))
    (fun j j' hj => (X.disjoint hj).mono (hE j) (hE j'))
    (Sum.rec (fun i => deformsInto_image_slice (convex_Iic _) self_mem_Iic (hi i))
      fun k => deformsInto_image_slice (convex_Ici _) self_mem_Ici (hk k))
  simp only [U, iUnion_sum, Sum.elim_inl, Sum.elim_inr, Iic_sdiff_right, Ici_sdiff_left] at h
  exact h

/-- An embedding onto the complement of the ends beyond the times `-1` and `1` is a homotopy
equivalence. -/
theorem exists_homotopyEquiv {W : Type*} [TopologicalSpace W] {f : W → X.Space}
    (hf : IsEmbedding f) (hr : range f =
      ((⋃ i, X.incoming i '' {p | p.1 < -1}) ∪ ⋃ k, X.outgoing k '' {p | 1 < p.1})ᶜ) :
    ∃ e : ContinuousMap.HomotopyEquiv W X.Space, ⇑e = f := by
  obtain ⟨e, he⟩ := X.deformsInto_compl.exists_homotopyEquiv (subset_univ _)
  exact ⟨((hf.toHomeomorph.trans (Homeomorph.setCongr hr)).toHomotopyEquiv.trans e).trans
    (Homeomorph.Set.univ X.Space).toHomotopyEquiv,
    funext fun w => congrArg Subtype.val (DFunLike.congr_fun he _)⟩

end FurtherProofs.InstantonKnot.Bordism
