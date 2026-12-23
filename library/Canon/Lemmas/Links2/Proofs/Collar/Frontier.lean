import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.InnerSide
import Canon.Published2.HalfCollar.Topological

/-!
# Collars of the frontier of a compact set

The proofs use collars of the frontier of a compact subset `P` of space that are given by maps on
space, with an inverse, `LowDimensionalTopology.Tower.IsFrontierCollar`. They are the official collars of the
frontier in `P`.

## Main statements

* `Published2.Links.FrontierCollar.frontier_rest`: the frontier of what a collar leaves of `P`.
* `Published2.Links.FrontierCollar.isFrontierCollar_iff`: the comparison.
-/

open Set Topology unitInterval LowDimensionalTopology.Tower
open Published2.HalfCollar

namespace Published2.Links.FrontierCollar

section Rest

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X}
  {c : (Subtype.val ⁻¹' frontier P : Set P) × I → P}

/-- If a collar of the frontier of the compact set `P` is cut off below its outer level, the
frontier of the rest is the outer level. -/
theorem frontier_rest (hP : IsCompact P) (hc : IsCollar (Subtype.val ⁻¹' frontier P) c) :
    frontier (Subtype.val '' (c '' {p | p.2 < 1})ᶜ : Set X) =
      Subtype.val '' (c '' {p | p.2 = 1}) := by
  have hv := hP.isClosed.isClosedEmbedding_subtypeVal
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP
  have : CompactSpace (Subtype.val ⁻¹' frontier P : Set P) :=
    isCompact_iff_compactSpace.1 (isClosed_frontier.preimage continuous_subtype_val).isCompact
  rw [(hv.isClosedMap _ hc.isOpen_image.isClosed_compl).frontier_eq]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, hx, rfl⟩, hi⟩
    by_contra hn
    refine hi (mem_interior.2 ⟨interior P \ Subtype.val '' range c, ?_, isOpen_interior.sdiff
      (hv.isClosedMap _ (isCompact_range hc.isEmbedding.continuous).isClosed), ?_, ?_⟩)
    · exact fun y hy => ⟨⟨y, interior_subset hy.1⟩,
        fun ⟨p, _, hp⟩ => hy.2 ⟨_, ⟨p, rfl⟩, congrArg Subtype.val hp⟩, rfl⟩
    · by_contra hxi
      exact hx ⟨(⟨x, subset_closure x.2, hxi⟩, 0), show (0 : I) < 1 from zero_lt_one,
        hc.apply_zero _⟩
    · rintro ⟨_, ⟨p, rfl⟩, hp⟩
      rcases p.2.2.2.lt_or_eq with h | h
      · exact hx ⟨p, h, Subtype.ext hp⟩
      · exact hn ⟨_, ⟨p, Subtype.ext h, rfl⟩, hp⟩
  · rintro _ ⟨_, ⟨⟨x, t⟩, rfl, rfl⟩, rfl⟩
    refine ⟨⟨_, ?_, rfl⟩, fun hi => ?_⟩
    · rintro ⟨q, hq, hqp⟩
      exact (show q.2 < 1 from hq).ne (congrArg Prod.snd (hc.isEmbedding.injective hqp))
    · have h1 : (1 : I) ∈ closure (Iio 1) := by
        rw [closure_Iio' ⟨0, zero_lt_one⟩]
        exact mem_Iic.2 le_rfl
      have hf : Continuous fun t : I => (c (x, t) : X) :=
        continuous_subtype_val.comp (hc.isEmbedding.continuous.comp (Continuous.prodMk_right x))
      obtain ⟨t, ht, ht1⟩ := mem_closure_iff_nhds.1 h1 _
        (hf.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hi))
      obtain ⟨y, hy, hyt⟩ := interior_subset ht
      exact hy ⟨_, ht1, Subtype.ext hyt.symm⟩

end Rest

variable {P : Set (EuclideanSpace ℝ (Fin 3))}
  {c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
  {ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ}

variable (P) in
/-- A point of the frontier of `P` and a level, as a point of space and a number. -/
private def coords (p : (Subtype.val ⁻¹' frontier P : Set P) × I) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (p.1, p.2)

private theorem isEmbedding_coords : IsEmbedding (coords P) :=
  (IsEmbedding.subtypeVal.comp .subtypeVal).prodMap .subtypeVal

private theorem image_coords (hP : IsClosed P) {S : Set ℝ} (hS : S ⊆ Icc 0 1) :
    coords P '' {p | (p.2 : ℝ) ∈ S} = frontier P ×ˢ S := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1.2, hp⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(⟨⟨q.1, hP.frontier_subset h1⟩, h1⟩, ⟨q.2, hS h2⟩), h2, rfl⟩

/-- **Collars of the frontier** of a subset `P` of space in the proofs are the official collars of
the frontier in `P`, with the inverse map, for compact sets `P`. -/
theorem isFrontierCollar_iff : IsFrontierCollar P c ci ↔ IsCompact P ∧
    ∃ c' : (Subtype.val ⁻¹' frontier P : Set P) × I → P, IsCollar (Subtype.val ⁻¹' frontier P) c' ∧
      ∀ p, (c' p : EuclideanSpace ℝ (Fin 3)) = c (p.1, p.2) ∧ ci (c' p) = (↑p.1, ↑p.2) := by
  constructor
  · intro h
    have hP := h.isCompact
    have : CompactSpace (Subtype.val ⁻¹' frontier P : Set P) :=
      have : CompactSpace P := isCompact_iff_compactSpace.1 hP
      isCompact_iff_compactSpace.1 (isClosed_frontier.preimage continuous_subtype_val).isCompact
    have hm : ∀ p, coords P p ∈ frontier P ×ˢ Icc (0 : ℝ) 1 := fun p => ⟨p.1.2, p.2.2⟩
    have hc : Continuous fun p => (⟨c (coords P p), h.mapsTo (hm p)⟩ : P) :=
      (h.continuousOn.comp_continuous isEmbedding_coords.continuous hm).subtype_mk _
    refine ⟨hP, _, ⟨(hc.isClosedEmbedding fun p q hpq => ?_).isEmbedding,
      fun x => Subtype.ext (h.zero _ x.2), ?_⟩, fun p => ⟨rfl, h.leftInv (hm p)⟩⟩
    · exact isEmbedding_coords.injective (h.leftInv.injOn (hm p) (hm q) (congrArg Subtype.val hpq))
    · rw [← isClosed_compl_iff]
      convert h.isClosed_rest.preimage (continuous_subtype_val (p := (· ∈ P))) using 1
      rw [← image_coords hP.isClosed Ico_subset_Icc_self, image_image]
      exact Set.ext fun x => ⟨fun hx => ⟨x.2, fun ⟨p, hp, hpx⟩ => hx ⟨p, hp.2, Subtype.ext hpx⟩⟩,
        fun hx ⟨p, hp, hpx⟩ => hx.2 ⟨p, ⟨p.2.2.1, hp⟩, congrArg Subtype.val hpx⟩⟩
  · rintro ⟨hP, c', hc', h⟩
    have hce : c ∘ coords P = Subtype.val ∘ c' := funext fun p => (h p).1.symm
    have hi : ∀ {S : Set ℝ}, S ⊆ Icc 0 1 → c '' (frontier P ×ˢ S) =
        Subtype.val '' (c' '' {p | (p.2 : ℝ) ∈ S}) :=
      fun hS => by rw [← image_coords hP.isClosed hS, ← image_comp, hce, image_comp]
    refine ⟨hP, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← image_coords hP.isClosed le_rfl,
        isEmbedding_coords.isInducing.continuousOn_image_iff, hce]
      exact (continuous_subtype_val.comp hc'.isEmbedding.continuous).continuousOn
    · rw [mapsTo_iff_image_subset, hi le_rfl]
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    · rw [← image_coords hP.isClosed le_rfl]
      rintro _ ⟨p, -, rfl⟩
      exact (congrArg ci (h p).1.symm).trans (h p).2
    · rw [hi le_rfl, ← image_comp,
        (IsEmbedding.subtypeVal.comp hc'.isEmbedding).isInducing.continuousOn_image_iff]
      exact (isEmbedding_coords.continuous.congr fun p => (h p).2.symm).continuousOn
    · exact fun x hx => (h (⟨⟨x, hP.isClosed.frontier_subset hx⟩, hx⟩, 0)).1.symm.trans
        (congrArg Subtype.val (hc'.apply_zero _))
    · rw [hi Ico_subset_Icc_self, hi (singleton_subset_iff.2 ⟨zero_le_one, le_rfl⟩)]
      convert frontier_rest hP hc' using 3
      · rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_val]
        exact congrArg (fun s => P \ Subtype.val '' (c' '' s))
          (Set.ext fun p => ⟨And.right, fun hp => ⟨p.2.2.1, hp⟩⟩)
      · exact Set.ext fun p => (Subtype.ext_iff (a1 := p.2) (a2 := 1)).symm

end Published2.Links.FrontierCollar
