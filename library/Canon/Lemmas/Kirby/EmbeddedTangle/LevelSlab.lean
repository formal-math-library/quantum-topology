/-
A tangle in level position near one of its disks.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.ColumnShift
import Canon.Lemmas.Kirby.EmbeddedTangle.CubePosition

/-!
# The slab of a disk

Near the level of one of its disks a tangle in level position consists of vertical strands.  So the
disk can be moved to the other levels close by, and a parallel disk can be added.

## Main results

* `Kirby.IsInLevels.exists_slab`: the disk is moved to another level.
* `Kirby.IsInLevels.option_elim`: a parallel disk is added.
-/

open Filter Function Manifold Metric Set TangleB Topology
open RibbonGraphB (discCoords)
open scoped ContDiff

noncomputable section

namespace Kirby

variable {a c : ℕ} {T T₁ : FramedTangleB a c} {ι : Type*} {H x r : ι → ℝ} {i : ι} {δ : ℝ}

/-- The levels between `H i - δ` and `H i + δ` lie in the cube and contain no other disks.  At
these levels the tangle is vertical, with the framing of the plane of the diagram, and it does not
meet the cylinder over the rim of the disk. -/
def HasSlab (T : FramedTangleB a c) (H x r : ι → ℝ) (i : ι) (δ : ℝ) : Prop :=
  ∀ z ∈ Ioo (H i - δ) (H i + δ), z ∈ Ioo 0 1 ∧ (∀ k ≠ i, H k ≠ z) ∧
    (T.toTangleB.IsVerticalAt z ∧ T.IsFlatAt z) ∧ ∀ p ∈ T.carrier, p.2.2 = z → |p.1 - x i| ≠ r i

/-- **The slab of a disk** of a tangle in level position.  The disk is moved to all levels in the
slab by isotopies of the slab which carry the tangle to itself. -/
theorem IsInLevels.exists_slab [Finite ι] (h : IsInLevels T H x r) (i : ι) :
    ∃ δ > 0, HasSlab T H x r i δ ∧ ∀ z ∈ Ioo (H i - δ) (H i + δ), ∃ W,
      IsSupportedFamily (discCoords '' (Ioo (H i - δ) (H i + δ) ×ˢ boxSection 1)) W ∧
        pushPair (W 1) '' halfPlanes T = halfPlanes T ∧
          W 1 '' levelDisk (H i) (x i) (r i) = levelDisk z (x i) (r i) := by
  obtain ⟨hv, hf⟩ := h.isVerticalAt (H i) (Or.inr (Or.inr ⟨i, rfl⟩))
  obtain ⟨δ₁, hδ₁, hvf, -, -⟩ := exists_forall_isVerticalAt hv hf
  obtain ⟨L, -, -, δ₂, hδ₂, hδI, hL⟩ := exists_levelStrands
    (h.height_eq.symm ▸ h.level_mem i) hv hf
  obtain ⟨δ₃, hδ₃, hfar⟩ := letI : TopologicalSpace ι := ⊥
    haveI : DiscreteTopology ι := ⟨rfl⟩
    exists_pos_forall_le_abs_sub (Set.toFinite {k | k ≠ i}).isCompact
      (f := H) continuous_of_discreteTopology.continuousOn fun k hk e => hk (h.injective e)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min δ₁ (min δ₂ δ₃) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ lt_min hδ₁ (lt_min hδ₂ hδ₃)
  have hi : H i ∈ Ioo (H i - δ) (H i + δ) := ⟨by linarith, by linarith⟩
  have hI : ∀ z ∈ Ioo (H i - δ) (H i + δ), |z - H i| < δ₁ ∧ z ∈ Icc (H i - δ₂) (H i + δ₂) ∧
      ∀ k ≠ i, H k ≠ z := fun z hz => by
    have h1 : |z - H i| < δ := abs_sub_lt_iff.2 ⟨by linarith [hz.2], by linarith [hz.1]⟩
    obtain ⟨h2, h3, h4⟩ : |z - H i| < δ₁ ∧ |z - H i| < δ₂ ∧ |z - H i| < δ₃ := by
      simpa [hδ] using h1
    have h5 := abs_sub_lt_iff.1 h3
    exact ⟨h2, ⟨by linarith, by linarith⟩, fun k hk e => (hfar k hk).not_gt (e ▸ h4)⟩
  refine ⟨δ, hδ0, fun z hz => ⟨h.height_eq ▸ hδI (hI z hz).2.1, (hI z hz).2.2, hvf z (hI z hz).1,
    fun q hq e => ?_⟩, fun z hz => ?_⟩
  · obtain ⟨⟨q, v⟩, hv', rfl⟩ := T.image_fst_orientedCarrier.symm.subset hq
    obtain ⟨s, hs, h1, -⟩ := (hL _ (by rw [e]; exact (hI z hz).2.1)).1.1 hv'
    have h2 : ((s.1, (0 : ℝ), H i), ((0 : ℝ), (0 : ℝ), if s.2 then (-1 : ℝ) else 1)) ∈
        T.orientedCarrier := (hL _ (hI _ hi).2.1).1.2
      ⟨s, hs, rfl, rfl, rfl, rfl, by cases s.2 <;> simp⟩
    have h3 := h.abs_sub_ne i _ (T.image_fst_orientedCarrier.subset (mem_image_of_mem _ h2)) rfl
    rwa [← show q.1 = s.1 from h1] at h3
  · obtain ⟨W, hW, hWp, hWd⟩ := exists_isSupportedFamily_column (T := T) isOpen_Ioo
      isPreconnected_Ioo (fun q hq => hL q (hI _ hq).2.1) hi hz
      (isCompact_closedBall (x i : ℂ) (r i)) (isOpen_boxSection 1)
      (closedBall_subset_boxSection (h.radius_mem i).2.1 (h.radius_mem i).2.2)
    refine ⟨W, hW, hWp, ?_⟩
    rw [levelDisk, image_image]
    exact image_congr hWd

/-- **A parallel disk.**  An isotopy moves points of a tangle in level position to places over one
of its disks and close to it, and nothing else of the tangle.  Then the tangle remains in level
position when a parallel disk is added in the slab of this disk. -/
theorem IsInLevels.option_elim (h : IsInLevels T H x r) (hs : HasSlab T H x r i δ) {z : ℝ}
    (hz : z ∈ Ioo (H i - δ) (H i + δ)) (hzi : z ≠ H i) {R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hT : Carries R T.toTangleB T₁.toTangleB) (hf : T₁.framing = pushPair (R 1) '' T.framing)
    {A : Set (ℝ × ℝ × ℝ)} (hA : IsCompact A)
    (hRA : ∀ q ∈ T.carrier, R 1 q ∈ A ∨ ∀ᶠ y in 𝓝 q, R 1 y = y)
    (hAq : ∀ q ∈ A, |q.1 - x i| < r i ∧ q.2.2 ∈ Ioo (H i - δ) (H i + δ) ∧ q.2.2 ≠ H i ∧ q.2.2 ≠ z) :
    IsInLevels T₁ (fun k : Option ι => k.elim z H) (fun k => k.elim (x i) x)
        (fun k => k.elim (r i) r) ∧
      ∀ p ∈ T₁.carrier, p.2.2 ∈ Ioo (H i - δ) (H i + δ) → |p.1 - x i| ≠ r i := by
  have hδ : H i ∈ Ioo (H i - δ) (H i + δ) := by
    obtain ⟨h1, h2⟩ := hz
    constructor <;> linarith
  have hlev : ∀ z, (∀ q ∈ A, q.2.2 ≠ z) → T.toTangleB.IsVerticalAt z ∧ T.IsFlatAt z →
      T₁.toTangleB.IsVerticalAt z ∧ T₁.IsFlatAt z := fun z hz => by
    obtain ⟨h1, h2⟩ := hT.isVerticalAt_and_isFlatAt hf hA hRA hz
    exact And.imp h1 h2
  have hAz : ∀ z ∉ Ioo (H i - δ) (H i + δ), ∀ q ∈ A, q.2.2 ≠ z := by
    rintro _ hz q hq rfl
    exact hz (hAq q hq).2.1
  have hHk : ∀ k ≠ i, H k ∉ Ioo (H i - δ) (H i + δ) := fun k hk h' => (hs _ h').2.1 k hk rfl
  -- the points of the new tangle
  have hmem : ∀ q ∈ T₁.carrier, q ∈ A ∨ q ∈ T.carrier := by
    rw [← image_fst_orientedCarrier, hT.orientedCarrier_eq]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have hq' := T.image_fst_orientedCarrier.subset (mem_image_of_mem _ hq)
    refine (hRA _ hq').imp_right fun h' => ?_
    rwa [pushPair, h'.self_of_nhds]
  have hwall : ∀ p ∈ T₁.carrier, p.2.2 ∈ Ioo (H i - δ) (H i + δ) → |p.1 - x i| ≠ r i :=
    fun q hq hqz => (hmem q hq).elim (fun hq => (hAq q hq).1.ne) fun hq => (hs _ hqz).2.2.2 q hq rfl
  refine ⟨⟨hT.width_eq.trans h.width_eq, hT.height_eq.trans h.height_eq, ?_, ?_, ?_, ?_, ?_⟩, hwall⟩
  · have h1 : ∀ k, H k ≠ z := fun k e => by
      by_cases hk : k = i
      · exact hzi (hk ▸ e.symm)
      · exact hHk k hk (e ▸ hz)
    rintro (_ | k) (_ | l) e
    exacts [rfl, (h1 l e.symm).elim, (h1 k e).elim, congrArg some (h.injective e)]
  · rintro (_ | k)
    exacts [(hs z hz).1, h.level_mem k]
  · rintro (_ | k)
    exacts [h.radius_mem i, h.radius_mem k]
  · rintro y (rfl | rfl | ⟨_ | k, rfl⟩)
    · exact hlev _ (hAz _ fun h' => lt_irrefl _ (hs _ h').1.1) (h.isVerticalAt _ (Or.inl rfl))
    · exact hlev _ (hAz _ fun h' => lt_irrefl _ (hs _ h').1.2)
        (h.isVerticalAt _ (Or.inr (Or.inl rfl)))
    · exact hlev z (fun q hq => (hAq q hq).2.2.2) (hs z hz).2.2.1
    · refine hlev _ (fun q hq => ?_) (h.isVerticalAt _ (Or.inr (Or.inr ⟨k, rfl⟩)))
      by_cases hk : k = i
      · exact hk ▸ (hAq q hq).2.2.1
      · exact hAz _ (hHk k hk) q hq
  · rintro (_ | k) q hq e
    · exact hwall q hq (e ▸ hz)
    · by_cases hk : k = i
      · subst hk
        exact hwall q hq (e ▸ hδ)
      · exact h.abs_sub_ne k q ((hmem q hq).resolve_left fun hqA => hAz _ (hHk k hk) q hqA e) e

end Kirby

end
