/-
The two bodies of the closed diagram of a represented manifold.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.Push
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.SurfaceClosing
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.TorusMap

/-!
# The bodies of the closed diagram

The manifold is pushed off a layer along its boundary.  The pushed second body is a handlebody in
the interior, and the pushed first body with the layer is the other piece; they meet in the pushed
surface closed by the marked disc.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsExportSetting`: a split manifold with a push and torus
  coordinates.
* `FloerTheory.BorderedUniqueness.pushedUpper`, `FloerTheory.BorderedUniqueness.pushedLower`: the
  bodies.

## Main results

* `FloerTheory.BorderedUniqueness.IsExportSetting.inter_eq`: the surface.
* `FloerTheory.BorderedUniqueness.IsExportSetting.exists_homeomorph_upper`: the handlebody.
-/

open scoped Manifold Topology
open Set Function BorderedFloer BorderedFloer.Gluing BorderedFloer.AnalyticDiagramTest
  BorderedFloer.PointedMatchedCircle

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M] {H : AnalyticBorderedDiagram torusCircle}

/-- A manifold split along a diagram, pushed off a layer along its boundary, with plane coordinates
on the boundary torus. -/
structure IsExportSetting (H : AnalyticBorderedDiagram torusCircle)
    (o : Manifold.Orientation (𝓡∂ 3) M) (φ : ℝ × ℝ → M) (ψ : torusCircle.Surface → M)
    (e : H.Surface → M) (Hα Hβ : Set M) (turn : ℝ → ℝ) (Κ : torusCircle.Surface × ℝ → M)
    (h : M → M) : Prop where
  /-- The splitting. -/
  piece : IsPiece H o ψ e Hα Hβ turn
  /-- The plane coordinates. -/
  torus : IsTorusPair φ ψ
  /-- They are continuous. -/
  continuous : Continuous φ
  /-- Both maps cover the same torus. -/
  range_eq : range φ = range ψ
  /-- The push. -/
  push : IsPush ψ Κ h

/-- The pushed second body. -/
def pushedUpper (h : M → M) (Hβ : Set M) : Set M :=
  h '' Hβ

/-- The pushed first body with the layer. -/
def pushedLower (h : M → M) (Κ : torusCircle.Surface × ℝ → M) (Hα : Set M) : Set M :=
  h '' Hα ∪ Κ '' (univ ×ˢ Icc (0 : ℝ) 1)

variable {o : Manifold.Orientation (𝓡∂ 3) M} {φ : ℝ × ℝ → M} {ψ : torusCircle.Surface → M}
  {e : H.Surface → M} {Hα Hβ : Set M} {turn : ℝ → ℝ} {Κ : torusCircle.Surface × ℝ → M}
  {h : M → M} (hE : IsExportSetting H o φ ψ e Hα Hβ turn Κ h)

include hE

theorem IsExportSetting.injective : Injective ψ :=
  hE.piece.bordered.isEmbedding_boundary.1.injective

/-- The bodies meet in the punctured surface and the marked circle. -/
theorem IsExportSetting.mem_both_iff {y : M} :
    y ∈ Hα ∧ y ∈ Hβ ↔
      y ∈ e '' {H.puncture}ᶜ ∨ y ∈ ψ '' range (Surface.markedCircle torusCircle) := by
  rw [← range_comp]
  exact Set.ext_iff.1 hE.piece.inter_eq y

/-- The boundary in the second body. -/
theorem IsExportSetting.boundary_mem_upper_iff {z : torusCircle.Surface} :
    ψ z ∈ Hβ ↔ z ∈ Surface.markedDisc torusCircle := by
  rw [← hE.injective.mem_set_image, ← hE.piece.snd_boundary, Set.mem_inter_iff,
    and_iff_left (mem_range_self z)]

/-- The boundary in the first body. -/
theorem IsExportSetting.boundary_mem_lower_iff {z : torusCircle.Surface} :
    ψ z ∈ Hα ↔ z ∈ Surface.markedComplement torusCircle := by
  rw [← hE.injective.mem_set_image, ← hE.piece.fst_boundary, Set.mem_inter_iff,
    and_iff_left (mem_range_self z)]

theorem IsExportSetting.apply_mem_upper_iff {y : M} : h y ∈ pushedUpper h Hβ ↔ y ∈ Hβ :=
  hE.push.isEmbedding.injective.mem_set_image

theorem IsExportSetting.layer_mem_upper_iff {z : torusCircle.Surface} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Κ (z, t) ∈ pushedUpper h Hβ ↔ t = 1 ∧ z ∈ Surface.markedDisc torusCircle := by
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨h1, rfl⟩ := (hE.push.apply_eq_layer_iff ht).1 he
    exact ⟨h1, hE.boundary_mem_upper_iff.1 hy⟩
  · rintro ⟨rfl, hz⟩
    exact ⟨ψ z, hE.boundary_mem_upper_iff.2 hz, hE.push.apply_boundary z⟩

theorem IsExportSetting.apply_mem_lower_iff {y : M} :
    h y ∈ pushedLower h Κ Hα ↔ y ∈ Hα ∨ y ∈ range ψ := by
  constructor
  · rintro (⟨x, hx, he⟩ | ⟨⟨z, t⟩, ⟨-, ht⟩, he⟩)
    · exact .inl (hE.push.isEmbedding.injective he ▸ hx)
    · exact .inr ⟨z, ((hE.push.apply_eq_layer_iff ht).1 he.symm).2.symm⟩
  · rintro (hy | ⟨z, rfl⟩)
    · exact .inl (mem_image_of_mem h hy)
    · exact .inr ⟨(z, 1), ⟨mem_univ z, right_mem_Icc.2 zero_le_one⟩,
        (hE.push.apply_boundary z).symm⟩

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M] hE in
theorem layer_mem_lower {z : torusCircle.Surface} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Κ (z, t) ∈ pushedLower h Κ Hα :=
  .inr ⟨(z, t), ⟨mem_univ z, ht⟩, rfl⟩

/-- **The surface of the closed diagram.** -/
theorem IsExportSetting.inter_eq : pushedLower h Κ Hα ∩ pushedUpper h Hβ =
    h '' (e '' {H.puncture}ᶜ ∪ ψ '' Surface.markedDisc torusCircle) := by
  ext y
  constructor
  · rintro ⟨hC, x, hx, rfl⟩
    refine mem_image_of_mem h ?_
    rcases hE.apply_mem_lower_iff.1 hC with hα | ⟨z, rfl⟩
    · exact (hE.mem_both_iff.1 ⟨hα, hx⟩).imp id (image_mono (range_subset_iff.2 fun t =>
        (markedCircle_mem t).1) ·)
    · exact .inr (mem_image_of_mem ψ (hE.boundary_mem_upper_iff.1 hx))
  · rintro ⟨x, hx | ⟨z, hz, rfl⟩, rfl⟩
    · obtain ⟨h1, h2⟩ := hE.mem_both_iff.2 (.inl hx)
      exact ⟨hE.apply_mem_lower_iff.2 (.inl h1), mem_image_of_mem h h2⟩
    · exact ⟨hE.apply_mem_lower_iff.2 (.inr ⟨z, rfl⟩),
        mem_image_of_mem h (hE.boundary_mem_upper_iff.2 hz)⟩

theorem IsExportSetting.union_eq_univ : pushedLower h Κ Hα ∪ pushedUpper h Hβ = univ := by
  refine eq_univ_of_forall fun y => ?_
  rcases hE.push.exists_eq y with ⟨x, rfl⟩ | ⟨p, hp, rfl⟩
  · exact (show x ∈ Hα ∪ Hβ from hE.piece.union_eq.symm ▸ mem_univ x).imp
      (fun hx => .inl (mem_image_of_mem h hx)) (mem_image_of_mem h ·)
  · exact .inl (layer_mem_lower ⟨hp.2.1, hp.2.2.le⟩)

theorem IsExportSetting.isClosed_lower : IsClosed (pushedLower h Κ Hα) := by
  have : CompactSpace torusCircle.Surface := Quot.compactSpace
  exact (hE.piece.isCompact_fst.image hE.push.isEmbedding.continuous).isClosed.union
    ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn hE.push.continuousOn_layer).isClosed

theorem IsExportSetting.apply_notMem_boundary (y : M) : h y ∉ range ψ := by
  rintro ⟨z, hz⟩
  exact disjoint_left.1 hE.push.disjoint (mem_range_self y)
    ⟨(z, 0), ⟨mem_univ z, le_rfl, one_pos⟩, (hE.push.apply_zero z).trans hz⟩

theorem IsExportSetting.layer_mem_boundary_iff {z : torusCircle.Surface} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Κ (z, t) ∈ range ψ ↔ t = 0 := by
  constructor
  · rintro ⟨z', hz'⟩
    rw [← hE.push.apply_zero z'] at hz'
    exact (congrArg Prod.snd (hE.push.injOn_layer
      (show (z', (0 : ℝ)) ∈ univ ×ˢ Icc (0 : ℝ) 1 from ⟨mem_univ z', le_rfl, zero_le_one⟩)
      (show (z, t) ∈ univ ×ˢ Icc (0 : ℝ) 1 from ⟨mem_univ z, ht⟩) hz')).symm
  · rintro rfl
    exact ⟨z, (hE.push.apply_zero z).symm⟩

theorem IsExportSetting.disjoint_upper : Disjoint (pushedUpper h Hβ) (range ψ) :=
  disjoint_left.2 fun _ ⟨y, _, hy⟩ hm => hE.apply_notMem_boundary y (hy ▸ hm)

/-- **The pushed second body is a handlebody over the surface.** -/
theorem IsExportSetting.exists_homeomorph_upper {g : ℕ}
    (Φ : Hβ ≃ₜ Manifold3.handlebody g)
    (hΦ : ∀ y : Hβ, (y : M) ∈ (e '' {H.puncture}ᶜ ∪
        range fun t => ψ (Surface.markedCircle torusCircle t)) ∪
          ψ '' Surface.markedDisc torusCircle ↔
      (Φ y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)) :
    ∃ Ψ : pushedUpper h Hβ ≃ₜ Manifold3.handlebody g, ∀ x : pushedUpper h Hβ,
      (x : M) ∈ pushedLower h Κ Hα ↔ (Ψ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g) := by
  obtain ⟨T, hT⟩ : ∃ T : Hβ ≃ₜ pushedUpper h Hβ, ∀ y : Hβ, (T y : M) = h y :=
    ⟨(hE.push.isEmbedding.comp Topology.IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe]; rfl)), fun _ => rfl⟩
  refine ⟨T.symm.trans Φ, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := T.surjective x
  rw [Homeomorph.trans_apply, T.symm_apply_apply, ← hΦ y, hT]
  rw [hE.apply_mem_lower_iff]
  refine ⟨fun hy => ?_, ?_⟩
  · rcases hy with hy | ⟨z, hz⟩
    · exact .inl (by
        have := hE.mem_both_iff.1 ⟨hy, y.2⟩
        rwa [← range_comp] at this)
    · exact .inr ⟨z, hE.boundary_mem_upper_iff.1 (hz ▸ y.2), hz⟩
  · rintro ((hy | ⟨t, ht⟩) | ⟨z, -, hz⟩)
    · exact .inl (hE.mem_both_iff.2 (.inl hy)).1
    · exact .inr ⟨_, ht⟩
    · exact .inr ⟨z, hz⟩

end FloerTheory.BorderedUniqueness

end
