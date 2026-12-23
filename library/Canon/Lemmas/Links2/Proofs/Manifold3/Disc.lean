import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Surface.PlaneChartsCurve
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Manifold3.WeakReducibility

/-!
# Discs that meet a subset in their boundary circle

`Manifold3.IsProperDiscRel B D` says that `D` is an embedded disc which meets the subset `B`
exactly in its boundary circle, and `Manifold3.IsEssentialDiscRel B D` that this circle is moreover
not null-homotopic in `B`.  The official notions are `Manifold3.IsProperDisc D` and
`Manifold3.IsEssentialDisc D`, where `B` is the boundary of the 3-manifold, and
`Manifold3.IsCompressingDisc B D`, where `B` is any surface and the disc is smooth.

## Main results

* `Published2.Links.Disc.isProperDiscRel_iff`: `IsProperDiscRel B D` in official terms, for all `B`
  and `D`.
* `Published2.Links.Disc.isProperDisc_iff`: a disc properly embedded relative to `B` is properly
  embedded in the 3-manifold exactly when it meets `B` where it meets the boundary.
* `Published2.Links.Disc.isCompressingDisc_iff`: the official compressing discs of a smooth surface
  are the smooth discs among those of `IsEssentialDiscRel`.
* `Published2.Links.Disc.isEssentialDisc_iff`: the official essential discs of a 3-manifold are
  those of `IsEssentialDiscRel` for its boundary.
-/

open Set Metric Topology TopManifold Manifold3
open scoped Manifold

namespace Published2.Links.Disc

section Topological

variable {X : Type*} [TopologicalSpace X] {B D : Set X}

/-- For all subsets `B` and `D` of a space, `D` is a disc properly embedded relative to `B` exactly
when it is a closed disc whose boundary, as a surface, is its part on `B`. -/
theorem isProperDiscRel_iff : IsProperDiscRel B D ↔
    Nonempty (D ≃ₜ closedBall (0 : ℂ) 1) ∧ boundary 2 D = Subtype.val ⁻¹' B := by
  constructor
  · rintro ⟨f, hf, rfl, hB⟩
    refine ⟨⟨hf.toHomeomorph.symm⟩, ?_⟩
    rw [← preimage_boundary hf.toHomeomorph.symm, boundary_complexClosedBall, ← hB]
    ext x
    obtain ⟨z, rfl⟩ := hf.toHomeomorph.surjective x
    simp
  · rintro ⟨⟨e⟩, hB⟩
    refine ⟨fun z => e.symm z, IsEmbedding.subtypeVal.comp e.symm.isEmbedding, ?_, ?_⟩
    · exact (range_comp Subtype.val e.symm).trans (by simp)
    · rw [← boundary_complexClosedBall, ← preimage_boundary e.symm, hB]
      rfl

/-- A disc `D` that is properly embedded relative to `B` is properly embedded in the 3-manifold
`X`, in the official sense, exactly when `D` meets `B` where it meets the boundary of `X`.  So the
two notions agree when `B` is the boundary of `X`, and for other subsets `B` only on the discs that
do not see the difference. -/
theorem isProperDisc_iff (h : IsProperDiscRel B D) :
    IsProperDisc D ↔ D ∩ B = D ∩ boundary 3 X := by
  rw [isProperDisc_iff_rel, isProperDiscRel_iff, (isProperDiscRel_iff.1 h).2,
    and_iff_right (isProperDiscRel_iff.1 h).1, Subtype.preimage_val_eq_preimage_val_iff]

/-- When `B` is a surface without boundary, the discs of `IsEssentialDiscRel B` are the discs
properly embedded relative to `B` whose boundary circle bounds no disc in `B`. -/
theorem isEssentialDiscRel_iff [T2Space B] (hB : Port.HasPlaneCharts B) :
    IsEssentialDiscRel B D ↔
      IsProperDiscRel B D ∧ ¬ Surface.BoundsDisk (X := B) (Subtype.val ⁻¹' D) :=
  and_congr_right fun _ => not_congr
    ⟨Surface.IsContractibleCurve.boundsDisk_of_hasPlaneCharts hB,
      Surface.BoundsDisk.isContractibleCurve⟩

/-- The official essential discs of a Hausdorff 3-manifold with boundary are the discs that compress
its boundary in the sense of `IsEssentialDiscRel`: on a surface, a simple closed curve is
null-homotopic exactly when it bounds a disc. -/
theorem isEssentialDisc_iff [T2Space X] :
    IsEssentialDisc D ↔ IsEssentialDiscRel (boundary 3 X) D := by
  refine (isEssentialDiscRel_iff fun x => ?_).symm
  obtain ⟨e, he⟩ := exists_chart_boundary (n := 2) x
  exact ⟨e.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
    by simpa using he⟩

end Topological

section Smooth

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {S D : Set M}

/-- A smooth disc whose boundary circle is its part on `S` is properly embedded relative to `S`. -/
theorem isProperDiscRel_of_isSmoothDisc (h : IsSmoothDisc D (D ∩ S)) : IsProperDiscRel S D := by
  obtain ⟨f, ⟨U, -, hU, hf⟩, hinj, -, rfl, hS⟩ := h
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨fun z => f z, ((continuousOn_iff_continuous_domRestrict.1
    (hf.continuousOn.mono hU)).isClosedEmbedding fun z w h =>
      Subtype.ext (hinj z.2 w.2 h)).isEmbedding, (image_eq_range f _).symm, ?_⟩
  ext z
  rw [mem_ofPred_eq, ← mem_sphere_zero_iff_norm, ← hinj.mem_image_iff sphere_subset_closedBall z.2,
    hS]
  exact ⟨fun h => ⟨mem_image_of_mem f z.2, h⟩, fun h => h.2⟩

/-- The official compressing discs of a smooth surface `S` in a 3-manifold are exactly the discs of
`IsEssentialDiscRel S` that are smoothly embedded with boundary circle on `S`: on a surface, a
simple closed curve is null-homotopic exactly when it bounds a disc. -/
theorem isCompressingDisc_iff (hS : IsSmoothSurface S) :
    IsCompressingDisc S D ↔ IsEssentialDiscRel S D ∧ IsSmoothDisc D (D ∩ S) := by
  have hc : Port.HasPlaneCharts S := fun x => by
    obtain ⟨Φ, hx, hΦ⟩ := hS x x.2
    obtain ⟨e, he⟩ := HasFlatChartAt.exists_chart_subtype (n := 3) (k := 2) (by norm_num)
      ⟨Φ.toOpenPartialHomeomorph, hx, hΦ⟩ x.2
    exact ⟨e.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
      by simpa using he⟩
  rw [isEssentialDiscRel_iff hc]
  exact ⟨fun h => ⟨⟨isProperDiscRel_of_isSmoothDisc h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

end Smooth

end Published2.Links.Disc
