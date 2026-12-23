/-
Data of the standard cobordism of an excision.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SliceClasses
import Canon.Lemmas.GaugeAnalysis.ExcisionSliceDuals
import Canon.Lemmas.FurtherProofs.Excision.StandardFrame
import Canon.Lemmas.FurtherProofs.Excision.StandardTopology

/-!
# Data of the standard cobordism

A frame of the standard cobordism of an excision, with a metric and an almost complex structure,
gives the data for which instantons are counted, without perturbations in the middle.

## Main definition

* `FarTopology.Excision.CobordismFrame.toData`

## Main results

* `FarTopology.Excision.TorusExcision.StandardCobordism.isEndPair`: the two ends.
* `Supplements.Excision.isSurfaceLocus`: the surface dual to `w₂`.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis.Excision Supplements.Excision

noncomputable section

namespace FarTopology.Excision

variable {X X' : TwistedLink} {D : TorusExcision X X'}

/-- **The standard cobordism has two ends.** -/
theorem TorusExcision.StandardCobordism.isEndPair (S : D.StandardCobordism) :
    CobordismData.IsEndPair S.left S.right := by
  refine ⟨disjoint_standardEnds S, ?_, fun _ => isClosed_left_image S,
    fun _ => isClosed_right_image S⟩
  have h1 := (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    (S.continuousOn_left.mono (prod_mono_left (t := univ) fun t (ht : t ∈ Icc (-2 : ℝ) (-1)) =>
      ht.2.trans_lt neg_one_lt_zero))
  have h2 := (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    (S.continuousOn_right.mono (prod_mono_left (t := univ) fun t (ht : t ∈ Icc (1 : ℝ) 2) =>
      one_pos.trans_le ht.1))
  refine ((isCompact_standardMiddle S).union (h1.union h2)).of_isClosed_subset ?_ fun m hm => ?_
  · rw [left_image_eq S (Iio_subset_Iio (by norm_num)),
      right_image_eq S (Ioi_subset_Ioi (by norm_num)), compl_union, compl_timeSet, compl_timeSet]
    exact (isClosed_timeSet S isOpen_Iio.isClosed_compl).inter
      (isClosed_timeSet S isOpen_Ioi.isClosed_compl)
  · by_contra h
    obtain ⟨h3, h4⟩ := not_or.1 h
    rcases not_not.1 h3 with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact h4 (.inl ⟨q, ⟨⟨le_of_not_gt fun h => hm (.inl ⟨q, ⟨h, trivial⟩, rfl⟩), hq.1.le⟩,
        trivial⟩, rfl⟩)
    · exact h4 (.inr ⟨q, ⟨⟨hq.1.le, le_of_not_gt fun h => hm (.inr ⟨q, ⟨h, trivial⟩, rfl⟩)⟩,
        trivial⟩, rfl⟩)

/-- **The surface dual to `w₂`** is a surface with boundary on the singular surface. -/
theorem _root_.Supplements.Excision.isSurfaceLocus (S : D.StandardCobordism) :
    Supplements.IsSurfaceLocus S.surface S.curve :=
  ⟨S.isClosed_curve, fun _ => exists_chart_curve S, fun _ hm =>
    have ⟨ψ, hψ, hmψ, h⟩ := exists_chart_surfaces S hm
    ⟨ψ, hψ, hmψ, fun y hy => (h y hy).1, .inl fun y hy => (h y hy).2⟩⟩

/-- The term of an end without an additional perturbation. -/
def plainTerm {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {K : Set M} (A : BifoldAtlas 3 (𝓡 3) M K) (w : Set M) : EndTerm A w where
  cutoff s := Real.smoothTransition (2 * s - 1)
  bump _ := 0
  auxiliary := []
  contDiff := ⟨Real.smoothTransition.contDiff.comp (by fun_prop), contDiff_const⟩
  cutoff_near := ⟨1 / 2, by norm_num, fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  bump_near _ _ := rfl
  far s hs := ⟨Real.smoothTransition.one_of_one_le (by linarith), rfl⟩

/-- **The data of the standard cobordism** without additional perturbations. -/
def CobordismFrame.toData {a : TwistedFloerData X (dualClasses D.tori)}
    {a' : TwistedFloerData X' (dualClasses D.symm.tori)} {S : D.StandardCobordism}
    (F : CobordismFrame a.field a'.field S.left S.right S.surface)
    (hF : ∀ q ∈ S.surface, F.atlas.IsConicalAt q) :
    CobordismData a a' S.left S.right S.surface S.curve (dualClasses S.slices) where
  atlas := F.atlas
  isConical := hF
  isOriented := F.isOriented
  isConvex := F.convex_domain
  metric := F.metric
  leftEnd := F.leftEnd
  rightEnd := F.rightEnd
  isEndPair := S.isEndPair
  isSurface := isSurfaceLocus S
  meetsInCurves := S.meetsInCurves
  classes_left _ := S.exists_restriction_left (by norm_num)
  surjective_left _ := exists_sliceClass_left S _
  classes_right _ := S.exists_restriction_right (by norm_num)
  surjective_right _ := exists_sliceClass_right S _
  leftTerm := plainTerm _ _
  rightTerm := plainTerm _ _
  isInvariant_left _ _ _ _ := rfl
  isInvariant_right _ _ _ _ := rfl
  complexField := F.complexField
  hasField_left := F.hasField_left
  hasField_right := F.hasField_right

end FarTopology.Excision
