import Canon.Lemmas.GordonLitherland.Branched.Existence

/-!
# The explicit double cover of the ball branched along a pushed-in surface

The set `Knot.GordonLitherland.CoverData.coverSet` consists of the points of the ball together with
the two values `± w` of a square root over each of them, which vanishes on the surface pushed into
the ball. `Manifold.IsBranchedDoubleCoverOfBall` says which maps from a manifold to the ball are
double covers branched along a surface.

## Main results

* `Published3.Links.CoverSet.exists_isBranchedDoubleCoverOfBall`: the set is a manifold, and its
  projection is the double cover of the ball branched along the pushed-in surface.
-/

open scoped Manifold ContDiff Topology
open Set Metric Manifold Knot.GordonLitherland
open Manifold.IsBranchedDoubleCoverOfBall (normalSquare)

noncomputable section

namespace Published3.Links.CoverSet

variable {F C : Set E3} {f : E3 → ℝ} (D : CoverData F f)

/-- The projection of the set to the ball. -/
def proj (m : D.coverSet) : E4 := m.1.1

/-- The exchange of the two values of the square root. -/
def exchange (m : D.coverSet) : D.coverSet := ⟨(m.1.1, -m.1.2), D.neg_mem m.2⟩

theorem continuous_proj : Continuous (proj D) := continuous_fst.comp continuous_subtype_val

theorem continuous_exchange : Continuous (exchange D) :=
  ((continuous_proj D).prodMk (continuous_snd.comp continuous_subtype_val).neg).subtype_mk _

theorem proj_mem (m : D.coverSet) : proj D m ∈ closedBall (0 : E4) 1 := m.2.1

variable (hd : IsDepth F C f)
include hd

/-- The two values over a point are exchanged. -/
theorem proj_eq_proj_iff (m m' : D.coverSet) :
    proj D m = proj D m' ↔ m' = m ∨ m' = exchange D m := by
  refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> rfl⟩
  obtain ⟨⟨y, w⟩, hm⟩ := m
  obtain ⟨⟨y', w'⟩, hm'⟩ := m'
  obtain rfl : y = y' := h
  exact (D.eq_or_eq_neg hd hm hm').imp (fun e => by subst e; rfl) fun e => by subst e; rfl

/-- The two values are equal only over the surface. -/
theorem exchange_ne {m : D.coverSet} (hm : proj D m ∉ branchSet F f) : exchange D m ≠ m := fun h =>
  have := IsAddTorsionFree.of_isTorsionFree ℝ (ℝ × E3)
  hm ((D.eq_zero_iff hd m.2).1 (self_eq_neg.1 (congrArg (fun m => m.1.2) h).symm))

/-- Off the surface the projection is a covering with two sheets. -/
theorem isEvenlyCovered (hFc : IsCompact F) (x : closedBall (0 : E4) 1)
    (hx : (x : E4) ∉ branchSet F f) :
    IsEvenlyCovered ((closedBall (0 : E4) 1).restrictPreimage (proj D)) x (Fin 2) := by
  have : CompactSpace D.coverSet := isCompact_iff_compactSpace.1 (D.isCompact_coverSet hd hFc)
  have : CompactSpace (proj D ⁻¹' closedBall (0 : E4) 1) := isCompact_iff_compactSpace.1
    (isClosed_closedBall.preimage (continuous_proj D)).isCompact
  have hc := (continuous_proj D).restrictPreimage (s := closedBall (0 : E4) 1)
  have hs : Function.Surjective ((closedBall (0 : E4) 1).restrictPreimage (proj D)) := fun y =>
    let ⟨w, hw⟩ := D.exists_mem hd y.2
    ⟨⟨⟨(y, w), hw⟩, y.2⟩, rfl⟩
  obtain ⟨e, rfl⟩ := hs x
  refine isEvenlyCovered_fin_two_of_involution (hc.isClosedMap.isQuotientMap hc hs)
    (τ := fun m => ⟨exchange D m.1, m.2⟩)
    (((continuous_exchange D).comp continuous_subtype_val).subtype_mk _)
    (fun m => Subtype.ext (Subtype.ext (Prod.ext rfl (neg_neg _)))) (fun m m' => ?_)
    fun h => exchange_ne D hd hx (congrArg Subtype.val h)
  simp only [Subtype.ext_iff, restrictPreimage_coe]
  exact (proj_eq_proj_iff D hd m.1 m'.1).trans (or_congr Subtype.ext_iff Subtype.ext_iff)

/-- Near the surface the projection is the square in the normal plane, read in a chart of the ball
and in a parametrisation of the set. -/
theorem exists_square {x : E4} (hx : x ∈ branchSet F f) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ E4, x ∈ φ.source ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ branchSet F f) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} ∧
      ∃ (c : DomainChart (𝓡∂ 4) D.coverSet) (p : D.coverSet),
        (c.chart p).source = proj D ⁻¹' φ.source ∧
        ((c.chart p).extend (𝓡∂ 4)).target = normalSquare ⁻¹' φ.target ∩ {y | 0 ≤ y 0} ∧
        ∀ q ∈ (c.chart p).source, φ (proj D q) = normalSquare ((c.chart p).extend (𝓡∂ 4) q) := by
  obtain ⟨φ, c, hφ, hxs, himg, -, hsrc, hdom, hsq⟩ := D.exists_branchParam hd hx
  obtain ⟨w, hw⟩ := D.exists_mem hd (hd.cutSet_subset_closedBall
    (branchSet_subset_cutSet (fun x hx => (hd.mem_Ico hx).1) hx))
  refine ⟨φ, hφ.mem_maximalAtlas, hxs, ?_, himg, c, ⟨(x, w), hw⟩, ?_, ?_, fun q hq => ?_⟩
  · refine Subset.antisymm (image_subset_iff.2 fun y hy => ⟨φ.map_source hy.1,
      (hφ.nonneg_iff y hy.1).2 (mem_closedBall_zero_iff.1 hy.2)⟩) fun z hz => ?_
    exact ⟨φ.symm z, ⟨φ.map_target hz.1, hφ.symm_mem_closedBall hz.1 hz.2⟩, φ.right_inv hz.1⟩
  · exact congrArg (Subtype.val ⁻¹' ·) hsrc
  · rw [OpenPartialHomeomorph.extend_target, ← hdom, ← (Set.ext fun _ => Atlas.mem_range_iff :
      range (𝓡∂ 4) = {y : E4 | 0 ≤ y 0})]
    refine Set.ext fun z => and_congr_left fun hz => ?_
    exact iff_of_eq (congrArg (· ∈ c.domain) ((𝓡∂ 4).right_inv hz))
  · exact (hsq _ ⟨q.2, hq⟩).trans (congrArg normalSquare (c.chart_apply ⟨(x, w), hw⟩ hq).symm)

/-- **The explicit space is the branched double cover.** It has the structure of a smooth oriented
manifold with boundary for which its projection is the double cover of the ball branched along the
surface pushed into the ball. -/
theorem exists_isBranchedDoubleCoverOfBall (hFc : IsCompact F) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 4) D.coverSet) (_ : IsManifold (𝓡∂ 4) ∞ D.coverSet)
      (o : Manifold.Orientation (𝓡∂ 4) D.coverSet),
      IsBranchedDoubleCoverOfBall o (proj D) (branchSet F f) := by
  have h : ∀ m : D.coverSet, ∃ c : DomainChart (𝓡∂ 4) D.coverSet,
      Atlas.IsPositive (branchSet F f) c ∧ (m : E4 × (ℝ × E3)) ∈ c.source := fun m => by
    by_cases hb : proj D m ∈ branchSet F f
    · obtain ⟨φ, c, -, hy, -, hc, hsrc, -⟩ := D.exists_branchParam hd hb
      exact ⟨c, hc, hsrc ▸ hy⟩
    · exact D.exists_sheetParam hd hFc m.2 hb
  let _ := Atlas.chartedSpace h
  refine ⟨Atlas.chartedSpace h, Atlas.isManifold h, Atlas.orientation h, inferInstance,
    isCompact_iff_compactSpace.1 (D.isCompact_coverSet hd hFc), Atlas.contMDiff_proj h,
    Subset.antisymm (range_subset_iff.2 (proj_mem D)) fun y hy => ?_, Set.ext fun m => ?_,
    isEvenlyCovered D hd hFc, fun q hq => Atlas.preservesAt_proj h hq, fun x hx => ?_⟩
  · obtain ⟨w, hw⟩ := D.exists_mem hd hy
    exact ⟨⟨(y, w), hw⟩, rfl⟩
  · exact mem_sphere_zero_iff_norm.trans (Atlas.isBoundaryPoint_iff h m).symm
  · obtain ⟨φ, hφ, hxs, hb, himg, c, p, hc⟩ := exists_square D hd hx
    have := Atlas.isManifold h
    exact ⟨φ, hφ, hxs, hb, himg, c.chart p, IsManifold.subset_maximalAtlas ⟨c, p, rfl⟩, hc⟩

end Published3.Links.CoverSet
