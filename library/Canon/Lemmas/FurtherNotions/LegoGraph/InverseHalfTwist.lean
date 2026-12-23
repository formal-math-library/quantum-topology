/-
Charts of pairs of pants after the inverse of the half twist.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PlaneCircle
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Surface.PieceChart
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Charts after the inverse half twist

The half twist of the standard pair of pants turns its two holes about each other.  Its inverse is
a symmetry of the pair of pants too, so a chart composed with it is a chart of the same piece.

## Main result

* `FurtherNotions.LegoGraph.isPieceChart_comp_halfTwist_symm`.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar Surface.PantsModel

namespace FurtherNotions.LegoGraph

/-- A chart of a pair of pants after the inverse of the half twist is a chart of it. -/
theorem isPieceChart_comp_halfTwist_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S} {D : Set (Set S)} {V : Set S}
    {φ : ℂ → S} (hφ : IsPieceChart X D V 2 pantsHoles φ) :
    IsPieceChart X D V 2 pantsHoles (φ ∘ halfTwistHomeo.symm) := by
  obtain ⟨hc, hi, hcut, hori, hcirc, hv⟩ := hφ
  have hU : halfTwistHomeo.symm '' openHoledDisc 2 pantsHoles = openHoledDisc 2 pantsHoles :=
    (halfTwistHomeo.toEquiv.eq_image_iff_symm_image_eq _ _).1 halfTwist_image_open.symm
  have hcircles : ∀ C ∈ circles 2 pantsHoles,
      halfTwistHomeo.symm '' C ∈ circles 2 pantsHoles := by
    simp only [circles, pantsHoles, Finset.coe_insert, Finset.coe_singleton, image_insert_eq,
      image_singleton, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
    refine ⟨.inl ((image_congr fun z hz => ?_).trans (image_id' _)),
      .inr (.inr ((image_congr (g := (· + 2)) fun z hz => ?_).trans ?_)),
      .inr (.inl ((image_congr (g := (· + -2)) fun z hz => ?_).trans ?_))⟩
    · exact halfTwistHomeo.symm_apply_eq.2 (halfTwist_outer (mem_sphere_zero_iff_norm.1 hz).ge).symm
    · refine halfTwistHomeo.symm_apply_eq.2
        ((halfTwist_right ?_).trans (add_sub_cancel_right z 2)).symm
      rw [show z + 2 - 1 = z - -1 by ring, mem_sphere_iff_norm.1 hz]
    · exact ((IsometryEquiv.addRight (2 : ℂ)).image_sphere _ _).trans (by norm_num)
    · refine halfTwistHomeo.symm_apply_eq.2
        ((halfTwist_left ?_).trans (neg_add_cancel_right z 2)).symm
      rw [show z + -2 + 1 = z - 1 by ring, mem_sphere_iff_norm.1 hz]
    · exact ((IsometryEquiv.addRight (-2 : ℂ)).image_sphere _ _).trans (by norm_num)
  have hK : MapsTo halfTwistHomeo.symm (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles) := by
    rw [← carrier_eq]
    intro z hz
    by_cases h : z ∈ pants.inner
    · rw [inner_eq] at h
      exact pants.inner_subset_carrier (inner_eq ▸ hU.le (mem_image_of_mem _ h))
    · obtain ⟨k, hk⟩ := pants.mem_sdiff_inner.1 ⟨hz, h⟩
      obtain ⟨l, hl⟩ := circles_eq.subset (hcircles _ (circles_eq ▸ mem_range_self k))
      exact pants.sphere_subset_carrier l (hl.symm.subset (mem_image_of_mem _ hk))
  refine ⟨hc.comp halfTwistHomeo.symm.continuous.continuousOn hK,
    hi.comp halfTwistHomeo.symm.injective.injOn (mapsTo_iff_image_subset.2 hU.le),
    by rwa [image_comp, hU], fun z hz => ?_, fun C hC => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨A, hA, hdeg⟩ := hori _ (hU.le (mem_image_of_mem _ hz))
    exact ⟨A, hA, hdeg.comp (BordismPresentation.GenusZero.isOrientationPreservingAt_symm
      isOrientationPreservingAt_halfTwist z)⟩
  · exact (hcirc _ (hcircles C hC)).1.comp halfTwistHomeo.symm.injective.injOn (mapsTo_image _ _)
  · rw [image_comp]
    exact (hcirc _ (hcircles C hC)).2
  · refine hv.comp fun z hz => ?_
    rw [vertices_eq] at hz ⊢
    rcases hz with rfl | rfl | rfl
    · exact .inl (halfTwistHomeo.symm_apply_eq.2 halfTwist_outerPoint.symm)
    · exact .inr (.inr (halfTwistHomeo.symm_apply_eq.2 halfTwist_rightPoint.symm))
    · exact .inr (.inl (halfTwistHomeo.symm_apply_eq.2 halfTwist_leftPoint.symm))

end FurtherNotions.LegoGraph
