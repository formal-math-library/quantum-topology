/-
Compact hyperbolic manifolds: completeness and finite volume.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry
import Canon.Lemmas.Hyperbolic.PathDistanceTopology
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Compact hyperbolic manifolds

A compact hyperbolic manifold is complete for the distance of its paths, and finitely many of its
charts cover it by pieces whose images have finite volume for the form `dx₀ ⋯ dxₙ / xₙⁿ⁺¹`.

## Main results

* `Hyperbolic.ManifoldStructure.completeSpace_of_compactSpace`: completeness.
* `Hyperbolic.ManifoldStructure.exists_cover_tsum_volume_lt_top`: finite volume.
-/

open Set Topology Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace Hyperbolic.ManifoldStructure

variable {n d : ℕ} {M : Type*} [TopologicalSpace M]

/-- A compact hyperbolic manifold is complete for the distance of its paths. -/
theorem completeSpace_of_compactSpace [CompactSpace M] (S : ManifoldStructure d M) :
    CompleteSpace S.Metrized := by
  have htop : ‹TopologicalSpace M› =
      (S.instPseudoEMetricSpace).toUniformSpace.toTopologicalSpace :=
    TopologicalSpace.ext_nhds fun x => (S.nhds_metrized_eq x).symm
  have hc : @CompactSpace S.Metrized
      (S.instPseudoEMetricSpace).toUniformSpace.toTopologicalSpace := by
    rw [← htop]
    assumption
  exact complete_of_compact

/-- Finitely many charts cover a compact hyperbolic manifold by pieces of finite volume. -/
theorem exists_cover_tsum_volume_lt_top [CompactSpace M] (S : ManifoldStructure (n + 1) M) :
    ∃ c : Set (OpenPartialHomeomorph M (Space (n + 1)) × Set M), c.Countable ∧
      (∀ p ∈ c, p.1 ∈ S.atlas ∧ p.2 ⊆ p.1.source) ∧ ⋃ p ∈ c, p.2 = univ ∧
      ∑' p : c, (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹)
        ((fun q : Space (n + 1) => (q : HalfSpaceModel n).1) '' (p.1.1 '' p.1.2)) < ⊤ := by
  choose φ hφ hxφ using S.exists_mem_atlas
  have hball : ∀ x, ∃ r > (0 : ℝ), Metric.closedBall (φ x x) r ⊆ (φ x).target := fun x => by
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((φ x).open_target.mem_nhds ((φ x).map_source (hxφ x)))
    exact ⟨r, hr, hsub⟩
  choose r hr hsub using hball
  let U : M → Set M := fun x => (φ x).source ∩ φ x ⁻¹' Metric.ball (φ x x) (r x)
  have hU : ∀ x, U x ∈ 𝓝 x := fun x =>
    inter_mem ((φ x).open_source.mem_nhds (hxφ x))
      (((φ x).continuousAt (hxφ x)).preimage_mem_nhds (Metric.ball_mem_nhds _ (hr x)))
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  refine ⟨(fun x => (φ x, U x)) '' ↑t, t.finite_toSet.countable.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨hφ x, inter_subset_left⟩
  · rw [biUnion_image]
    exact univ_subset_iff.1 ht
  · have : Finite ((fun x => (φ x, U x)) '' (↑t : Set M)) := (t.finite_toSet.image _).to_subtype
    cases nonempty_fintype ((fun x => (φ x, U x)) '' (↑t : Set M))
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.2 ?_
    rintro ⟨_, x, -, rfl⟩ -
    have := Space.properSpace (n + 1)
    let co : Space (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun q => (q : HalfSpaceModel n).1
    have hK : IsCompact (co '' Metric.closedBall (φ x x) (r x)) :=
      (isCompact_closedBall _ _).image HalfSpaceModel.isOpenEmbedding_val.continuous
    have hsubK : co '' (φ x '' U x) ⊆ co '' Metric.closedBall (φ x x) (r x) :=
      image_mono (image_subset_iff.2 fun y hy => Metric.ball_subset_closedBall hy.2)
    refine (measure_mono hsubK).trans_lt ?_
    rw [withDensity_apply _ hK.measurableSet]
    refine setLIntegral_lt_top_of_bddAbove (f := fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
      (((z (Fin.last n)) ^ (n + 1))⁻¹).toNNReal) hK.measure_lt_top.ne ?_
    refine (hK.image_of_continuousOn (continuous_real_toNNReal.comp_continuousOn ?_)).bddAbove
    refine ContinuousOn.inv₀ (by fun_prop) ?_
    rintro _ ⟨p, -, rfl⟩
    exact pow_ne_zero _ (ne_of_gt (p : HalfSpaceModel n).2)

end Hyperbolic.ManifoldStructure

end
