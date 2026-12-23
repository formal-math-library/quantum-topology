/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Immersions near a point

Near a point where its derivative is injective, a differentiable map from a manifold to a normed
space is injective, and the differences of its values are close to values of its derivative.

## Main results

* `KTheory.SmoothMaps.eventually_exists_mfderiv`: the differences for a map of class `C¹`.
* `KTheory.SmoothMaps.exists_eventually_exists_mfderiv_sq`: the differences for a map of class `C²`.
* `KTheory.SmoothMaps.isOpen_injective_mvfderiv`: the points with injective derivative form an open
  set.
-/

open Filter Function Topology Metric Manifold Set
open scoped ContDiff

namespace KTheory.SmoothMaps

section normed

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {g : E → W} {a : E}

/-- Near a point with injective derivative the distance of two points is at most a multiple of the
distance of their images. -/
theorem exists_norm_sub_le [FiniteDimensional ℝ E] {g' : E →L[ℝ] W} (h : HasStrictFDerivAt g g' a)
    (hg : Injective g') :
    ∃ K > 0, ∀ᶠ p : E × E in 𝓝 (a, a), ‖p.1 - p.2‖ ≤ K * ‖g p.1 - g p.2‖ := by
  obtain ⟨K, hK, hK'⟩ := g'.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hg)
  have hK0 : (0 : ℝ) < K := hK
  refine ⟨2 * K, by positivity, ?_⟩
  filter_upwards [h.isLittleO.def (c := 1 / (2 * K)) (by positivity)] with p hp
  have h1 : ‖p.1 - p.2‖ ≤ K * ‖g' (p.1 - p.2)‖ := by
    simpa [dist_eq_norm] using hK'.le_mul_dist (p.1 - p.2) 0
  have h2 : ‖g' (p.1 - p.2)‖ ≤ ‖g p.1 - g p.2‖ + 1 / (2 * K) * ‖p.1 - p.2‖ := by
    calc ‖g' (p.1 - p.2)‖ = ‖(g p.1 - g p.2) - (g p.1 - g p.2 - g' (p.1 - p.2))‖ := by
          congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans (by gcongr)
  have h3 : K * (1 / (2 * K) * ‖p.1 - p.2‖) = ‖p.1 - p.2‖ / 2 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h2 hK0.le]

/-- Near a point with injective derivative the derivative at a near point describes the map up to a
small multiple of the distance of the images. -/
theorem eventually_norm_sub_sub_le [FiniteDimensional ℝ E] (h : ContDiffAt ℝ 1 g a)
    (hg : Injective (fderiv ℝ g a)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : E × E × E in 𝓝 (a, a, a),
      ‖g p.2.1 - g p.2.2 - fderiv ℝ g p.1 (p.2.1 - p.2.2)‖ ≤ ε * ‖g p.2.1 - g p.2.2‖ := by
  have hs : HasStrictFDerivAt g (fderiv ℝ g a) a := h.hasStrictFDerivAt one_ne_zero
  obtain ⟨K, hK, h1⟩ := exists_norm_sub_le hs hg
  have hδ : 0 < ε / (2 * K) := by positivity
  have h2 := (h.continuousAt_fderiv one_ne_zero).eventually (closedBall_mem_nhds _ hδ)
  have c1 : Tendsto Prod.fst (𝓝 (a, a, a)) (𝓝 a) := continuousAt_fst
  have c2 : Tendsto Prod.snd (𝓝 (a, a, a)) (𝓝 (a, a)) := continuousAt_snd
  filter_upwards [c1.eventually h2, c2.eventually h1, c2.eventually (hs.isLittleO.def hδ)]
    with p hp hp' hp''
  rw [dist_comm, dist_eq_norm] at hp
  calc ‖g p.2.1 - g p.2.2 - fderiv ℝ g p.1 (p.2.1 - p.2.2)‖
      = ‖(g p.2.1 - g p.2.2 - fderiv ℝ g a (p.2.1 - p.2.2)) +
          (fderiv ℝ g a - fderiv ℝ g p.1) (p.2.1 - p.2.2)‖ := by
        congr 1; simp
    _ ≤ ε / (2 * K) * ‖p.2.1 - p.2.2‖ + ε / (2 * K) * ‖p.2.1 - p.2.2‖ :=
        (norm_add_le _ _).trans (add_le_add hp''
          ((ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)))
    _ = ε / K * ‖p.2.1 - p.2.2‖ := by field_simp; ring
    _ ≤ ε / K * (K * ‖g p.2.1 - g p.2.2‖) := by gcongr
    _ = _ := by field_simp

/-- Near a point with injective derivative the derivative describes a map of class `C²` up to a
multiple of the square of the distance of the images. -/
theorem exists_norm_sub_sub_le_sq [FiniteDimensional ℝ E] (h : ContDiffAt ℝ 2 g a)
    (hg : Injective (fderiv ℝ g a)) :
    ∃ C, ∀ᶠ p : E × E in 𝓝 (a, a),
      ‖g p.1 - g p.2 - fderiv ℝ g p.2 (p.1 - p.2)‖ ≤ C * ‖g p.1 - g p.2‖ ^ 2 := by
  have hs : HasStrictFDerivAt g (fderiv ℝ g a) a := h.hasStrictFDerivAt two_ne_zero
  obtain ⟨K, hK, h1⟩ := exists_norm_sub_le hs hg
  obtain ⟨L, t, ht, hL⟩ := (h.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hd : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ g x :=
    (h.eventually (by simp)).mono fun x hx => hx.differentiableAt two_ne_zero
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (inter_mem ht hd)
  refine ⟨L * K ^ 2, ?_⟩
  filter_upwards [h1, prod_mem_nhds (ball_mem_nhds a hr) (ball_mem_nhds a hr)] with p hp hp'
  have hcv : Convex ℝ (ball a r ∩ closedBall p.2 ‖p.1 - p.2‖) :=
    (convex_ball a r).inter (convex_closedBall _ _)
  have h2 := hcv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := g) (φ := fderiv ℝ g p.2)
    (C := L * ‖p.1 - p.2‖) (fun x hx => (hrt hx.1).2.hasFDerivAt.hasFDerivWithinAt) (fun x hx => by
      refine (hL.norm_sub_le (hrt hx.1).1 (hrt hp'.2).1).trans ?_
      gcongr
      exact mem_closedBall_iff_norm.1 hx.2) ⟨hp'.2, mem_closedBall_self (norm_nonneg _)⟩
    ⟨hp'.1, mem_closedBall_iff_norm.2 le_rfl⟩
  calc ‖g p.1 - g p.2 - fderiv ℝ g p.2 (p.1 - p.2)‖ ≤ L * ‖p.1 - p.2‖ * ‖p.1 - p.2‖ := h2
    _ = L * ‖p.1 - p.2‖ ^ 2 := by ring
    _ ≤ L * (K * ‖g p.1 - g p.2‖) ^ 2 := by gcongr
    _ = _ := by ring

end normed

variable {m : ℕ} {M W : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [NormedAddCommGroup W] [NormedSpace ℝ W] {J : M → W} {z : M} {n : ℕ∞ω}

omit [IsManifold (𝓡 m) ∞ M] in
/-- A map in a chart. -/
theorem contDiffAt_comp_symm (h : ContMDiffAt (𝓡 m) 𝓘(ℝ, W) n J z) :
    ContDiffAt ℝ n (J ∘ (extChartAt (𝓡 m) z).symm) (extChartAt (𝓡 m) z z) := by
  have := (contMDiffAt_iff.1 h).2
  rwa [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at this

/-- The values of the derivative in a chart are values of the derivative. -/
theorem exists_mfderiv_eq_fderiv {y : M} (hy : y ∈ (extChartAt (𝓡 m) z).source)
    (h : MDifferentiableAt (𝓡 m) 𝓘(ℝ, W) J y) (v : EuclideanSpace ℝ (Fin m)) :
    ∃ ξ : TangentSpace (𝓡 m) y, mvfderiv (𝓡 m) J y ξ =
      fderiv ℝ (J ∘ (extChartAt (𝓡 m) z).symm) (extChartAt (𝓡 m) z y) v := by
  have key (q) (hq : q ∈ (extChartAt (𝓡 m) z).target)
      (hJ : MDifferentiableAt (𝓡 m) 𝓘(ℝ, W) J ((extChartAt (𝓡 m) z).symm q)) :
      ∃ ξ : TangentSpace (𝓡 m) ((extChartAt (𝓡 m) z).symm q),
        mvfderiv (𝓡 m) J ((extChartAt (𝓡 m) z).symm q) ξ =
          fderiv ℝ (J ∘ (extChartAt (𝓡 m) z).symm) q v := by
    have h1 := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 m) hq
    rw [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at h1
    rw [← mfderiv_eq_fderiv, mfderiv_comp _ hJ h1]
    exact ⟨_, rfl⟩
  have h2 := (extChartAt (𝓡 m) z).left_inv hy
  have h3 := key _ ((extChartAt (𝓡 m) z).map_source hy) (h2.symm ▸ h)
  rwa [h2] at h3

/-- The derivative in the chart at the point is injective if the derivative is. -/
theorem injective_fderiv_comp_symm (h : MDifferentiableAt (𝓡 m) 𝓘(ℝ, W) J z)
    (hz : Injective (mvfderiv (𝓡 m) J z)) :
    Injective (fderiv ℝ (J ∘ (extChartAt (𝓡 m) z).symm) (extChartAt (𝓡 m) z z)) := by
  have key (q) (hq : q ∈ (extChartAt (𝓡 m) z).target)
      (hJ : MDifferentiableAt (𝓡 m) 𝓘(ℝ, W) J ((extChartAt (𝓡 m) z).symm q))
      (hi : Injective (mvfderiv (𝓡 m) J ((extChartAt (𝓡 m) z).symm q))) :
      Injective (fderiv ℝ (J ∘ (extChartAt (𝓡 m) z).symm) q) := by
    have h1 := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 m) hq
    have h2 := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 m) hq
    rw [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at h1
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h2
    rw [← mfderiv_eq_fderiv, mfderiv_comp _ hJ h1]
    exact hi.comp h2.injective
  have h2 := (extChartAt (𝓡 m) z).left_inv (mem_extChartAt_source z)
  exact key _ (mem_extChartAt_target z) (h2.symm ▸ h) (h2.symm ▸ hz)

omit [IsManifold (𝓡 m) ∞ M] in
/-- A chart is continuous at its point. -/
private theorem tendsto_chart : Tendsto (extChartAt (𝓡 m) z) (𝓝 z) (𝓝 (extChartAt (𝓡 m) z z)) :=
  continuousAt_extChartAt z

/-- Near a point where its derivative is injective, a map of class `C¹` is injective, and the
differences of its values are up to small errors values of the derivative at near points. -/
theorem eventually_exists_mfderiv (h : ContMDiffAt (𝓡 m) 𝓘(ℝ, W) 1 J z)
    (hz : Injective (mvfderiv (𝓡 m) J z)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : M × M × M in 𝓝 (z, z, z), (J p.2.1 = J p.2.2 → p.2.1 = p.2.2) ∧
      ∃ ξ : TangentSpace (𝓡 m) p.1, ‖J p.2.1 - J p.2.2 - mvfderiv (𝓡 m) J p.1 ξ‖ ≤
        ε * ‖J p.2.1 - J p.2.2‖ := by
  have hg := contDiffAt_comp_symm h
  have hi := injective_fderiv_comp_symm (h.mdifferentiableAt one_ne_zero) hz
  obtain ⟨K, hK, h1⟩ := exists_norm_sub_le (hg.hasStrictFDerivAt one_ne_zero) hi
  have h2 := eventually_norm_sub_sub_le hg hi hε
  have h3 : ∀ᶠ y in 𝓝 z, MDifferentiableAt (𝓡 m) 𝓘(ℝ, W) J y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h).mono
      fun y hy => hy.mdifferentiableAt one_ne_zero
  have hs : ∀ᶠ y in 𝓝 z, y ∈ (extChartAt (𝓡 m) z).source := extChartAt_source_mem_nhds z
  have c1 : Tendsto Prod.fst (𝓝 (z, z, z)) (𝓝 z) := continuousAt_fst
  have c2 : Tendsto Prod.snd (𝓝 (z, z, z)) (𝓝 (z, z)) := continuousAt_snd
  have c3 : Tendsto (fun p : M × M × M => p.2.1) (𝓝 (z, z, z)) (𝓝 z) := continuousAt_fst.comp c2
  have c4 : Tendsto (fun p : M × M × M => p.2.2) (𝓝 (z, z, z)) (𝓝 z) := continuousAt_snd.comp c2
  have t := tendsto_chart (m := m) (z := z)
  filter_upwards [((t.comp c1).prodMk_nhds ((t.comp c3).prodMk_nhds (t.comp c4))).eventually h2,
    ((t.comp c3).prodMk_nhds (t.comp c4)).eventually h1, c1.eventually h3, c1.eventually hs,
    c3.eventually hs, c4.eventually hs] with p hp hp' hd h0 ha hb
  simp only [comp_apply, PartialEquiv.left_inv _ ha, PartialEquiv.left_inv _ hb] at hp hp'
  refine ⟨fun he => (extChartAt (𝓡 m) z).injOn ha hb ?_, ?_⟩
  · rw [he, sub_self, norm_zero, mul_zero] at hp'
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hp')
  · obtain ⟨ξ, hξ⟩ := exists_mfderiv_eq_fderiv h0 hd (extChartAt (𝓡 m) z p.2.1 -
      extChartAt (𝓡 m) z p.2.2)
    exact ⟨ξ, hξ ▸ hp⟩

/-- Near a point where its derivative is injective, the differences of the values of a map of class
`C²` are up to an error of second order values of the derivative. -/
theorem exists_eventually_exists_mfderiv_sq (h : ContMDiffAt (𝓡 m) 𝓘(ℝ, W) 2 J z)
    (hz : Injective (mvfderiv (𝓡 m) J z)) :
    ∃ C, ∀ᶠ p : M × M in 𝓝 (z, z), ∃ ξ : TangentSpace (𝓡 m) p.2,
      ‖J p.1 - J p.2 - mvfderiv (𝓡 m) J p.2 ξ‖ ≤ C * ‖J p.1 - J p.2‖ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_norm_sub_sub_le_sq (contDiffAt_comp_symm h)
    (injective_fderiv_comp_symm (h.mdifferentiableAt two_ne_zero) hz)
  have h3 : ∀ᶠ y in 𝓝 z, MDifferentiableAt (𝓡 m) 𝓘(ℝ, W) J y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h).mono
      fun y hy => hy.mdifferentiableAt two_ne_zero
  have hs : ∀ᶠ y in 𝓝 z, y ∈ (extChartAt (𝓡 m) z).source := extChartAt_source_mem_nhds z
  have c3 : Tendsto Prod.fst (𝓝 (z, z)) (𝓝 z) := continuousAt_fst
  have c4 : Tendsto Prod.snd (𝓝 (z, z)) (𝓝 z) := continuousAt_snd
  have t := tendsto_chart (m := m) (z := z)
  refine ⟨C, ?_⟩
  filter_upwards [((t.comp c3).prodMk_nhds (t.comp c4)).eventually hC, c4.eventually h3,
    c3.eventually hs, c4.eventually hs] with p hp hd ha hb
  simp only [comp_apply, PartialEquiv.left_inv _ ha, PartialEquiv.left_inv _ hb] at hp
  obtain ⟨ξ, hξ⟩ := exists_mfderiv_eq_fderiv hb hd (extChartAt (𝓡 m) z p.1 -
    extChartAt (𝓡 m) z p.2)
  exact ⟨ξ, hξ ▸ hp⟩

/-- The derivative is injective if it is in a chart. -/
theorem injective_mvfderiv_of_fderiv {y : M}
    (hy : y ∈ (extChartAt (𝓡 m) z).source)
    (h : DifferentiableAt ℝ (J ∘ (extChartAt (𝓡 m) z).symm) (extChartAt (𝓡 m) z y))
    (hi : Injective (fderiv ℝ (J ∘ (extChartAt (𝓡 m) z).symm) (extChartAt (𝓡 m) z y))) :
    Injective (mvfderiv (𝓡 m) J y) := by
  have h1 : MDifferentiableAt (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (extChartAt (𝓡 m) z) y :=
    mdifferentiableAt_extChartAt (by simpa using hy)
  have h2 := (h.hasFDerivAt.hasMFDerivAt.comp y h1.hasMFDerivAt).congr_of_eventuallyEq (f₁ := J) (by
    filter_upwards [extChartAt_source_mem_nhds' hy] with q hq
    exact (congrArg J ((extChartAt (𝓡 m) z).left_inv hq)).symm)
  have h3 := h2.mfderiv
  rw [mvfderiv, h3]
  exact hi.comp (isInvertible_mfderiv_extChartAt hy).injective

/-- The points where the derivative is injective form an open set. -/
theorem isOpen_injective_mvfderiv (h : ContMDiff (𝓡 m) 𝓘(ℝ, W) 1 J) :
    IsOpen {y | Injective (mvfderiv (𝓡 m) J y)} := isOpen_iff_mem_nhds.2 fun z hz => by
  have hg := contDiffAt_comp_symm (h z)
  have h1 : ∀ᶠ p in 𝓝 (extChartAt (𝓡 m) z z),
      Injective (fderiv ℝ (J ∘ (extChartAt (𝓡 m) z).symm) p) :=
    (hg.continuousAt_fderiv one_ne_zero).eventually (ContinuousLinearMap.isOpen_injective.mem_nhds
      (injective_fderiv_comp_symm (h.mdifferentiableAt one_ne_zero) hz))
  have h2 : ∀ᶠ p in 𝓝 (extChartAt (𝓡 m) z z),
      DifferentiableAt ℝ (J ∘ (extChartAt (𝓡 m) z).symm) p :=
    (hg.eventually (by simp)).mono fun p hp => hp.differentiableAt one_ne_zero
  filter_upwards [(continuousAt_extChartAt (I := 𝓡 m) z).eventually (h1.and h2),
    extChartAt_source_mem_nhds (I := 𝓡 m) z] with y hy hys
  exact injective_mvfderiv_of_fderiv hys hy.2 hy.1

end KTheory.SmoothMaps
