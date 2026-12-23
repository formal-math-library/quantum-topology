/-
Distances to a link in the boundary and the distance of a Riemannian metric.
-/
import Canon.Lemmas.FurtherTheory.NahmPole.KnotDistance
import Canon.Lemmas.Gauge.NahmPole.HalfSpaceChart
import Canon.Lemmas.Manifold.LipschitzChart
import Canon.Models.FurtherTheory.CutAlongSurface.Riemannian

/-!
# Distances to a link in a Riemannian manifold

In a chart that straightens a link, the Riemannian distance to the link is comparable with the
distance to the axis.  So, on a compact Riemannian four-manifold, the distances to a link are the
continuous functions that are comparable with the Riemannian distance to it.

## Main results

* `KapustinWitten.isKnotDistance_infDist`: the Riemannian distance to a link is a distance to it.
* `KapustinWitten.isKnotDistance_iff_infDist`: the others are those comparable with it.
-/

open Bundle Set Metric Filter Topology
open scoped Manifold ContDiff NNReal

noncomputable section

namespace KapustinWitten

namespace KnotLink

/-- The point of the axis with the same first coordinate. -/
def axisPoint (z : Coord) : Coord :=
  Pi.single 0 (z 0)

/-- The distance of a coordinate point to the axis is at most that to any of its points. -/
theorem axisDist_le_norm {z w : Coord} (hw : w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0) :
    axisDist z ≤ ‖reorder z - reorder w‖ := by
  rw [axisDist, ← map_sub, norm_eq_sqrt_real_inner, HalfSpace.inner_reorder]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_four, Pi.sub_apply, hw.1, hw.2.1, hw.2.2]
  nlinarith [sq_nonneg (z 0 - w 0)]

/-- The distance of a coordinate point to the axis is that to its projection. -/
theorem norm_sub_axisPoint (z : Coord) : ‖reorder z - reorder (axisPoint z)‖ = axisDist z := by
  rw [axisDist, ← map_sub, norm_eq_sqrt_real_inner, HalfSpace.inner_reorder]
  congr 1
  simp [Fin.sum_univ_four, axisPoint]
  ring

end KnotLink

open KnotLink

variable {W : Type*} [MetricSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [RiemannianBundle (fun x : W => TangentSpace (𝓡∂ 4) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) (fun x : W => TangentSpace (𝓡∂ 4) x)]
  [IsRiemannianManifold (𝓡∂ 4) W] {k : ℕ} {K : Fin k → Set W} {ρ : W → ℝ}

/-- In a chart that straightens a set, the Riemannian distance to the set is comparable with the
distance to the axis. -/
theorem KnotLink.eventually_infDist_bounds {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {S : Set W} (hS : IsStraightAlong φ S) {x : W}
    (hx : x ∈ φ.source) (hxS : x ∈ S) : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x,
      c * axisDist (coords φ y) ≤ infDist y S ∧ infDist y S ≤ C * axisDist (coords φ y) := by
  have hφ1 := IsManifold.maximalAtlas_subset_of_le (m := 1) (by simp) hφ
  obtain ⟨C, U, hU, hC⟩ := Manifold.exists_lipschitzOnWith_extend (𝓡∂ 4) hφ1 hx
  obtain ⟨L, r, hr, hsub, hL⟩ := FurtherTheory.exists_lipschitzOnWith_extend_symm (𝓡∂ 4) hφ1 hx
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (φ.open_source.mem_nhds hx))
  have hco : ∀ y, reorder (coords φ y) = φ.extend (𝓡∂ 4) y := fun y =>
    reorder.apply_symm_apply _
  have hlow : ∀ y ∈ ball x ε, ∀ s ∈ S ∩ ball x ε, axisDist (coords φ y) ≤ C * dist y s :=
    fun y hy s hs => by
      refine (axisDist_le_norm ((hS s (hεU hs.2).2).1 hs.1)).trans ?_
      rw [hco, hco, ← dist_eq_norm]
      exact hC.dist_le_mul _ (hεU hy).1 _ (hεU hs.2).1
  have hax : axisPoint (coords φ x) = coords φ x := by
    obtain ⟨h1, h2, h3⟩ := (hS x hx).1 hxS
    funext i
    fin_cases i <;> simp [axisPoint, h1, h2, h3]
  have hlim : Tendsto (φ.extend (𝓡∂ 4)) (𝓝 x) (𝓝 (φ.extend (𝓡∂ 4) x)) := φ.continuousAt_extend hx
  have hlim' : Tendsto (fun y => reorder (axisPoint (coords φ y))) (𝓝 x)
      (𝓝 (φ.extend (𝓡∂ 4) x)) := by
    have hc : Continuous fun w : EuclideanSpace ℝ (Fin 4) => reorder (axisPoint (reorder.symm w)) :=
      reorder.continuous.comp ((continuous_single 0).comp
        ((continuous_apply 0).comp reorder.symm.continuous))
    have := (hc.tendsto _).comp hlim
    rwa [show reorder (axisPoint (reorder.symm (φ.extend (𝓡∂ 4) x))) = φ.extend (𝓡∂ 4) x from
      (congrArg reorder hax).trans (hco x)] at this
  refine ⟨1 / (C + 1), L, by positivity, ?_⟩
  filter_upwards [ball_mem_nhds x (half_pos hε), hlim (ball_mem_nhds _ hr),
    hlim' (ball_mem_nhds _ hr)] with y hy hyr hyr'
  have hyε : y ∈ ball x ε := ball_subset_ball (by linarith) hy
  constructor
  · rw [one_div_mul_eq_div, le_infDist ⟨x, hxS⟩]
    refine fun s hs => (div_le_iff₀' (by positivity)).2 ?_
    have h0 : 0 ≤ dist y s := dist_nonneg
    by_cases hsε : s ∈ ball x ε
    · linarith [hlow y hyε s ⟨hs, hsε⟩]
    · have h1 := hlow y hyε x ⟨hxS, mem_ball_self hε⟩
      have h2 : dist y x ≤ dist y s := by
        rw [mem_ball, not_lt] at hsε
        linarith [dist_triangle_left s x y, mem_ball.1 hy]
      nlinarith [C.2, mul_le_mul_of_nonneg_left h2 C.2]
  · have hy0 : φ.extend (𝓡∂ 4) y ∈ ball (φ.extend (𝓡∂ 4) x) r ∩ range (𝓡∂ 4) := ⟨hyr, _, rfl⟩
    have hz0 : reorder (axisPoint (coords φ y)) ∈
        ball (φ.extend (𝓡∂ 4) x) r ∩ range (𝓡∂ 4) := ⟨hyr', by
      rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ (reorder (axisPoint (coords φ y))) 0
      rw [reorder_apply_zero]
      simp [axisPoint]⟩
    have hmem : (φ.extend (𝓡∂ 4)).symm (reorder (axisPoint (coords φ y))) ∈ S := by
      refine (hS _ (φ.extend_source (I := 𝓡∂ 4) ▸ (φ.extend (𝓡∂ 4)).map_target (hsub hz0))).2 ?_
      rw [coords, (φ.extend (𝓡∂ 4)).right_inv (hsub hz0), reorder.symm_apply_apply]
      simp [axisPoint]
    refine (infDist_le_dist_of_mem hmem).trans ?_
    have h := hL.dist_le_mul _ hy0 _ hz0
    rwa [φ.extend_left_inv (hεU hyε).2, dist_eq_norm, ← hco, norm_sub_axisPoint] at h

/-- **The Riemannian distance to a link is a distance to the link.** -/
theorem isKnotDistance_infDist [CompactSpace W] (hK : IsBoundaryLink K)
    (hne : (⋃ j, K j).Nonempty) : IsKnotDistance K fun x => infDist x (⋃ j, K j) := by
  obtain ⟨ρ, -, -, -, hρ⟩ := exists_isKnotDistance hK
  refine ⟨continuous_infDist_pt _, fun x => infDist_nonneg, fun x =>
    ((isClosed_iUnion_of_finite fun j => (hK.2 j).1).mem_iff_infDist_zero hne).symm,
    fun x hx => ?_⟩
  obtain ⟨φ, hφ, -, -, hxφ, hS, -⟩ := hρ x hx
  obtain ⟨c, C, hc, h⟩ := eventually_infDist_bounds hφ hS hxφ hx
  exact exists_chart_of_eventually hφ hS hxφ hc h

/-- **The distances to a link are the continuous functions that are comparable with the Riemannian
distance to it**, on a compact Riemannian four-manifold with boundary. -/
theorem isKnotDistance_iff_infDist [CompactSpace W] (hK : IsBoundaryLink K)
    (hne : (⋃ j, K j).Nonempty) : IsKnotDistance K ρ ↔ Continuous ρ ∧ ∃ c C : ℝ, 0 < c ∧
      ∀ x, c * infDist x (⋃ j, K j) ≤ ρ x ∧ ρ x ≤ C * infDist x (⋃ j, K j) := by
  have hd := isKnotDistance_infDist hK hne
  constructor
  · intro hρ
    choose L hL h using hρ.eventually_comparable hd
    obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => {y |
      ρ y ≤ L x * infDist y (⋃ j, K j) ∧ infDist y (⋃ j, K j) ≤ L x * ρ y}) fun x _ => h x
    have hA : ∀ x ∈ t, L x ≤ 1 + ∑ x ∈ t, L x := fun x hx =>
      (Finset.single_le_sum (fun x _ => (hL x).le) hx).trans (by linarith)
    have hA0 : 0 < 1 + ∑ x ∈ t, L x := by
      linarith [Finset.sum_nonneg fun x (_ : x ∈ t) => (hL x).le]
    refine ⟨hρ.1, 1 / (1 + ∑ x ∈ t, L x), 1 + ∑ x ∈ t, L x, by positivity, fun y => ?_⟩
    obtain ⟨x, hx, h1, h2⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    rw [one_div_mul_eq_div, div_le_iff₀' hA0]
    exact ⟨h2.trans (mul_le_mul_of_nonneg_right (hA x hx) (hρ.2.1 y)),
      h1.trans (mul_le_mul_of_nonneg_right (hA x hx) infDist_nonneg)⟩
  · rintro ⟨hc, c, C, hc0, h⟩
    have h0 : ∀ x, 0 ≤ ρ x := fun x => (mul_nonneg hc0.le infDist_nonneg).trans (h x).1
    refine ⟨hc, h0, fun x => ?_, fun x hx => ?_⟩
    · rw [← hd.2.2.1 x]
      refine ⟨fun hx => ?_, fun hx => le_antisymm ?_ (h0 x)⟩
      · have := (h x).1
        rw [hx] at this
        exact le_antisymm (nonpos_of_mul_nonpos_right this hc0) infDist_nonneg
      · simpa [hx] using (h x).2
    · obtain ⟨φ, hφ, c', C', hxφ, hS, hc', hb⟩ := hd.2.2.2 x hx
      refine ⟨φ, hφ, c * c', max C 0 * C', hxφ, hS, mul_pos hc0 hc', fun z hz => ?_⟩
      obtain ⟨b1, b2⟩ := hb z hz
      rw [mul_assoc, mul_assoc]
      exact ⟨(mul_le_mul_of_nonneg_left b1 hc0.le).trans (h _).1, (h _).2.trans
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) infDist_nonneg).trans
          (mul_le_mul_of_nonneg_left b2 (le_max_right _ _)))⟩

end KapustinWitten
