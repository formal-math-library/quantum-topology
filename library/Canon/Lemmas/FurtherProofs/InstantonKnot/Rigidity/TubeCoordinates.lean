/-
The coordinates of a flat tube.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.FlatTube

/-!
# The coordinates of a flat tube

The coordinates of a flat tube are a local diffeomorphism, and two points of the space of the
coordinates belong to one point of the tube if and only if they differ by a multiple of the period.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.isLocalDiffeomorphAt_map`
* `FurtherProofs.InstantonKnot.FlatTube.coord_map`
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ ρ : ℝ} {v w : ℝ × EuclideanSpace ℝ (Fin 3)}

theorem isOpen_tubeDomain (σ ρ : ℝ) : IsOpen (tubeDomain σ ρ) :=
  (isOpen_lt continuous_const continuous_snd.norm).inter
    (isOpen_lt continuous_snd.norm continuous_const)

/-- A vector is the combination of the basis with its coordinates. -/
theorem sum_smul_tubeVec (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    ∑ i, (Fin.cons v.1 v.2 : Fin 4 → ℝ) i • tubeVec i = v := by
  refine Prod.ext ?_ ?_
  · simp [tubeVec, Fin.sum_univ_succ]
  · ext j
    fin_cases j <;> simp [tubeVec, Fin.sum_univ_succ]

namespace FlatTube

variable {T : MetricFrame I M 4} {ℓ c : ℝ} (U : FlatTube T ℓ c σ ρ)

/-- The coordinates are periodic. -/
theorem map_add_period (hv : v ∈ tubeDomain σ ρ) (n : ℤ) :
    U.map (v.1 + n * ℓ, v.2) = U.map v :=
  ((U.map_eq_iff (w := (v.1 + n * ℓ, v.2)) hv hv).2 ⟨rfl, n, rfl⟩).symm

/-- The coordinates of a point, up to the period. -/
theorem coord_map (hv : v ∈ tubeDomain σ ρ) :
    U.coord (U.map v) ∈ tubeDomain σ ρ ∧ U.map (U.coord (U.map v)) = U.map v ∧
      (U.coord (U.map v)).2 = v.2 ∧ ∃ n : ℤ, (U.coord (U.map v)).1 = v.1 + n * ℓ := by
  have h : ∃ w ∈ tubeDomain σ ρ, U.map w = U.map v := ⟨v, hv, rfl⟩
  have h1 := Function.invFunOn_mem h
  have h2 := Function.invFunOn_eq h
  obtain ⟨h3, h4⟩ := (U.map_eq_iff hv h1).1 h2.symm
  exact ⟨h1, h2, h3.symm, h4⟩

/-- The derivative of the coordinates. -/
theorem mfderiv_map_apply (hv : v ∈ tubeDomain σ ρ) (a : ℝ × EuclideanSpace ℝ (Fin 3)) :
    mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I U.map v a =
      ∑ i, (Fin.cons a.1 a.2 : Fin 4 → ℝ) i • c • T.gauge U.gauge i (U.map v) := by
  conv_lhs => rw [← sum_smul_tubeVec a]
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [← U.mfderiv_map i hv]
  exact map_smul _ _ _

include U in
/-- The scale is not zero. -/
theorem scale_ne_zero (hℓ : 0 < ℓ) (hv : v ∈ tubeDomain σ ρ) : c ≠ 0 := by
  rintro rfl
  have hU := U.contMDiffOn_map
  have hO := isOpen_tubeDomain σ ρ
  set φ := extChartAt I (U.map v)
  -- the coordinates in a chart have the derivative zero
  have h1 : ∀ᶠ w in 𝓝 v, w ∈ tubeDomain σ ρ ∧ U.map w ∈ φ.source :=
    Filter.inter_mem (hO.mem_nhds hv) ((hU.contMDiffAt
      (hO.mem_nhds hv)).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 (w) (hw : w ∈ Metric.ball v ε) :
      HasFDerivAt (φ ∘ U.map) (0 : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] E) w := by
    obtain ⟨h4, h5⟩ := h2 w hw
    rw [extChartAt_source] at h5
    have h6 := (mdifferentiableAt_extChartAt (I := I) h5).hasMFDerivAt.comp w
      ((hU.contMDiffAt (hO.mem_nhds h4)).mdifferentiableAt (by simp)).hasMFDerivAt
    refine (hasMFDerivAt_iff_hasFDerivAt.1 h6).congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
    have h7 : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I U.map w a = 0 :=
      (U.mfderiv_map_apply h4 a).trans (by simp)
    exact (congrArg (mfderiv I 𝓘(ℝ, E) φ (U.map w)) h7).trans (map_zero _)
  -- so they are not injective
  have hδ : 0 < min (ε / 2) (ℓ / 2) := lt_min (half_pos hε) (half_pos hℓ)
  have h4 : (v.1 + min (ε / 2) (ℓ / 2), v.2) ∈ Metric.ball v ε := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos hδ, max_eq_left hδ.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have h5 := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball v ε).isPreconnected
    (fun w hw => (h3 w hw).differentiableAt.differentiableWithinAt) (fun w hw => (h3 w hw).fderiv)
    (Metric.mem_ball_self hε) h4
  obtain ⟨-, n, hn⟩ := (U.map_eq_iff hv (h2 _ h4).1).1
    (φ.injOn (h2 v (Metric.mem_ball_self hε)).2 (h2 _ h4).2 h5)
  have h6 : min (ε / 2) (ℓ / 2) = n * ℓ := add_left_cancel hn
  have h7 : (0 : ℝ) < n := by
    rw [h6] at hδ
    exact pos_of_mul_pos_left hδ hℓ.le
  have h8 : (1 : ℝ) ≤ n := by exact_mod_cast (Int.cast_pos.1 h7 : 0 < n)
  nlinarith [min_le_right (ε / 2) (ℓ / 2)]

/-- **The coordinates are a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_map [CompleteSpace E] (hℓ : 0 < ℓ) (hv : v ∈ tubeDomain σ ρ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I ∞ U.map v := by
  have hO := isOpen_tubeDomain σ ρ
  have hc := U.scale_ne_zero hℓ hv
  have hf := T.isLocalFrameOn_gauge U.gauge
  have hx := U.map_mem hv
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ⟨?_, ?_⟩
  · filter_upwards [hO.mem_nhds hv] with w hw
    exact U.contMDiffOn_map.contMDiffAt (hO.mem_nhds hw)
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h0 := (U.mfderiv_map_apply hv a).symm.trans ha
    simp only [smul_smul] at h0
    have h1 := Fintype.linearIndependent_iff.1 (hf.linearIndependent hx) _ h0
    have h2 (i) := (mul_eq_zero.1 (h1 i)).resolve_right hc
    refine Prod.ext (h2 0) ?_
    ext j
    exact h2 j.succ
  · intro y
    obtain ⟨b, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1
      (hf.generating hx (Submodule.mem_top (x := y)))
    refine ⟨(c⁻¹ * b 0, WithLp.toLp 2 fun j => c⁻¹ * b j.succ), (U.mfderiv_map_apply hv _).trans
      (Finset.sum_congr rfl fun i _ => ?_)⟩
    rw [smul_smul]
    refine congrArg (· • _) ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · show c⁻¹ * b 0 * c = b 0
      field_simp
    · show c⁻¹ * b j.succ * c = b j.succ
      field_simp

end FlatTube

end FurtherProofs.InstantonKnot
