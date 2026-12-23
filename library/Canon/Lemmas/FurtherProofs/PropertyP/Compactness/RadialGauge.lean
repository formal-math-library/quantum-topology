/-
Gauges near a point in which all connections with bounded curvature are small.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FrameChart
import Canon.Lemmas.FurtherProofs.PropertyP.Local.RadialGauge

/-!
# Radial gauges near a point

In the radial gauge of an adapted chart a connection is bounded by its curvature and the distance to
the centre.  So all connections whose curvature is bounded by one constant are as small as one likes
on one neighbourhood of a point, in suitable gauges.

## Main result

* `FurtherProofs.PropertyP.exists_gauge_near_point`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Metric

noncomputable section

namespace FurtherProofs.PropertyP

open Local

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {e : Fin n → (x : M) → TangentSpace I x}

/-- The components of a form in the frame are bounded by those in the coordinates. -/
theorem IsFrameChart.sum_norm_le {he : IsLocalFrameOn I E ∞ e univ} {p : Space n → M}
    {r : M → Space n} {R θ : ℝ} (h : IsFrameChart he p r R θ) (hθ : n * θ ≤ 1 / 2) {y : Space n}
    (hy : y ∈ ball 0 R) (A : Fin n → M → ℍ[ℝ]) : ∑ i, ‖A i (p y)‖ ≤
      2 * ∑ i, ‖formPullback he p A y (EuclideanSpace.single i 1)‖ := by
  have h1 (j : Fin n) : ‖A j (p y)‖ ≤ ‖formPullback he p A y (EuclideanSpace.single j 1)‖ +
      θ * ∑ i, ‖A i (p y)‖ := by
    have h2 := norm_sub_norm_le (A j (p y)) (formPullback he p A y (EuclideanSpace.single j 1))
    rw [norm_sub_rev] at h2
    linarith [h.norm_formPullback_sub_le hy A j]
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc] at h2
  have h3 := mul_le_mul_of_nonneg_right hθ
    (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (A i (p y)))
  linarith

/-- The curvature on a vector is bounded by its components. -/
theorem norm_formCurvature_le {A : Space n → Space n →L[ℝ] ℍ[ℝ]} {y w : Space n} {C : ℝ}
    (h : ∀ i, ‖formCurvature A y (EuclideanSpace.single i 1) w‖ ≤ C) (v : Space n) :
    ‖formCurvature A y v w‖ ≤ n * C * ‖v‖ := by
  have h1 : formCurvature A y v w =
      ∑ i, v i • formCurvature A y (EuclideanSpace.single i 1) w := by
    have h2 := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at h2
    conv_lhs => rw [← h2]
    simp only [formCurvature, map_sum, map_smul, sum_apply, smul_apply, Ring.lie_def,
      Finset.sum_mul, Finset.mul_sum, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1]
  refine (norm_sum_le_of_le (f := fun i => v i • formCurvature A y (EuclideanSpace.single i 1) w)
    (n := fun _ => ‖v‖ * C) Finset.univ fun i _ => ?_).trans_eq ?_
  · rw [norm_smul]
    exact mul_le_mul (PiLp.norm_apply_le v i) (h i) (norm_nonneg _) (norm_nonneg _)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- **Gauges near a point** in which all connections with bounded curvature are small. -/
theorem exists_gauge_near_point [I.Boundaryless] (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M)
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∀ A : Fin n → M → ℍ[ℝ],
      (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i) ∧ ∀ x, (A i x).re = 0) →
      (∀ i j x, ‖curvature he A i j x‖ ≤ K) → ∃ u : M → ℍ[ℝ], ∀ x ∈ U,
        (ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ ‖u x‖ = 1) ∧ ∑ i, ‖gaugeTransform e u A i x‖ ≤ ε := by
  set θ : ℝ := 1 / (2 * (n + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθn : n * θ ≤ 1 / 2 := by
    rw [hθ, mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨p, r, R₀, hp₀, hpx, -⟩ := exists_isFrameChart he x₀ Filter.univ_mem hθ0
  set K' : ℝ := |K| + 3 * θ * ∑ _i : Fin n, ∑ _j : Fin n, |K| with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set C : ℝ := 2 * (n * (n * K')) with hC
  have hC0 : 0 ≤ C := by positivity
  set R : ℝ := min R₀ (ε / (C + 1)) with hR'
  have hR : 0 < R := lt_min hp₀.pos (by positivity)
  have hCR : C * R ≤ ε := by
    have h1 := min_le_right R₀ (ε / (C + 1))
    rw [← hR', le_div_iff₀ (by positivity)] at h1
    linarith
  have hp := hp₀.mono hR (min_le_left _ _)
  refine ⟨p '' ball 0 R, hp.isOpen_image, ⟨0, mem_ball_self hR, hpx⟩, fun A hA hAK => ?_⟩
  obtain ⟨u, hu, hu1, hu2⟩ := exists_radialGauge
    (contDiffOn_formPullback (he := he) isOpen_ball hp.contMDiffOn fun i => (hA i).1)
    fun y _ v => re_formPullback (fun i x => (hA i).2 x) v
  refine ⟨u ∘ r, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hrp := hp.left_inv y hy
  have hur : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (u ∘ r) (p y) := by
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, Space n)) (p y) ?_
      (hp.contMDiffOn_inv.contMDiffAt (hp.isOpen_image.mem_nhds (mem_image_of_mem p hy)))
    rw [hrp]
    exact (hu.contDiffAt (isOpen_ball.mem_nhds hy)).contMDiffAt
  refine ⟨⟨hur, by rw [Function.comp_apply, hrp, hu1 y hy]⟩, (hp.sum_norm_le hθn hy _).trans ?_⟩
  have h1 : formPullback he p (gaugeTransform e (u ∘ r) A) y =
      gaugeForm u (formPullback he p A) y := by
    have h2 : (u ∘ r) ∘ p =ᶠ[𝓝 y] u := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      simp only [Function.comp_apply, hp.left_inv z hz]
    rw [formPullback_gaugeTransform ((hp.contMDiffOn.contMDiffAt
      (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp)) (hur.mdifferentiableAt (by simp)),
      gaugeForm, gaugeForm, h2.fderiv_eq, h2.eq_of_nhds]
  rw [h1]
  have h2 (j : Fin n) : ‖gaugeForm u (formPullback he p A) y (EuclideanSpace.single j 1)‖ ≤
      n * K' * R := by
    refine hu2 y hy _ _ fun z hz => (norm_formCurvature_le (C := K') (fun i => ?_) y).trans ?_
    · have h3 := hp.norm_formCurvature_sub_le hθ1 hz (fun i => (hA i).1) i j
      have h4 (i j : Fin n) : ‖curvature he A i j (p z)‖ ≤ |K| := (hAK i j _).trans (le_abs_self K)
      have h5 : 3 * θ * ∑ i, ∑ j, ‖curvature he A i j (p z)‖ ≤
          3 * θ * ∑ _i : Fin n, ∑ _j : Fin n, |K| := by
        gcongr
        exact h4 _ _
      linarith [h4 i j, norm_le_norm_add_norm_sub' (formCurvature (formPullback he p A) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (curvature he A i j (p z))]
    · gcongr
      exact (mem_ball_zero_iff.1 hy).le
  calc 2 * ∑ i, ‖gaugeForm u (formPullback he p A) y (EuclideanSpace.single i 1)‖
      ≤ 2 * ∑ _i : Fin n, n * K' * R := by
        gcongr
        exact h2 _
    _ = C * R := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hC]
        ring
    _ ≤ ε := hCR

end FurtherProofs.PropertyP
