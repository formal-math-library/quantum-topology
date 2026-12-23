/-
Bounds in charts for the compatible almost complex structures near a given one.
-/
import Canon.Lemmas.EmbeddedContact.Local.Coordinates
import Canon.Lemmas.EmbeddedContact.Nearby.NormalInChart
import Canon.Lemmas.FloerApplications.Taubes.Frames.MetricLength
import Canon.Lemmas.FloerApplications.Taubes.Regularity.ChartEndomorphisms

/-!
# Bounds for structures near a given one

The metrics of all compatible structures near a given one are comparable with the norm of a chart,
on its compact subsets.

## Main results

* `FarFloer.Taubes.exists_metricLength_le_chart`: the comparison of the metrics.
* `FarFloer.Taubes.exists_forall_structureInChart_sub_le`: the differences of the structures of the
  symplectisation at near points.
-/

open EmbeddedContact Filter HeegaardFloer Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {x₀ : M} {K : Set Space} {ε : ℝ}

section Metric

variable {J J' : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

theorem chartMetric_smul (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (y : Space)
    (a b : ℝ) (w w' : ℝ × Space) :
    chartMetric α J x₀ y (a • w) (b • w') = a * (b * chartMetric α J x₀ y w w') := by
  unfold chartMetric
  dsimp only
  rw [map_smul, map_smul, map_smul, metricForm_comm hα hJ, map_smul, metricForm_comm hα hJ,
    smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The metric is comparable with the norm of a chart. -/
theorem exists_forall_chartMetric_le (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 3) x₀).target) : ∃ C ≥ 1, ∀ y ∈ K,
      ∀ w w' : ℝ × Space, |chartMetric α J x₀ y w w'| ≤ C * (‖w‖ * ‖w'‖) ∧
        ‖w‖ ^ 2 ≤ C * chartMetric α J x₀ y w w := by
  have h0 := (contDiffOn_chartMetric (x₀ := x₀) hα hJ).continuousOn
  obtain ⟨C₁, hC₁⟩ := (hK.prod ((isCompact_sphere (0 : ℝ × Space) 1).prod
    (isCompact_sphere (0 : ℝ × Space) 1))).exists_bound_of_continuousOn
      (h0.mono (prod_mono hKt (subset_univ _)))
  have h1 : ContinuousOn (fun q : Space × ℝ × Space => (chartMetric α J x₀ q.1 q.2 q.2)⁻¹)
      (K ×ˢ sphere 0 1) := by
    refine ContinuousOn.inv₀ (h0.comp (f := fun q : Space × ℝ × Space => (q.1, q.2, q.2))
      (by fun_prop) fun q hq => ⟨hKt hq.1, mem_univ _⟩) fun q hq =>
        chartMetric_self_ne_zero hα hJ (hKt hq.1) ?_
    rintro h
    simpa [h] using hq.2
  obtain ⟨C₂, hC₂⟩ := (hK.prod (isCompact_sphere (0 : ℝ × Space) 1)).exists_bound_of_continuousOn h1
  have hu {w : ℝ × Space} (hw : w ≠ 0) : ‖w‖⁻¹ • w ∈ sphere (0 : ℝ × Space) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  have hs {w : ℝ × Space} (hw : w ≠ 0) : w = ‖w‖ • ‖w‖⁻¹ • w := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]
  refine ⟨max 1 (max C₁ C₂), le_max_left _ _, fun y hy w w' => ⟨?_, ?_⟩⟩
  · by_cases h : w = 0 ∨ w' = 0
    · have h2 : chartMetric α J x₀ y w w' = 0 := by
        obtain rfl | rfl := h
        · simpa using chartMetric_smul (x₀ := x₀) hα hJ y 0 1 (0 : ℝ × Space) w'
        · simpa using chartMetric_smul (x₀ := x₀) hα hJ y 1 0 w (0 : ℝ × Space)
      rw [h2, abs_zero]
      positivity
    rw [not_or] at h
    have h2 := hC₁ (y, _, _) ⟨hy, hu h.1, hu h.2⟩
    rw [hs h.1, hs h.2, chartMetric_smul hα hJ, ← hs h.1, ← hs h.2, abs_mul, abs_mul, abs_norm,
      abs_norm, mul_comm _ (‖w‖ * ‖w'‖), mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
    exact h2.trans ((le_max_left _ _).trans (le_max_right _ _))
  · by_cases h : w = 0
    · have h2 : chartMetric α J x₀ y w w = 0 := by
        simpa [h] using chartMetric_smul (x₀ := x₀) hα hJ y 0 0 w w
      rw [h2, h, norm_zero]
      simp
    have h2 := hC₂ (y, _) ⟨hy, hu h⟩
    have h3 : 0 < chartMetric α J x₀ y (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) :=
      metricForm_self_pos hα hJ _ (lineChange_ne_zero ((extChartAt (𝓡 3) x₀).map_target (hKt hy))
        (mem_extChartAt_source _) (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 h)) h))
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 h3), inv_le_iff_one_le_mul₀ h3] at h2
    have h4 : chartMetric α J x₀ y w w =
        ‖w‖ ^ 2 * chartMetric α J x₀ y (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) := by
      conv_lhs => rw [hs h]
      rw [chartMetric_smul hα hJ]
      ring
    rw [h4]
    have h5 := h2.trans (mul_le_mul_of_nonneg_right ((le_max_right C₁ C₂).trans
      (le_max_right 1 _)) h3.le)
    nlinarith [sq_nonneg ‖w‖]

/-- The metrics of two structures. -/
theorem metricForm_self_eq (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hJ' : IsCompatibleStructure α J') (x : M) (w : ℝ × Space) : metricForm α J' x w w =
      metricForm α J x w w - metricForm α J x w (complexStructure α J x
        (complexStructure α J' x w - complexStructure α J x w)) := by
  have h := isComplexPlane hα hJ x
  have h' := isComplexPlane hα hJ' x
  obtain ⟨a, u⟩ := w
  set A := contactCovector α x
  let η : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α x
  let L : Space →L[ℝ] Space := J x
  let L' : Space →L[ℝ] Space := J' x
  have h1 : A (L' u - L u) = 0 := by
    rw [map_sub]
    exact (congrArg₂ (· - ·) (h'.apply_structure u) (h.apply_structure u)).trans (sub_zero 0)
  have h2 : L (L (L' u - L u)) = -(L' u - L u) := h.structure_structure _ h1
  have h3 : complexStructure α J x (complexStructure α J' x (a, u) -
      complexStructure α J x (a, u)) = (0, L (L' u - L u)) := by
    have h4 : complexStructure α J' x (a, u) - complexStructure α J x (a, u) = (0, L' u - L u) := by
      refine Prod.ext (sub_self _) ?_
      exact add_sub_add_left_eq_sub (L' u) (L u) (a • reebVector α x)
    rw [h4]
    refine Prod.ext ?_ ?_
    · exact neg_eq_zero.2 h1
    · exact (congrArg (· + L (L' u - L u)) (zero_smul ℝ (reebVector α x))).trans (zero_add _)
  let T : Space →L[ℝ] ℝ := η.toContinuousLinearMap ![u, 0] 1
  have h5 (q : Space) : η ![u, q] = T q := congrArg η (funext fun i => by fin_cases i <;> rfl)
  rw [h3, metricForm_apply, metricForm_apply, metricForm_apply]
  change a * a + (A u * A u + η ![u, L' u]) = a * a + (A u * A u + η ![u, L u]) -
    (a * 0 + (A u * A (L (L' u - L u)) + η ![u, L (L (L' u - L u))]))
  rw [h2, h5, h5, h5, show A (L (L' u - L u)) = 0 from h.apply_structure _, map_neg, map_sub]
  ring

end Metric

variable {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}

theorem norm_structureInChart_sub_le (J J' : M → Space →L[ℝ] Space) {y : Space}
    (h : ‖chartEndomorphism J' x₀ y - chartEndomorphism J x₀ y‖ ≤ ε) (w : ℝ × Space) :
    ‖structureInChart α J' x₀ y w - structureInChart α J x₀ y w‖ ≤ ε * ‖w‖ := by
  rw [structureInChart_sub_apply, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  exact ((chartEndomorphism J' x₀ y - chartEndomorphism J x₀ y).le_opNorm w.2).trans
    (mul_le_mul h (norm_snd_le w) (norm_nonneg _) ((norm_nonneg _).trans h))

theorem norm_structureInChart_sub_sub_le (J J' : M → Space →L[ℝ] Space) {a b : Space}
    (h : ‖(chartEndomorphism J' x₀ b - chartEndomorphism J x₀ b) -
      (chartEndomorphism J' x₀ a - chartEndomorphism J x₀ a)‖ ≤ ε) (w : ℝ × Space) :
    ‖structureInChart α J' x₀ b w - structureInChart α J x₀ b w -
      (structureInChart α J' x₀ a w - structureInChart α J x₀ a w)‖ ≤ ε * ‖w‖ := by
  rw [structureInChart_sub_apply, structureInChart_sub_apply, Prod.mk_sub_mk, sub_zero,
    Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  exact (ContinuousLinearMap.le_opNorm _ w.2).trans
    (mul_le_mul h (norm_snd_le w) (norm_nonneg _) ((norm_nonneg _).trans h))

section Pointwise

variable {J J' : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {C B : ℝ} {x : M}

theorem metricLength_le_of_chartMetric (hx : x ∈ (extChartAt (𝓡 3) x₀).source) (hC1 : 1 ≤ C)
    (hC : ∀ w w' : ℝ × Space,
      |chartMetric α J x₀ (extChartAt (𝓡 3) x₀ x) w w'| ≤ C * (‖w‖ * ‖w'‖)) (w : ℝ × Space) :
    metricLength α J x w ≤ C * ‖lineChange x x₀ x w‖ := by
  have hC0 : 0 < C := one_pos.trans_le hC1
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [← chartMetric_lineChange hx]
  refine (le_abs_self _).trans ((hC _ _).trans ?_)
  nlinarith [mul_nonneg (mul_nonneg hC0.le (sub_nonneg.2 hC1)) (sq_nonneg ‖lineChange x x₀ x w‖)]

theorem norm_lineChange_le_of_chartMetric (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hJ' : IsCompatibleStructure α J')
    (hx : x ∈ (extChartAt (𝓡 3) x₀).source) (hC1 : 1 ≤ C) (hB1 : 1 ≤ B)
    (hC : ∀ w w' : ℝ × Space,
      |chartMetric α J x₀ (extChartAt (𝓡 3) x₀ x) w w'| ≤ C * (‖w‖ * ‖w'‖) ∧
        ‖w‖ ^ 2 ≤ C * chartMetric α J x₀ (extChartAt (𝓡 3) x₀ x) w w)
    (hB : ‖structureInChart α J x₀ (extChartAt (𝓡 3) x₀ x)‖ ≤ B)
    (h : ‖chartEndomorphism J' x₀ (extChartAt (𝓡 3) x₀ x) -
      chartEndomorphism J x₀ (extChartAt (𝓡 3) x₀ x)‖ ≤ (2 * C ^ 2 * B)⁻¹) (w : ℝ × Space) :
    ‖lineChange x x₀ x w‖ ≤ 2 * C * metricLength α J' x w := by
  have hC0 : 0 < C := one_pos.trans_le hC1
  have hB0 : 0 < B := one_pos.trans_le hB1
  have h1 := metricForm_self_eq hα hJ hJ' x w
  rw [← chartMetric_lineChange (J := J) hx w w,
    ← chartMetric_lineChange hx w (complexStructure α J x _),
    ← chartStructure_lineChange hx, map_sub, ← chartStructure_lineChange hx,
    ← chartStructure_lineChange hx] at h1
  set w' := lineChange x x₀ x w
  set y := extChartAt (𝓡 3) x₀ x
  have h2 := norm_structureInChart_sub_le (α := α) J J' h w'
  have h3 := (hC w' (structureInChart α J x₀ y
    (structureInChart α J' x₀ y w' - structureInChart α J x₀ y w'))).1
  have h4 := ((structureInChart α J x₀ y).le_opNorm
    (structureInChart α J' x₀ y w' - structureInChart α J x₀ y w')).trans
      (mul_le_mul hB h2 (norm_nonneg _) hB0.le)
  have h5 := (hC w' w').2
  have h6 : C * (‖w'‖ * (B * ((2 * C ^ 2 * B)⁻¹ * ‖w'‖))) = (2 * C)⁻¹ * ‖w'‖ ^ 2 := by
    field_simp
  have h7 := (le_abs_self _).trans (h3.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h4 (norm_nonneg w')) hC0.le).trans_eq h6))
  have h8 : ‖w'‖ ^ 2 ≤ 2 * C * metricForm α J' x w w := by
    rw [h1]
    have h9 : 2 * C * ((2 * C)⁻¹ * ‖w'‖ ^ 2) = ‖w'‖ ^ 2 := by field_simp
    have h10 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 2 * C by positivity)
    rw [h9] at h10
    change _ ≤ 2 * C * (_ - chartMetric α J x₀ y w' (structureInChart α J x₀ y
      (structureInChart α J' x₀ y w' - structureInChart α J x₀ y w')))
    linarith
  rw [← sq_metricLength hα hJ'] at h8
  have h9 : 0 ≤ metricLength α J' x w := Real.sqrt_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 2 * C by positivity) (show 0 ≤ 2 * C - 1 by linarith))
    (sq_nonneg (metricLength α J' x w))]

end Pointwise

/-- **The metrics of the structures near a given one** are comparable with the norm of a chart. -/
theorem exists_metricLength_le_chart (hα : IsContactForm o α)
    (J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 3) x₀).target) : ∃ C ≥ 1,
      (∀ x ∈ (extChartAt (𝓡 3) x₀).source, extChartAt (𝓡 3) x₀ x ∈ K → ∀ w,
        metricLength α J.1 x w ≤ C * ‖lineChange x x₀ x w‖) ∧
      ∀ᶠ J' in 𝓝 J, ∀ x ∈ (extChartAt (𝓡 3) x₀).source, extChartAt (𝓡 3) x₀ x ∈ K → ∀ w,
        ‖lineChange x x₀ x w‖ ≤ C * metricLength α J'.1 x w := by
  obtain ⟨C, hC1, hC⟩ := exists_forall_chartMetric_le hα J.2 hK hKt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_structureInChart hα J.2 x₀).continuousOn.mono hKt)
  have hC0 : 0 < C := one_pos.trans_le hC1
  refine ⟨2 * C, by linarith, fun x hx hxK w => ?_, ?_⟩
  · refine (metricLength_le_of_chartMetric hx hC1 (fun w w' => (hC _ hxK w w').1) w).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  filter_upwards [eventually_norm_chartEndomorphism_sub_le J hK hKt
    (show 0 < (2 * C ^ 2 * max 1 B)⁻¹ by positivity)] with J' hJ' x hx hxK w
  exact norm_lineChange_le_of_chartMetric hα J.2 J'.2 hx hC1 (le_max_left _ _) (hC _ hxK)
    ((hB _ hxK).trans (le_max_right _ _)) (hJ' _ hxK).1 w

/-- **Structures near a given one**: the differences of their values at near points. -/
theorem exists_forall_structureInChart_sub_le (hα : IsContactForm o α)
    (J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 3) x₀).target) (hε : 0 < ε) : ∃ r > 0, ∀ᶠ J' in 𝓝 J,
      ∀ y ∈ K, ∀ a ∈ ball y r, ∀ b ∈ ball y r,
        ‖structureInChart α J'.1 x₀ a - structureInChart α J.1 x₀ y‖ ≤ ε ∧
        ‖structureInChart α J'.1 x₀ b - structureInChart α J'.1 x₀ a -
          fderiv ℝ (structureInChart α J.1 x₀) y (b - a)‖ ≤ ε * ‖b - a‖ := by
  have hS := contDiffOn_structureInChart hα J.2 x₀
  have hO := isOpen_extChartAt_target (I := 𝓡 3) x₀
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((hS.fderiv_of_isOpen hO (m := ∞) (by simp)).continuousOn.mono hKt)
  obtain ⟨r₁, hr₁, h1⟩ := exists_forall_norm_sub_sub_fderiv_le hO hS hK hKt (half_pos hε)
  obtain ⟨r₂, hr₂, h2⟩ := hK.exists_cthickening_subset_open hO hKt
  set r := min (min r₁ r₂) (ε / (2 * (|B| + ε)))
  have hr : 0 < r := by positivity
  have hrK {y a : Space} (hy : y ∈ K) (ha : a ∈ ball y r) : a ∈ cthickening r₂ K :=
    mem_cthickening_of_dist_le a y _ _ hy ((mem_ball.1 ha).le.trans
      ((min_le_left _ _).trans (min_le_right _ _)))
  have hr1 : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨r, hr, ?_⟩
  filter_upwards [eventually_norm_chartEndomorphism_sub_le J hK.cthickening h2 (half_pos hε)]
    with J' hJ' y hy a ha b hb
  have hop (L L' : ℝ × Space →L[ℝ] ℝ × Space) {c : ℝ} (hc : 0 ≤ c)
      (h : ∀ w, ‖L w - L' w‖ ≤ c * ‖w‖) : ‖L - L'‖ ≤ c :=
    ContinuousLinearMap.opNorm_le_bound _ hc h
  constructor
  · have h3 := hop _ _ (half_pos hε).le
      (norm_structureInChart_sub_le (α := α) J.1 J'.1 (hJ' a (hrK hy ha)).1)
    have h4 := (h1 y hy y (mem_ball_self hr₁) a (ball_subset_ball hr1 ha)).2
    have h5 := ((fderiv ℝ (structureInChart α J.1 x₀) y).le_opNorm (a - y)).trans
      (mul_le_mul_of_nonneg_right ((hB y hy).trans (le_abs_self B)) (norm_nonneg _))
    have h6 : (|B| + ε) * ‖a - y‖ ≤ ε / 2 := by
      have h7 : ‖a - y‖ ≤ ε / (2 * (|B| + ε)) :=
        (mem_ball_iff_norm.1 ha).le.trans (min_le_right _ _)
      refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq ?_
      field_simp
    have h7 : structureInChart α J'.1 x₀ a - structureInChart α J.1 x₀ y =
        (structureInChart α J'.1 x₀ a - structureInChart α J.1 x₀ a) +
        ((structureInChart α J.1 x₀ a - structureInChart α J.1 x₀ y -
          fderiv ℝ (structureInChart α J.1 x₀) y (a - y)) +
          fderiv ℝ (structureInChart α J.1 x₀) y (a - y)) := by abel
    rw [h7]
    refine (norm_add_le _ _).trans ((add_le_add h3 ((norm_add_le _ _).trans
      (add_le_add h4 h5))).trans ?_)
    nlinarith [mul_nonneg hε.le (norm_nonneg (a - y))]
  · have h3 := (h1 y hy a (ball_subset_ball hr1 ha) b (ball_subset_ball hr1 hb)).2
    have hd {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}} {a : Space}
        (ha : a ∈ ball y r) : DifferentiableAt ℝ (chartEndomorphism J.1 x₀) a :=
      ((J.2.1 x₀).contDiffAt (hO.mem_nhds (h2 (hrK hy ha)))).differentiableAt (by simp)
    have h4 := (convex_ball y r).norm_image_sub_le_of_norm_fderiv_le
      (f := chartEndomorphism J'.1 x₀ - chartEndomorphism J.1 x₀) (C := ε / 2)
      (fun x hx => (hd hx).sub (hd hx)) (fun x hx => by
        rw [fderiv_sub (hd hx) (hd hx)]
        exact (hJ' x (hrK hy hx)).2) ha hb
    have h5 := hop (structureInChart α J'.1 x₀ b - structureInChart α J.1 x₀ b)
      (structureInChart α J'.1 x₀ a - structureInChart α J.1 x₀ a) (c := ε / 2 * ‖b - a‖)
      (by positivity) (norm_structureInChart_sub_sub_le (α := α) J.1 J'.1 h4)
    have h6 : structureInChart α J'.1 x₀ b - structureInChart α J'.1 x₀ a -
        fderiv ℝ (structureInChart α J.1 x₀) y (b - a) =
        (structureInChart α J'.1 x₀ b - structureInChart α J.1 x₀ b -
          (structureInChart α J'.1 x₀ a - structureInChart α J.1 x₀ a)) +
        (structureInChart α J.1 x₀ b - structureInChart α J.1 x₀ a -
          fderiv ℝ (structureInChart α J.1 x₀) y (b - a)) := by abel
    rw [h6]
    refine (norm_add_le _ _).trans ((add_le_add h5 h3).trans_eq ?_)
    ring

end FarFloer.Taubes
