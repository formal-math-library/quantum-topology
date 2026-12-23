/-
Inner products of one-forms on an orbifold for the metrics of a family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Embedding
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Spaces

/-!
# Inner products for the metrics of a family on an orbifold

The square-integrable one-forms for two Riemannian metrics which agree off a compact set are the
same, but their inner products differ.  The inner product for the second metric is that of the
images under a field of linear maps: the components along the new frames, times the square root of
the ratio of the volumes.  For a smooth family of metrics this map is continuous in the parameter.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.exists_embedding`: the inner products
  for the metrics of a family.
* `FurtherProofs.Orbifold.MetricFrame.Stretch.componentMap_eq_sum`: the components along the
  new frames in terms of the entries.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace
open InstantonKnot.MetricFrame (entryMap)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {G : Λ → T.Stretch} {K : Set X}

namespace IsSmoothFamily

variable (hG : IsSmoothFamily G)
include hG

/-- The determinants of the matrices are continuous. -/
theorem continuous_det : Continuous fun z : Λ × X => ((G z.1).toFun z.2).det :=
  (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_proj I X)).isQuotientMap.continuous_iff.2
    (InstantonKnot.MetricFrame.IsSmoothFamily.continuous_det hG)

/-- The entries of the matrices are close to each other on compact sets. -/
theorem eventually_abs_sub_le (hK : IsCompact K) (l₀ : Λ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l in 𝓝 l₀, ∀ x ∈ K, ∀ i j, |(G l).toFun x i j - (G l₀).toFun x i j| ≤ δ := by
  obtain ⟨L, hL, -, hKL⟩ := exists_isCompact_cover (I := I) hK isOpen_univ (subset_univ K)
  have h := InstantonKnot.MetricFrame.IsSmoothFamily.eventually_abs_sub_le hG hL l₀ hδ
  filter_upwards [h] with l hl x hx
  obtain ⟨y, hy, rfl⟩ := hKL hx
  exact hl y (interior_subset hy)

/-- The ratios of the volumes are close to each other on compact sets. -/
private theorem eventually_abs_sqrt_sub_le (hK : IsCompact K) (l₀ : Λ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l in 𝓝 l₀, ∀ x ∈ K, |√((G l).toFun x).det⁻¹ - √((G l₀).toFun x).det⁻¹| ≤ δ := by
  have h1 : Continuous fun z : Λ × X => √((G z.1).toFun z.2).det⁻¹ :=
    (hG.continuous_det.inv₀ fun z => ((G z.1).det_pos z.2).ne').sqrt
  have h2 : Continuous fun z : Λ × X =>
      |√((G z.1).toFun z.2).det⁻¹ - √((G l₀).toFun z.2).det⁻¹| :=
    (h1.sub (h1.comp (continuous_const.prodMk continuous_snd))).abs
  refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
  refine (h2.tendsto (l₀, x)).eventually (Iic_mem_nhds ?_)
  simpa using hδ

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] {b : D →L[ℝ] D}
  {c : Fin n → Fin n → D →L[ℝ] D} {Y : Λ → X → D →L[ℝ] D} [MeasurableSpace X] [BorelSpace X]
  (hK : IsCompact K) (h1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1)
  (hY : ∀ l x, Y l x = b + ∑ i, ∑ j, (G l).toFun x i j • c i j)
include hK h1 hY

omit hG [MeasurableSpace X] [BorelSpace X] h1 [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] in
private theorem exists_norm_le (l : Λ) :
    ∃ B, ∀ x ∈ K, √((G l).toFun x).det⁻¹ ≤ B ∧ ‖Y l x‖ ≤ B := by
  obtain ⟨C, hC⟩ := (G l).exists_abs_le hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((G l).continuous_det.inv₀ fun x => ((G l).det_pos x).ne').sqrt.continuousOn
  refine ⟨max B (‖b‖ + ∑ i, ∑ j, C * ‖c i j‖), fun x hx =>
    ⟨(le_abs_self _).trans ((hB x hx).trans (le_max_left _ _)), ?_⟩⟩
  rw [hY]
  refine le_trans ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le_of_le _ fun i _ =>
    norm_sum_le_of_le _ fun j _ => ?_))) (le_max_right _ _)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x hx i j) (norm_nonneg _)

omit [MeasurableSpace X] [BorelSpace X] in
/-- The fields of linear maps are close to each other. -/
private theorem eventually_norm_sub_le (l₀ : Λ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ l in 𝓝 l₀, ∀ x,
    ‖√((G l).toFun x).det⁻¹ • Y l x - √((G l₀).toFun x).det⁻¹ • Y l₀ x‖ ≤ ε := by
  obtain ⟨B, hB⟩ := exists_norm_le hK hY l₀
  set B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  set N := ∑ i, ∑ j, ‖c i j‖
  have hN : 0 ≤ N := by positivity
  set δ := min 1 (ε / (B' + N + B' * N + 1))
  have hδ : 0 < δ := by positivity
  filter_upwards [hG.eventually_abs_sqrt_sub_le hK l₀ hδ, hG.eventually_abs_sub_le hK l₀ hδ]
    with l h2 h3 x
  by_cases hx : x ∈ K
  · have h4 : ‖Y l x - Y l₀ x‖ ≤ δ * N := by
      rw [hY, hY, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine norm_sum_le_of_le _ fun j _ => ?_
      rw [← sub_smul, norm_smul]
      exact mul_le_mul_of_nonneg_right (h3 x hx i j) (norm_nonneg _)
    have h5 : √((G l).toFun x).det⁻¹ • Y l x - √((G l₀).toFun x).det⁻¹ • Y l₀ x =
        (√((G l).toFun x).det⁻¹ - √((G l₀).toFun x).det⁻¹) • (Y l₀ x + (Y l x - Y l₀ x)) +
          √((G l₀).toFun x).det⁻¹ • (Y l x - Y l₀ x) := by
      rw [add_sub_cancel, sub_smul, smul_sub]
      abel
    have h6 := (hB x hx).1.trans (le_max_left B 0)
    have h7 := (hB x hx).2.trans (le_max_left B 0)
    calc _ ≤ δ * (B' + δ * N) + B' * (δ * N) := by
          rw [h5]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul]
            exact mul_le_mul (h2 x hx) ((norm_add_le _ _).trans (add_le_add h7 h4)) (norm_nonneg _)
              hδ.le
          · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_mul h6 h4 (norm_nonneg _) hB'
      _ ≤ δ * (B' + N + B' * N + 1) := by
          nlinarith [mul_le_mul_of_nonneg_right (min_le_left 1 (ε / (B' + N + B' * N + 1)))
            (mul_nonneg hδ.le hN)]
      _ ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  · rw [hY, hY, h1 l x hx, h1 l₀ x hx, sub_self, norm_zero]
    exact hε.le

omit hG [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] in
/-- The fields of linear maps are bounded. -/
private theorem memLp_top {μ : Measure X} (l : Λ) :
    MemLp (fun x => √((G l).toFun x).det⁻¹ • Y l x) ∞ μ := by
  obtain ⟨B, hB⟩ := exists_norm_le hK hY l
  have hm : StronglyMeasurable fun x => √((G l).toFun x).det⁻¹ • Y l x := by
    simp only [hY]
    exact (((G l).continuous_det.inv₀ fun x => ((G l).det_pos x).ne').sqrt.stronglyMeasurable).smul
      (stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
        Finset.stronglyMeasurable_fun_sum _ fun j _ =>
          ((G l).stronglyMeasurable_apply i j).smul stronglyMeasurable_const))
  refine memLp_top_of_bound hm.aestronglyMeasurable (max (B * B) ‖b + ∑ i, c i i‖)
    (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ K
  · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul (hB x hx).1 (hB x hx).2 (norm_nonneg _)
      ((Real.sqrt_nonneg _).trans (hB x hx).1)).trans (le_max_left _ _)
  · rw [hY, h1 l x hx]
    simp [Matrix.one_apply]

/-- **The inner products for the metrics of a family** are those of the images under a continuous
family of injective maps. -/
theorem exists_embedding [MeasurableSpace E] [BorelSpace E]
    [I.Boundaryless] (hinj : ∀ l x, Function.Injective (Y l x)) :
    ∃ e : Λ → Lp D 2 T.volume →L[ℝ] Lp D 2 T.volume, Continuous e ∧
      (∀ l, Function.Injective (e l)) ∧
        (∀ l f, e l f =ᵐ[T.volume] fun x => √((G l).toFun x).det⁻¹ • Y l x (f x)) ∧
          ∀ l f g, ⟪e l f, e l g⟫ =
            ∫ x, ⟪Y l x (f x), Y l x (g x)⟫ ∂(T.stretch (G l)).volume := by
  have hm (l) := memLp_top (μ := T.volume) hK h1 hY l
  have hp (l) (x : X) : 0 < ((G l).toFun x).det⁻¹ := inv_pos.2 ((G l).det_pos x)
  refine ⟨fun l => fieldMulL T.volume _ (hm l), continuous_fieldMulL hm fun l₀ ε hε =>
    hG.eventually_norm_sub_le hK h1 hY l₀ hε, fun l => injective_fieldMulL (hm l) fun x f g h =>
      hinj l x (smul_right_injective D (Real.sqrt_pos.2 (hp l x)).ne' h),
    fun l f => coeFn_fieldMulL (hm l) f, fun l f g => ?_⟩
  have hd : Measurable fun x => ENNReal.ofReal ((G l).toFun x).det⁻¹ :=
    (G l).continuous_det.measurable.inv.ennreal_ofReal
  rw [(G l).volume_stretch, integral_withDensity_eq_integral_toReal_smul hd
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fieldMulL (hm l) f, coeFn_fieldMulL (hm l) g] with x h2 h3
  rw [h2, h3, smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (hp l x).le, ENNReal.toReal_ofReal (hp l x).le, smul_eq_mul]

end IsSmoothFamily

theorem Stretch.componentMap_eq_sum (G : T.Stretch) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x : X) :
    G.componentMap V x = ∑ i, ∑ j, G.toFun x i j • entryMap V i j := by
  ext a k
  simp [componentMap, entryMap, Pi.single_apply]

theorem Stretch.injective_componentMap [I.Boundaryless] (G : T.Stretch) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : X) :
    Function.Injective (G.componentMap V x) := (G.componentEquiv V x).injective

end FurtherProofs.Orbifold.MetricFrame
