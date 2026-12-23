/-
Equations for metrics which converge, and small functions, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Spaces

/-!
# Equations for metrics which converge over orbifolds

The equations of anti-self-duality for two metrics which are close to each other differ by a small
multiple of the curvature.

Functions which are bounded and converge to zero in measure are small in all Lebesgue spaces.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.IsSmallOn`: functions which are bounded on a set and
  converge there to zero in measure.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.eventually_norm_equation_sub_le`: the
  equations for metrics which converge.
* `FurtherProofs.Orbifold.MetricFrame.IsSmallOn.eventually_exists_eLpNorm_le`: small functions in
  Lebesgue spaces.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4}

/-- **The equations for metrics which converge** differ by a small multiple of the curvature. -/
theorem IsSmoothFamily.eventually_norm_equation_sub_le [I.Boundaryless] {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {G : Λ → T.Stretch} (hG : IsSmoothFamily G)
    (F : QuaternionBundle T) {K : Set M} (hK : IsCompact K) (l₀ : Λ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in 𝓝 l₀, ∀ x ∈ K, ∀ A : M → FormSpace, F.forms.IsSmoothAt A x →
      ‖F.theory.equation (G l₀) A x - F.theory.equation (G l) A x‖ ≤
        ε * √((F.stretch (G l₀)).energyDensity ((G l₀).components A) x) := by
  filter_upwards [hG.eventually_norm_curvature_sub_le F hK l₀ (show 0 < ε / 4 by positivity)] with
    l h x hx A hA
  set e := √((F.stretch (G l₀)).energyDensity ((G l₀).components A) x)
  have h1 (i : Fin 3) : ‖(F.stretch (G l₀)).selfDualCurvature ((G l₀).components A) i x -
      (F.stretch (G l)).selfDualCurvature ((G l).components A) i x‖ ≤ ε / 2 * e := by
    have h2 := h x hx A hA
    have h3 : (F.stretch (G l₀)).selfDualCurvature ((G l₀).components A) i x -
        (F.stretch (G l)).selfDualCurvature ((G l).components A) i x =
        -(((F.stretch (G l)).curvature ((G l).components A) 0 i.succ x -
          (F.stretch (G l₀)).curvature ((G l₀).components A) 0 i.succ x) +
          ((F.stretch (G l)).curvature ((G l).components A) (i + 1).succ (i + 2).succ x -
          (F.stretch (G l₀)).curvature ((G l₀).components A) (i + 1).succ (i + 2).succ x)) := by
      rw [sub_add_sub_comm, neg_sub]
      rfl
    rw [h3, norm_neg]
    calc _ ≤ ε / 4 * e + ε / 4 * e := (norm_add_le _ _).trans (add_le_add (h2 _ _) (h2 _ _))
      _ = ε / 2 * e := by ring
  have he : 0 ≤ ε * e := by positivity
  refine abs_le_of_sq_le_sq' ?_ he |>.2
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Fin.sum_univ_three]
  have h2 (i : Fin 3) : ‖(F.theory.equation (G l₀) A x - F.theory.equation (G l) A x) i.succ‖ ^ 2 ≤
      (ε / 2 * e) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h1 i) 2
  have h3 : (F.theory.equation (G l₀) A x - F.theory.equation (G l) A x) 0 = 0 :=
    sub_self (0 : ℍ[ℝ])
  rw [h3, norm_zero]
  nlinarith [h2 0, h2 1, h2 2]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {ι : Type*}
  {𝓁 : Filter ι} {b : ℝ≥0} {V : Set M} {f : ι → M → FormSpace}

/-- The functions `f n` are bounded by `b` on the set `V` and converge there to zero in measure. -/
structure IsSmallOn (T : MetricFrame I M 4) (b : ℝ≥0) (V : Set M) (𝓁 : Filter ι)
    (f : ι → M → FormSpace) : Prop where
  norm_le : ∀ᶠ n in 𝓁, ∀ y ∈ V, ‖f n y‖ ≤ b
  volume_le (δ : ℝ) : 0 < δ → ∀ᶠ n in 𝓁, T.volume {y ∈ V | δ < ‖f n y‖} ≤ ENNReal.ofReal δ

/-- Functions which converge to zero uniformly. -/
theorem isSmallOn_of_forall (h : ∀ δ > 0, ∀ᶠ n in 𝓁, ∀ y ∈ V, ‖f n y‖ ≤ δ) (hb : 0 < b) :
    T.IsSmallOn b V 𝓁 f where
  norm_le := h b hb
  volume_le δ hδ := (h δ hδ).mono fun n hn => by
    have h1 : {y ∈ V | δ < ‖f n y‖} = ∅ := eq_empty_of_forall_notMem fun y hy =>
      (hn y hy.1).not_gt hy.2
    simp [h1]

/-- Functions which are zero or equal to small ones. -/
theorem IsSmallOn.of_eventually {V' : Set M} {f' : ι → M → FormSpace} (h : T.IsSmallOn b V 𝓁 f)
    (h0 : ∀ᶠ n in 𝓁, ∀ y ∈ V', f' n y = 0 ∨ y ∈ V ∧ f' n y = f n y) :
    T.IsSmallOn b V' 𝓁 f' where
  norm_le := by
    filter_upwards [h.norm_le, h0] with n h1 h2 y hy
    obtain h3 | ⟨hyV, h3⟩ := h2 y hy
    · simp [h3]
    · exact h3 ▸ h1 y hyV
  volume_le δ hδ := by
    filter_upwards [h.volume_le δ hδ, h0] with n h1 h2
    have h3 : {y ∈ V' | δ < ‖f' n y‖} ⊆ {y ∈ V | δ < ‖f n y‖} := fun y hy => by
      obtain h3 | ⟨hyV, h3⟩ := h2 y hy.1
      · exact absurd hy.2 (by simp [h3, hδ.le])
      · exact ⟨hyV, h3 ▸ hy.2⟩
    exact (measure_mono h3).trans h1

/-- Small functions for another metric. -/
theorem IsSmallOn.stretch [I.Boundaryless] (h : T.IsSmallOn b V 𝓁 f) {G : T.Stretch} {K : Set M}
    (hK : IsCompact K) (hG : ∀ x ∉ K, G.toFun x = 1) : (T.stretch G).IsSmallOn b V 𝓁 f := by
  obtain ⟨C, hC1, hvol, -⟩ := G.exists_volume_le hK hG
  refine ⟨h.norm_le, fun δ hδ => ?_⟩
  have hC0 : (0 : ℝ) < C := one_pos.trans_le (by exact_mod_cast hC1)
  filter_upwards [h.volume_le _ (lt_min hδ (div_pos hδ hC0))] with n hn
  have h1 : {y ∈ V | δ < ‖f n y‖} ⊆ {y ∈ V | min δ (δ / C) < ‖f n y‖} := fun y hy =>
    ⟨hy.1, (min_le_left _ _).trans_lt hy.2⟩
  refine (hvol _).trans ((mul_le_mul' le_rfl (((measure_mono h1).trans hn).trans
    (ENNReal.ofReal_le_ofReal (min_le_right _ _)))).trans_eq ?_)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg, mul_div_cancel₀ _ hC0.ne']

/-- **Small functions in Lebesgue spaces.**  On a set of finite volume they are bounded by
functions whose norm is small. -/
theorem IsSmallOn.eventually_exists_eLpNorm_le (h : T.IsSmallOn b V 𝓁 f) {W : Set M} (hWV : W ⊆ V)
    (hW : T.volume W ≠ ⊤) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in 𝓁, ∃ g : M → ℝ, Measurable g ∧ (∀ y ∈ W, ‖f n y‖ ≤ g y) ∧
      eLpNorm g p (T.volume.restrict W) ≤ ε := by
  have hp0 : p ≠ 0 := (one_pos.trans_le hp).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have h2 : Tendsto (fun δ : ℝ => T.volume W ^ p.toReal⁻¹ * ENNReal.ofReal δ +
      b * ENNReal.ofReal δ ^ (1 / p.toReal)) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have h4 := (ENNReal.Tendsto.const_mul h3 (.inr (ENNReal.rpow_ne_top_of_nonneg
      (inv_nonneg.2 hpr.le) hW))).add (ENNReal.Tendsto.const_mul
        ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp h3)
        (.inr (ENNReal.coe_ne_top (r := b))))
    simpa [ENNReal.zero_rpow_of_pos (inv_pos.2 hpr)] using h4
  obtain ⟨δ, hδε, hδ⟩ := ((h2.eventually_le_const hε).and self_mem_nhdsWithin).exists
  filter_upwards [h.norm_le, h.volume_le δ hδ] with n hn hn'
  set S := toMeasurable T.volume {y ∈ V | δ < ‖f n y‖}
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  refine ⟨(fun _ => δ) + S.indicator fun _ => (b : ℝ), measurable_const.add
    (measurable_const.indicator hS), fun y hy => ?_, ?_⟩
  · by_cases hy' : δ < ‖f n y‖
    · have h3 : y ∈ S := subset_toMeasurable _ _ ⟨hWV hy, hy'⟩
      simpa [h3] using (hn y (hWV hy)).trans (le_add_of_nonneg_left (le_of_lt hδ))
    · exact (not_lt.1 hy').trans (le_add_of_nonneg_right (indicator_nonneg (by simp) y))
  refine (eLpNorm_add_le aestronglyMeasurable_const (aestronglyMeasurable_const.indicator hS)
    hp).trans ((add_le_add ?_ ?_).trans hδε)
  · refine (eLpNorm_le_of_ae_bound (C := δ) (.of_forall fun _ => ?_)).trans_eq ?_
    · rw [Real.norm_of_nonneg (le_of_lt hδ)]
    · rw [Measure.restrict_apply_univ]
  · rw [eLpNorm_indicator_const hS hp0 hp']
    have h3 : ‖(b : ℝ)‖ₑ = b := by simp
    rw [h3]
    gcongr
    exact (Measure.restrict_apply_le _ _).trans ((measure_toMeasurable _).trans_le hn')

end FurtherProofs.Orbifold.MetricFrame
