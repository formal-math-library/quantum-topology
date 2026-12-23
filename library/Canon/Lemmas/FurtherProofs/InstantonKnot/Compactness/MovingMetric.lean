/-
Connections which are anti-self-dual for metrics which converge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Concentration
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.EnergyBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.EnergyComparison

/-!
# Connections which are anti-self-dual for metrics which converge

Let connections be anti-self-dual near a point for the metrics of a smooth family, whose parameters
converge.  For the limit of the metrics their self-dual curvature is a small multiple of the
curvature.  It converges to zero where the energy is small.  So such connections are approximate
solutions of the equation for the limit.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.exists_norm_selfDualCurvature_le`: the
  self-dual curvature for the limit.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.exists_eventually_energyDensity_le`:
  small energy bounds the curvature.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.isApproximateSolution`: **approximate
  solutions for metrics which converge**.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {G : Λ → T.Stretch} {ι : Type*} {𝓁 : Filter ι} {l : ι → Λ} {l₀ : Λ} {A : ι → M → FormSpace}
  {x : M}

namespace MetricFrame.IsSmoothFamily

/-- **Anti-self-dual connections for metrics which converge** are almost anti-self-dual for the
limit. -/
theorem exists_norm_selfDualCurvature_le (hG : IsSmoothFamily G) (hl : Tendsto l 𝓁 (𝓝 l₀))
    (hA : ∀ n, F.IsConnection (A n)) (h : ∃ V ∈ 𝓝 x, ∀ᶠ n in 𝓁, ∀ y ∈ V, ∀ i,
      (F.stretch (G (l n))).selfDualCurvature ((G (l n)).components (A n)) i y = 0) :
    ∃ V ∈ 𝓝 x, ∀ ε > 0, ∀ᶠ n in 𝓁, ∀ y ∈ V, ∀ i,
      ‖(F.stretch (G l₀)).selfDualCurvature ((G l₀).components (A n)) i y‖ ≤
        ε * √((F.stretch (G l₀)).energyDensity ((G l₀).components (A n)) y) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨V, hV, h⟩ := h
  obtain ⟨K, hK, hKV, hKc⟩ := local_compact_nhds hV
  refine ⟨K, hK, fun ε hε => ?_⟩
  filter_upwards [hl.eventually (hG.eventually_norm_curvature_sub_le F hKc l₀ (half_pos hε)), h]
    with n h1 h2 y hy i
  have h3 := h1 y hy (A n) ((hA n).1.isSmoothAt y)
  have h4 := h2 y (hKV hy) i
  set e := √((F.stretch (G l₀)).energyDensity ((G l₀).components (A n)) y)
  have h5 : (F.stretch (G l₀)).selfDualCurvature ((G l₀).components (A n)) i y =
      -(((F.stretch (G (l n))).curvature ((G (l n)).components (A n)) 0 i.succ y -
        (F.stretch (G l₀)).curvature ((G l₀).components (A n)) 0 i.succ y) +
        ((F.stretch (G (l n))).curvature ((G (l n)).components (A n)) (i + 1).succ (i + 2).succ y -
        (F.stretch (G l₀)).curvature ((G l₀).components (A n)) (i + 1).succ (i + 2).succ y)) := by
    rw [sub_add_sub_comm, neg_sub]
    exact (sub_eq_self.2 h4).symm
  rw [h5, norm_neg]
  calc _ ≤ ε / 2 * e + ε / 2 * e := (norm_add_le _ _).trans (add_le_add (h3 _ _) (h3 _ _))
    _ = ε * e := by ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ]

/-- **Small energy bounds the curvature** of anti-self-dual connections for metrics which converge,
with one threshold for all points of a compact set. -/
theorem exists_eventually_energyDensity_le (hG : IsSmoothFamily G) (F : QuaternionBundle T)
    {K : Set M} (hK : IsCompact K) (l₀ : Λ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x, K ∈ 𝓝 x →
      ∀ {ι : Type*} {𝓁 : Filter ι} {l : ι → Λ} {A : ι → M → FormSpace}, Tendsto l 𝓁 (𝓝 l₀) →
      (∀ n, F.IsConnection (A n)) →
      (∃ V ∈ 𝓝 x, ∀ᶠ n in 𝓁, ∀ y ∈ V, ∀ i,
        (F.stretch (G (l n))).selfDualCurvature ((G (l n)).components (A n)) i y = 0) →
      (∃ V ∈ 𝓝 x, ∀ᶠ n in 𝓁, ∫⁻ y in V,
        ENNReal.ofReal ((F.stretch (G l₀)).energyDensity ((G l₀).components (A n)) y)
          ∂(T.stretch (G l₀)).volume ≤ ENNReal.ofReal ε₀) →
      ∃ V ∈ 𝓝 x, ∃ N : ℝ, ∀ᶠ n in 𝓁, ∀ y ∈ V,
        (F.stretch (G l₀)).energyDensity ((G l₀).components (A n)) y ≤ N := by
  have : ProperSpace Λ := FiniteDimensional.proper_real Λ
  obtain ⟨ε₀, hε₀, h2⟩ := hG.exists_energyDensity_le F hK (isCompact_closedBall l₀ 1)
  refine ⟨ε₀ / 8, by positivity, fun x hx {ι 𝓁 l A} hl hA ⟨V₀, hV₀, h0⟩ ⟨V₂, hV₂, h3⟩ => ?_⟩
  obtain ⟨W, hWV, hWo, hxW⟩ := mem_nhds_iff.1 (inter_mem hx (inter_mem hV₀ hV₂))
  have hWK : W ⊆ K := hWV.trans inter_subset_left
  obtain ⟨V', hV', N, hN⟩ := h2 x (mem_of_mem_nhds hx) W (hWo.mem_nhds hxW)
  refine ⟨V' ∩ K, inter_mem hV' hx, 4 * N, ?_⟩
  filter_upwards [h0, h3, hl.eventually (hG.eventually_energyDensity_le F hK l₀),
    hl.eventually (hG.eventually_volume_le hK l₀),
    hl.eventually (Metric.closedBall_mem_nhds l₀ one_pos)] with n h0 h3 h4 h5 h6 y hy
  have h7 : ∫⁻ y in W, ENNReal.ofReal ((F.stretch (G (l n))).energyDensity
      ((G (l n)).components (A n)) y) ∂(T.stretch (G (l n))).volume ≤ ENNReal.ofReal ε₀ := by
    calc _ ≤ ∫⁻ y in W, 4 * ENNReal.ofReal ((F.stretch (G l₀)).energyDensity
          ((G l₀).components (A n)) y) ∂(T.stretch (G (l n))).volume := by
          refine setLIntegral_mono' hWo.measurableSet fun y hy => ?_
          rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (h4 y (hWK hy) (A n) ((hA n).1.isSmoothAt y)).1
      _ ≤ 2 * ∫⁻ y in W, 4 * ENNReal.ofReal ((F.stretch (G l₀)).energyDensity
          ((G l₀).components (A n)) y) ∂(T.stretch (G l₀)).volume := by
          refine (lintegral_mono' (h5 W hWK hWo.measurableSet).1 le_rfl).trans_eq ?_
          rw [lintegral_smul_measure, smul_eq_mul]
      _ ≤ 8 * ENNReal.ofReal (ε₀ / 8) := by
          rw [lintegral_const_mul' _ _ (by simp), ← mul_assoc]
          exact mul_le_mul' (by norm_num) ((lintegral_mono_set fun y hy => (hWV hy).2.2).trans h3)
      _ = ENNReal.ofReal ε₀ := by
          rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num), mul_div_cancel₀]
          norm_num
  have h8 := hN (l n) h6 (A n) (hA n) (fun y hy => h0 y (hWV hy).2.1) h7 y hy.1
  exact (h4 y hy.2 (A n) ((hA n).1.isSmoothAt y)).2.trans (by linarith)

/-- **Anti-self-dual connections for metrics which converge** become anti-self-dual for the limit
where their energy is small. -/
theorem exists_eventually_norm_selfDualCurvature_le (hG : IsSmoothFamily G)
    (hl : Tendsto l 𝓁 (𝓝 l₀)) (hA : ∀ n, F.IsConnection (A n)) (h : ∃ V ∈ 𝓝 x, ∀ᶠ n in 𝓁, ∀ y ∈ V,
      ∀ i, (F.stretch (G (l n))).selfDualCurvature ((G (l n)).components (A n)) i y = 0)
    (hE : ∀ δ > 0, ∃ V ∈ 𝓝 x, ∀ᶠ n in 𝓁, ∫⁻ y in V,
      ENNReal.ofReal ((F.stretch (G l₀)).energyDensity ((G l₀).components (A n)) y)
        ∂(T.stretch (G l₀)).volume ≤ ENNReal.ofReal δ) :
    ∃ V ∈ 𝓝 x, ∀ ε > 0, ∀ᶠ n in 𝓁, ∀ y ∈ V, ∀ i,
      ‖(F.stretch (G l₀)).selfDualCurvature ((G l₀).components (A n)) i y‖ ≤ ε := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds x
  obtain ⟨ε₀, hε₀, h2⟩ := hG.exists_eventually_energyDensity_le F hKc l₀
  obtain ⟨V, hV, N, hN⟩ := h2 x hK hl hA h (hE ε₀ hε₀)
  obtain ⟨V₁, hV₁, h1⟩ := hG.exists_norm_selfDualCurvature_le hl hA h
  refine ⟨V ∩ V₁, inter_mem hV hV₁, fun ε hε => ?_⟩
  filter_upwards [hN, h1 (ε / (√N + 1)) (by positivity)] with n hn h1 y hy i
  refine (h1 y hy.2 i).trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hn y hy.1))
    (by positivity)).trans ?_)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) hε.le

end MetricFrame.IsSmoothFamily

section Perturbation

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The self-dual curvature is bounded by the left side of a perturbed equation. -/
private theorem norm_selfDualCurvature_le_norm_equation (P : Perturbation F) {B : M → FormSpace}
    (hB : F.IsConnection B) (y : M) (i : Fin 3) :
    ‖F.selfDualCurvature B i y‖ ≤ ‖P.equation B y‖ + P.bound := by
  have h1 : F.selfDualCurvature B i y = P.equation B y i.succ - P.toFun B y i.succ :=
    (add_sub_cancel_right _ _).symm
  have h2 : ‖P.toFun B y‖ ≤ P.bound := by
    have h3 := P.enorm_le y hB
    rw [enorm_eq_nnnorm] at h3
    exact_mod_cast h3
  rw [h1]
  exact (norm_sub_le _ _).trans (add_le_add (PiLp.norm_apply_le _ _)
    ((PiLp.norm_apply_le _ _).trans h2))

/-- The left side of a perturbed equation where there is no perturbation. -/
private theorem norm_equation_le (P : Perturbation F) {B : M → FormSpace} {y : M} {δ : ℝ}
    (h0 : P.toFun B y = 0) (h : ∀ i, ‖F.selfDualCurvature B i y‖ ≤ δ) :
    ‖P.equation B y‖ ≤ 2 * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (h 0)
  have h1 : P.equation B y = WithLp.toLp 2 (Fin.cons 0 fun i => F.selfDualCurvature B i y) := by
    rw [Perturbation.equation, Pi.add_apply, h0, add_zero]
    rfl
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [h1, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Fin.sum_univ_three]
  have h2 (i) := pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  simp only [Fin.cons_zero, Fin.cons_succ, norm_zero]
  nlinarith [h2 0, h2 1, h2 2]

/-- The functions `f n` are bounded by `b` on the set `V` and converge there to zero in measure. -/
structure MetricFrame.IsSmallOn (T : MetricFrame I M 4) (b : ℝ≥0) (V : Set M) (𝓁 : Filter ι)
    (f : ι → M → FormSpace) : Prop where
  norm_le : ∀ᶠ n in 𝓁, ∀ y ∈ V, ‖f n y‖ ≤ b
  volume_le (δ : ℝ) : 0 < δ → ∀ᶠ n in 𝓁, T.volume {y ∈ V | δ < ‖f n y‖} ≤ ENNReal.ofReal δ

/-- Functions which converge to zero uniformly. -/
theorem MetricFrame.isSmallOn_of_forall {V : Set M} {f : ι → M → FormSpace}
    (h : ∀ δ > 0, ∀ᶠ n in 𝓁, ∀ y ∈ V, ‖f n y‖ ≤ δ) {b : ℝ≥0} (hb : 0 < b) :
    T.IsSmallOn b V 𝓁 f where
  norm_le := h b hb
  volume_le δ hδ := (h δ hδ).mono fun n hn => by
    have h1 : {y ∈ V | δ < ‖f n y‖} = ∅ := eq_empty_of_forall_notMem fun y hy =>
      (hn y hy.1).not_gt hy.2
    simp [h1]

/-- Functions which are zero or equal to small ones. -/
theorem MetricFrame.IsSmallOn.of_eventually {b : ℝ≥0} {V V' : Set M} {f f' : ι → M → FormSpace}
    (h : T.IsSmallOn b V 𝓁 f)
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

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- If the left side of an equation is small near a point, it converges to zero in `L^p`. -/
private theorem exists_tendsto_eLpNorm {f : ι → M → FormSpace} {b : ℝ≥0}
    (h : ∃ V ∈ 𝓝 x, T.IsSmallOn b V 𝓁 f) :
    ∃ V ∈ 𝓝 x, (∀ᶠ n in 𝓁, ∀ y ∈ V, ‖f n y‖ ≤ b) ∧ ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      Tendsto (fun n => eLpNorm (f n) p (T.volume.restrict V)) 𝓁 (𝓝 0) := by
  obtain ⟨V, hV, h⟩ := h
  obtain ⟨V₁, hV₁, h1⟩ := T.exists_volume_le x one_pos
  obtain ⟨W, hWV, hWo, hxW⟩ := mem_nhds_iff.1 (inter_mem hV hV₁)
  refine ⟨W, hWo.mem_nhds hxW, h.norm_le.mono fun n hn y hy => hn y (hWV hy).1, fun p hp hp' => ?_⟩
  have hp0 : p ≠ 0 := (one_pos.trans_le hp).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have h2 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ + b * ENNReal.ofReal δ ^ (1 / p.toReal))
      (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have h4 := h3.add (ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp h3)
      (.inr (ENNReal.coe_ne_top (r := b))))
    simpa [ENNReal.zero_rpow_of_pos (inv_pos.2 hpr)] using h4
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδε, hδ⟩ := ((h2.eventually_le_const hε).and self_mem_nhdsWithin).exists
  filter_upwards [h.norm_le, h.volume_le δ hδ] with n hn hn'
  set S := toMeasurable T.volume {y ∈ V | δ < ‖f n y‖}
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  calc eLpNorm (f n) p (T.volume.restrict W)
      ≤ eLpNorm ((fun _ => δ) + S.indicator fun _ => (b : ℝ)) p (T.volume.restrict W) := by
        refine eLpNorm_mono_ae_real (ae_restrict_of_forall_mem hWo.measurableSet fun y hy => ?_)
        by_cases hy' : δ < ‖f n y‖
        · have h3 : y ∈ S := subset_toMeasurable _ _ ⟨(hWV hy).1, hy'⟩
          simpa [h3] using (hn y (hWV hy).1).trans (le_add_of_nonneg_left (le_of_lt hδ))
        · exact (not_lt.1 hy').trans (le_add_of_nonneg_right (indicator_nonneg (by simp) y))
    _ ≤ eLpNorm (fun _ => δ) p (T.volume.restrict W) +
          eLpNorm (S.indicator fun _ => (b : ℝ)) p (T.volume.restrict W) :=
        eLpNorm_add_le aestronglyMeasurable_const (aestronglyMeasurable_const.indicator hS) hp
    _ ≤ ENNReal.ofReal δ + b * ENNReal.ofReal δ ^ (1 / p.toReal) := by
        refine add_le_add ?_ ?_
        · refine (eLpNorm_le_of_ae_bound (C := δ) (.of_forall fun _ => ?_)).trans ?_
          · rw [Real.norm_of_nonneg (le_of_lt hδ)]
          · rw [Measure.restrict_apply_univ]
            exact (mul_le_mul' (ENNReal.rpow_le_one ((measure_mono
              (hWV.trans inter_subset_right)).trans h1) (by positivity)) le_rfl).trans_eq
                (one_mul _)
        · rw [eLpNorm_indicator_const hS hp0 hp']
          have h3 : ‖(b : ℝ)‖ₑ = b := by simp
          rw [h3]
          gcongr
          exact (Measure.restrict_apply_le _ _).trans ((measure_toMeasurable _).trans_le hn')
    _ ≤ ε := hδε

/-- **Approximate solutions for metrics which converge.**  Near each point the left side of the
equation for the limit converges to zero, or there is no perturbation and the connections are
anti-self-dual for the metrics which converge. -/
theorem MetricFrame.IsSmoothFamily.isApproximateSolution [FiniteDimensional ℝ Λ]
    (hG : IsSmoothFamily G) (hl : Tendsto l 𝓁 (𝓝 l₀)) (hA : ∀ n, F.IsConnection (A n))
    {P : Perturbation (F.stretch (G l₀))} {𝓠 : Set (Perturbation (F.stretch (G l₀)))} {τ : M → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hC : ∃ C : ℝ≥0, ∀ᶠ n in 𝓁, ∫⁻ x, (F.stretch (G l₀)).endDensity τ
      ((G l₀).components (A n)) x ∂(T.stretch (G l₀)).volume ≤ C)
    (hQ : ∃ t₀ : ℝ, ∀ t : ℝ, ∀ᶠ n in 𝓁, ∃ Q ∈ 𝓠, ∀ x, t₀ < τ x → τ x < t →
      Q.equation ((G l₀).components (A n)) x = 0)
    {b : ℝ≥0} (h : ∀ x, (∃ V ∈ 𝓝 x, (T.stretch (G l₀)).IsSmallOn b V 𝓁 fun n =>
        P.equation ((G l₀).components (A n))) ∨
      ∃ V ∈ 𝓝 x, ∀ᶠ n in 𝓁, ∀ y ∈ V, P.toFun ((G l₀).components (A n)) y = 0 ∧
        ∀ i, (F.stretch (G (l n))).selfDualCurvature ((G (l n)).components (A n)) i y = 0) :
    P.IsApproximateSolution 𝓠 τ ε 𝓁 fun n => (G l₀).components (A n) where
  isConnection n := (F.isConnection_components (G l₀)).2 (hA n)
  exists_energy_le := hC
  exists_norm_le x := by
    have hB (n : ι) := (F.isConnection_components (G l₀)).2 (hA n)
    rcases h x with ⟨V, hV, h⟩ | ⟨V, hV, h⟩
    · refine ⟨b + P.bound, V, hV, h.norm_le.mono fun n hn y hy i => ?_⟩
      exact ((norm_selfDualCurvature_le_norm_equation P (hB n) y i).trans
        (add_le_add (hn y hy) le_rfl)).trans (le_add_of_nonneg_right (by positivity))
    · obtain ⟨W, hW, h1⟩ := hG.exists_norm_selfDualCurvature_le hl hA
        ⟨V, hV, h.mono fun n hn y hy => (hn y hy).2⟩
      exact ⟨0, W, hW, (h1 ε hε).mono fun n hn y hy i => (hn y hy i).trans_eq (zero_add _).symm⟩
  exists_forall := by
    have hB (n : ι) := (F.isConnection_components (G l₀)).2 (hA n)
    refine ⟨max b 1 + P.bound, fun x hE => ?_⟩
    have h1 : ∃ V ∈ 𝓝 x, (T.stretch (G l₀)).IsSmallOn (max b 1) V 𝓁 fun n =>
        P.equation ((G l₀).components (A n)) := by
      obtain ⟨V, hV, h⟩ | ⟨V, hV, h⟩ := h x
      · exact ⟨V, hV, h.norm_le.mono fun n hn y hy => (hn y hy).trans (by simp), h.volume_le⟩
      obtain ⟨W, hW, h1⟩ := hG.exists_eventually_norm_selfDualCurvature_le hl hA
        ⟨V, hV, h.mono fun n hn y hy => (hn y hy).2⟩ hE
      refine ⟨V ∩ W, inter_mem hV hW, isSmallOn_of_forall (fun δ hδ => ?_) (by simp)⟩
      filter_upwards [h, h1 (δ / 2) (by positivity)] with n h h1 y hy
      exact (norm_equation_le P (h y hy.1).1 (h1 y hy.2)).trans_eq (by ring)
    obtain ⟨V, hV, h2, h3⟩ := exists_tendsto_eLpNorm (T := T.stretch (G l₀)) h1
    refine ⟨V, hV, h2.mono fun n hn y hy i => (norm_selfDualCurvature_le_norm_equation P (hB n) y
      i).trans (add_le_add (hn y hy) le_rfl), fun p hp => ?_⟩
    rcases hp with rfl | rfl
    · exact h3 _ one_le_two (by simp)
    · refine h3 _ ?_ (by finiteness)
      rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
      norm_num
  exists_eq := hQ

end Perturbation

end FurtherProofs.InstantonKnot
