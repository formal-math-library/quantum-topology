/-
Compactness of anti-self-dual connections with little charge on closed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.SmallBall
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.ClosedSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.MovingMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.OpenExtension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Charge

/-!
# Anti-self-dual connections with little charge

Let a bundle over a closed four-manifold have less charge than an instanton.  Then no energy of its
anti-self-dual connections can concentrate at a point: off the point the charge would be smaller
than that of the bundle by the charge of at least one instanton.  So these connections are compact
up to gauge equivalence, also for metrics in a compact part of a smooth family.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.exists_subseq_of_charge_lt`.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal Real
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {G : Λ → T.Stretch} {ι : Type*} {𝓁 : Filter ι} {l : ι → Λ} {l₀ : Λ}
  {A : ι → M → FormSpace}

omit [ChartedSpace H M] [IsManifold I ∞ M] in
/-- What holds near all points of a compact space holds everywhere. -/
private theorem eventually_forall {p : ι → M → Prop}
    (h : ∀ x, ∃ V ∈ 𝓝 x, ∀ᶠ n in 𝓁, ∀ y ∈ V, p n y) : ∀ᶠ n in 𝓁, ∀ y, p n y := by
  choose V hV h using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover V fun x _ => hV x
  filter_upwards [(eventually_all_finset t).2 fun x _ => h x] with n hn y
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht.2 (mem_univ y))
  exact hn x hx y hy

/-- The self-dual curvature for the limit of the metrics. -/
private theorem eventually_norm_selfDualCurvature_le (hG : IsSmoothFamily G)
    (hl : Tendsto l 𝓁 (𝓝 l₀)) (hA : ∀ n, F.IsConnection (A n))
    (h : ∀ n, F.theory.equation (G (l n)) (A n) = 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in 𝓁, ∀ y, ∀ i,
      ‖(F.stretch (G l₀)).selfDualCurvature ((G l₀).components (A n)) i y‖ ≤
        ε * √((F.stretch (G l₀)).energyDensity ((G l₀).components (A n)) y) :=
  eventually_forall fun x => by
    obtain ⟨V, hV, h1⟩ := hG.exists_norm_selfDualCurvature_le (x := x) hl hA ⟨univ, univ_mem,
      .of_forall fun n y _ i => congrArg (fun v : FormSpace => v i.succ) (congrFun (h n) y)⟩
    exact ⟨V, hV, h1 ε hε⟩

/-- The density of the energy is bounded by that of the charge. -/
private theorem eventually_energyDensity_le_chargeDensity (hG : IsSmoothFamily G)
    (hl : Tendsto l 𝓁 (𝓝 l₀)) (hA : ∀ n, F.IsConnection (A n))
    (h : ∀ n, F.theory.equation (G (l n)) (A n) = 0) : ∀ᶠ n in 𝓁, ∀ y,
      (F.stretch (G l₀)).energyDensity ((G l₀).components (A n)) y ≤
        3 * (F.stretch (G l₀)).chargeDensity ((G l₀).components (A n)) y := by
  filter_upwards [hG.eventually_norm_selfDualCurvature_le hl hA h (by norm_num : (0 : ℝ) < 1 / 3)]
    with n hn y
  have h1 (i) := pow_le_pow_left₀ (norm_nonneg _) (hn y i) 2
  simp only [mul_pow, Real.sq_sqrt ((F.stretch (G l₀)).energyDensity_nonneg _ _)] at h1
  have h2 := (F.stretch (G l₀)).energyDensity_eq (A := (G l₀).components (A n)) y
  rw [Fin.sum_univ_three] at h2
  linarith [h1 0, h1 1, h1 2]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  [T2Space M]

/-- All connections have the same charge. -/
private theorem integral_chargeDensity_eq (G : T.Stretch) {A : M → FormSpace}
    (hA : F.IsConnection A) : ∫ x, (F.stretch G).chargeDensity (G.components A) x
      ∂(T.stretch G).volume = ∫ x, F.chargeDensity 0 x ∂T.volume := by
  have h1 := QuaternionBundle.setIntegral_chargeDensity_stretch G hA .univ
  rw [setIntegral_univ, setIntegral_univ] at h1
  have hi {A : M → FormSpace} (hA : F.IsConnection A) : Integrable (F.chargeDensity A) T.volume :=
    (QuaternionBundle.continuous_chargeDensity hA).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h2 := (QuaternionBundle.integral_chargeDensity_sub_eq_zero F.isConnection_zero hA
    (.of_compactSpace _)).2
  rw [integral_sub (hi hA) (hi F.isConnection_zero), sub_eq_zero] at h2
  exact h1.trans h2

/-- **No energy concentrates at a point.** -/
private theorem exists_lintegral_le [PreconnectedSpace M] [FiniteDimensional ℝ Λ]
    (hG : IsSmoothFamily G) (hT : ∀ k, T.source k ≠ univ)
    (hq : ∫ x, F.chargeDensity 0 x ∂T.volume < 2 * π ^ 2) {𝓁 : Ultrafilter ι}
    (hl : Tendsto l 𝓁 (𝓝 l₀)) (hA : ∀ n, F.IsConnection (A n))
    (h : ∀ n, F.theory.equation (G (l n)) (A n) = 0) (x : M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V ∈ 𝓝 x, ∀ᶠ n in 𝓁, ∫⁻ y in V,
      ENNReal.ofReal ((F.stretch (G l₀)).energyDensity ((G l₀).components (A n)) y)
        ∂(T.stretch (G l₀)).volume ≤ ENNReal.ofReal δ := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  set F₀ := F.stretch (G l₀)
  set B := fun n => (G l₀).components (A n)
  have hB (n : ι) : F₀.IsConnection (B n) := (F.isConnection_components (G l₀)).2 (hA n)
  set q := ∫ x, F.chargeDensity 0 x ∂T.volume
  have hcq (n : ι) : ∫ y, F₀.chargeDensity (B n) y ∂(T.stretch (G l₀)).volume = q :=
    integral_chargeDensity_eq (G l₀) (hA n)
  have hci (n : ι) : Integrable (F₀.chargeDensity (B n)) (T.stretch (G l₀)).volume :=
    (QuaternionBundle.continuous_chargeDensity (hB n)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hei (n : ι) : Integrable (F₀.energyDensity (B n)) (T.stretch (G l₀)).volume :=
    (QuaternionBundle.continuous_energyDensity (hB n)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hec := hG.eventually_energyDensity_le_chargeDensity hl hA h
  have hsol (y : M) : ∃ V ∈ 𝓝 y, ∀ᶠ n in 𝓁, ∀ z ∈ V, ∀ i,
      (F.stretch (G (l n))).selfDualCurvature ((G (l n)).components (A n)) i z = 0 :=
    ⟨univ, univ_mem, .of_forall fun n z _ i => congrArg (fun v : FormSpace => v i.succ)
      (congrFun (h n) z)⟩
  -- the measure of the energy
  set μ := fun n => (T.stretch (G l₀)).volume.withDensity fun y =>
    ENNReal.ofReal (F₀.energyDensity (B n) y)
  have hμ : ∀ᶠ n in 𝓁, μ n univ ≤ (3 * q).toNNReal := by
    filter_upwards [hec] with n hn
    rw [withDensity_apply _ .univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      (hei n) (ae_of_all _ fun y => F₀.energyDensity_nonneg _ y), ← hcq n, ← integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (integral_mono (hei n) ((hci n).const_mul 3) hn)
  obtain ⟨ε₀, hε₀, hreg⟩ := hG.exists_eventually_energyDensity_le F isCompact_univ l₀
  have hS := PropertyP.finite_concentration hμ (ENNReal.ofReal_pos.2 hε₀)
  set S := {x | ∀ V ∈ 𝓝 x, ¬ ∀ᶠ n in 𝓁, μ n V ≤ ENNReal.ofReal ε₀}
  have hE : Module.finrank ℝ E = 4 := (Module.finrank_eq_card_basis ((T.isLocalFrameOn_gauge
    (T.index x)).toBasisAt (T.mem_source_index x))).trans (Fintype.card_fin 4)
  have hπ := sq_pos_of_pos Real.pi_pos
  -- off a small neighbourhood of the point the charge is that of the bundle
  obtain ⟨Z, hZ, hZc, -, hZn⟩ := QuaternionBundle.exists_eventually_abs_charge_compl_le (F := F₀)
    (l := (𝓁 : Filter ι)) hE hB (k := T.index x) (x := ⟨x, T.mem_source_index x⟩) (V := (S \ {x})ᶜ)
    (hasOuterExtension_opens (fun h => hT _ (congrArg SetLike.coe h)) _) (Λ := 1)
    (fun δ hδ => by
      obtain ⟨V, hV, hVn⟩ := PropertyP.exists_nhds_forall_measure_sdiff_le hμ x
        (ENNReal.ofReal_pos.2 hδ)
      exact ⟨V, hV, fun W hW => (hVn W hW).mono fun n hn => (withDensity_apply_le _ _).trans hn⟩)
    ((hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)) (fun y hy hyx => by
      have hyS : y ∉ S := fun h => hy ⟨h, hyx⟩
      obtain ⟨V, hV⟩ := not_forall.1 hyS
      obtain ⟨hV, hVn⟩ := Classical.not_imp.1 hV
      obtain ⟨U, hU, N, hN⟩ := hreg y univ_mem hl hA (hsol y) ⟨V, hV, (not_not.1 hVn).mono
        fun n hn => (withDensity_apply_le _ _).trans hn⟩
      refine ⟨U, hU, ?_⟩
      filter_upwards [hN, hG.eventually_norm_selfDualCurvature_le hl hA h
        (by positivity : 0 < 1 / (√N + 1))] with n hn hn' z hz i
      refine (hn' z i).trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hn z hz))
        (by positivity)).trans ?_)
      rw [one_div_mul_eq_div, div_le_one (by positivity)]
      linarith)
    (lt_min (by positivity : 0 < δ / 3) (by linarith : 0 < (2 * π ^ 2 - q) / 2))
  refine ⟨Z, hZ, ?_⟩
  filter_upwards [hZn, hec] with n ⟨m, hm⟩ hn
  have hc0 (y : M) : 0 ≤ F₀.chargeDensity (B n) y := by
    linarith [hn y, F₀.energyDensity_nonneg (B n) y]
  have h1 := integral_add_compl hZc.measurableSet (hci n)
  have h2 : 0 ≤ ∫ y in Z, F₀.chargeDensity (B n) y ∂(T.stretch (G l₀)).volume :=
    integral_nonneg hc0
  have h3 : 0 ≤ ∫ y in Zᶜ, F₀.chargeDensity (B n) y ∂(T.stretch (G l₀)).volume :=
    integral_nonneg hc0
  have h4 : ∫ y, F₀.chargeDensity 0 y ∂(T.stretch (G l₀)).volume = q := by
    have h4 := integral_chargeDensity_eq (G l₀) F.isConnection_zero
    rwa [show (G l₀).components (0 : M → FormSpace) = 0 from funext fun y => PiLp.ext fun i => by
      simp [Stretch.components_apply]] at h4
  rw [hcq] at h1
  rw [h4] at hm
  have h5 := abs_le.1 (hm.trans (min_le_left _ _))
  have h6 := abs_le.1 (hm.trans (min_le_right _ _))
  have h7 : m = 0 := by
    by_contra! h7
    rcases h7.lt_or_gt with h7 | h7
    · have h8 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h7
      nlinarith
    · have h8 : (1 : ℝ) ≤ m := by exact_mod_cast h7
      nlinarith
  rw [h7, Int.cast_zero, mul_zero, add_zero] at h5
  rw [← ofReal_integral_eq_lintegral_ofReal (hei n).restrict (ae_of_all _ fun y =>
    F₀.energyDensity_nonneg _ y)]
  refine ENNReal.ofReal_le_ofReal ((integral_mono (hei n).restrict ((hci n).const_mul 3).restrict
    hn).trans ?_)
  rw [integral_const_mul]
  linarith [h5.1]

/-- **The limit** along an ultrafilter. -/
private theorem exists_limit [ConnectedSpace M] [FiniteDimensional ℝ Λ] (hG : IsSmoothFamily G)
    (hT : ∀ k, T.source k ≠ univ) (hq : ∫ x, F.chargeDensity 0 x ∂T.volume < 2 * π ^ 2)
    {𝓁 : Ultrafilter ι} (hl : Tendsto l 𝓁 (𝓝 l₀)) (hA : ∀ n, F.IsConnection (A n))
    (h : ∀ n, F.theory.equation (G (l n)) (A n) = 0) :
    ∃ B, F.IsConnection B ∧ F.theory.equation (G l₀) B = 0 ∧ ∀ ε > 0, ∀ᶠ n in 𝓁,
      ∃ g ∈ F.gaugeGroup, ∀ x, ‖F.gaugeTransform g (A n) x - B x‖ ≤ ε := by
  set F₀ := F.stretch (G l₀)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ᶠ n in 𝓁, ∀ y,
      F₀.energyDensity ((G l₀).components (A n)) y ≤ N := by
    obtain ⟨ε₀, hε₀, hreg⟩ := hG.exists_eventually_energyDensity_le F isCompact_univ l₀
    choose V hV N hN using fun x => hreg x univ_mem hl hA ⟨univ, univ_mem, .of_forall fun n z _ i =>
      congrArg (fun v : FormSpace => v i.succ) (congrFun (h n) z)⟩
        (hG.exists_lintegral_le hT hq hl hA h x hε₀)
    obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover V fun x _ => hV x
    refine ⟨∑ x ∈ t, |N x|, ?_⟩
    filter_upwards [(eventually_all_finset t).2 fun x _ => hN x] with n hn y
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht.2 (mem_univ y))
    exact (hn x hx y hy).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun x => |N x|) (fun _ _ => abs_nonneg _) hx))
  obtain ⟨B, hB, hlim⟩ := F₀.exists_isSolution_of_curvature_le (K := √N)
    (fun n => (F.isConnection_components (G l₀)).2 (hA n))
    (hN.mono fun n hn i j x => (F₀.norm_curvature_le_sqrt _ i j x).trans (Real.sqrt_le_sqrt (hn x)))
    fun ε hε => by
      filter_upwards [hN, hG.eventually_norm_selfDualCurvature_le hl hA h
        (by positivity : 0 < ε / (√N + 1))] with n hn hn' i x
      refine (hn' x i).trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hn x))
        (by positivity)).trans ?_)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  have hB' : (G l₀).components ((G l₀).inv.components B) = B := (G l₀).components_components_inv B
  obtain ⟨C, hC⟩ := (G l₀).inv.exists_enorm_components_le ℍ[ℝ] isCompact_univ fun x hx =>
    (hx (mem_univ x)).elim
  refine ⟨(G l₀).inv.components B, (F.isConnection_components (G l₀)).1 (hB'.symm ▸ hB.1), ?_, ?_⟩
  · funext x
    refine PiLp.ext (Fin.cases rfl ?_)
    intro i
    show F₀.selfDualCurvature ((G l₀).components ((G l₀).inv.components B)) i x = 0
    rw [hB']
    exact (add_zero _).symm.trans (hB.2 i x)
  · intro ε hε
    filter_upwards [hlim (ε / (C + 1)) (by positivity)] with n ⟨g, hg, hn⟩
    refine ⟨g, hg, fun x => ?_⟩
    have h1 := hC (F₀.gaugeTransform g ((G l₀).components (A n)) - B) x
    rw [← Stretch.componentMap_apply, Pi.sub_apply, map_sub, Stretch.componentMap_apply,
      Stretch.componentMap_apply, F.gaugeTransform_components, Stretch.components_inv,
      enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h1
    have h2 := hn x
    rw [F.gaugeTransform_components] at h2
    refine (show _ ≤ (C : ℝ) * _ from h1).trans ((mul_le_mul_of_nonneg_left h2
      C.coe_nonneg).trans ?_)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

/-- **Anti-self-dual connections with little charge are compact** up to gauge equivalence, for the
metrics in a compact part of a smooth family. -/
theorem exists_subseq_of_charge_lt [ConnectedSpace M] [FiniteDimensional ℝ Λ]
    (hG : IsSmoothFamily G) (hT : ∀ k, T.source k ≠ univ)
    (hq : ∫ x, F.chargeDensity 0 x ∂T.volume < 2 * π ^ 2) {K : Set Λ} (hK : IsCompact K)
    {l : ℕ → Λ} (hl : ∀ n, l n ∈ K) {A : ℕ → M → FormSpace} (hA : ∀ n, F.IsConnection (A n))
    (h : ∀ n, F.theory.equation (G (l n)) (A n) = 0) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ t ∈ K, ∃ B, Tendsto (l ∘ ψ) atTop (𝓝 t) ∧ F.IsConnection B ∧
      F.theory.equation (G t) B = 0 ∧ ∀ ε > 0, ∀ᶠ n in atTop, ∃ g ∈ F.gaugeGroup,
        ∀ x, ‖F.gaugeTransform g (A (ψ n)) x - B x‖ ≤ ε := by
  let 𝓁 : Ultrafilter ℕ := .of atTop
  obtain ⟨t, ht, hlt⟩ := hK.ultrafilter_le_nhds' (𝓁.map l)
    (Ultrafilter.mem_map.2 (univ_mem' hl))
  obtain ⟨B, hB, hB0, hlim⟩ := hG.exists_limit hT hq (𝓁 := 𝓁) hlt hA h
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ψ, hψ, h1⟩ := extraction_forall_of_frequently (P := fun k n =>
    dist (l n) t ≤ 1 / (k + 1) ∧ ∃ g ∈ F.gaugeGroup,
      ∀ x, ‖F.gaugeTransform g (A n) x - B x‖ ≤ 1 / (k + 1)) fun k => by
      have h2 : (0 : ℝ) < 1 / (k + 1) := by positivity
      have h3 : ∀ᶠ n in 𝓁, dist (l n) t ≤ 1 / (k + 1) := hlt (Metric.closedBall_mem_nhds t h2)
      exact (h3.and (hlim _ h2)).frequently.filter_mono (Ultrafilter.of_le atTop)
  refine ⟨ψ, hψ, t, ht, B, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (h1 n).1) h0), hB, hB0, fun ε hε => ?_⟩
  filter_upwards [h0.eventually_le_const hε] with n hn
  obtain ⟨g, hg, h2⟩ := (h1 n).2
  exact ⟨g, hg, fun x => (h2 x).trans hn⟩

end FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily
