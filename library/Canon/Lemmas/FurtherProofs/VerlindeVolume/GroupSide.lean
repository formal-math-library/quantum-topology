/-
The average of the powers of a peaked class function over a compact Lie group.
-/
import Canon.Lemmas.LowDimensionalTopology.Witten.Laplace
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Peak
import Canon.Lemmas.WittenVolume.DictionaryVolume

/-!
# Powers of a peaked function on the group

The averages of the powers `peak ^ s` over a compact Lie group of unitary matrices of trace-free
Lie algebra are asymptotic to `s ^ (-d / 2)` times a Gaussian integral over the Lie algebra divided
by the volume of the group.

## Main results

* `FurtherProofs.VerlindeVolume.exists_le_exp_neg`: domination on a compact set.
* `FurtherProofs.VerlindeVolume.tendsto_sqrt_pow_mul_integral_peak_pow`: the asymptotic.
-/

open Matrix Filter Topology Asymptotics MeasureTheory Manifold LieGroup NormedSpace WittenVolume
open scoped Manifold ContDiff ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace FurtherProofs.VerlindeVolume

/-- A function less than `1` off the origin of a compact set and with a nondegenerate maximum `1`
at the origin is at most a Gaussian on the set. -/
theorem exists_le_exp_neg {ν : Type*} [Fintype ν] {Q : Set (ν → ℝ)} (hQ : IsCompact Q)
    {f q : (ν → ℝ) → ℝ} (hf : Continuous f) (hlt : ∀ w ∈ Q, w ≠ 0 → f w < 1)
    (ho : (fun w => f w - (1 - q w)) =o[𝓝 0] fun w => ‖w‖ ^ 2) {ε : ℝ} (hε : 0 < ε)
    (hq : ∀ w, ε * ‖w‖ ^ 2 ≤ q w) : ∃ δ > 0, ∀ w ∈ Q, f w ≤ Real.exp (-δ * ‖w‖ ^ 2) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (ho.bound (half_pos hε))
  have hnear : ∀ w, dist w 0 < r → f w ≤ Real.exp (-(ε / 2) * ‖w‖ ^ 2) := fun w hw => by
    have h1 := hball hw
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)] at h1
    have h2 := (abs_le.1 h1).2
    have h3 := Real.add_one_le_exp (-(ε / 2) * ‖w‖ ^ 2)
    have h4 := hq w
    linarith
  -- away from the origin
  have hQ' : IsCompact (Q \ Metric.ball 0 r) := hQ.diff Metric.isOpen_ball
  obtain ⟨R, hR⟩ := hQ.isBounded.exists_norm_le
  rcases (Q \ Metric.ball 0 r).eq_empty_or_nonempty with h0 | hne
  · refine ⟨ε / 2, half_pos hε, fun w hw => hnear w ?_⟩
    by_contra h
    exact (Set.eq_empty_iff_forall_notMem.1 h0 w) ⟨hw, h⟩
  obtain ⟨w₀, hw₀, hmax⟩ := hQ'.exists_isMaxOn hne hf.continuousOn
  have hw₀0 : w₀ ≠ 0 := fun h => hw₀.2 (h ▸ Metric.mem_ball_self hr)
  have hm : f w₀ < 1 := hlt w₀ hw₀.1 hw₀0
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ w ∈ Q, f w₀ ≤ Real.exp (-δ * ‖w‖ ^ 2) := by
    have hR0 : 0 < R ^ 2 + 1 := by positivity
    refine ⟨(1 - f w₀) / (R ^ 2 + 1), div_pos (sub_pos.2 hm) hR0, fun w hw => ?_⟩
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h1 : ‖w‖ ^ 2 ≤ R ^ 2 + 1 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hR w hw) 2).trans (by linarith)
    have h2 : (1 - f w₀) / (R ^ 2 + 1) * ‖w‖ ^ 2 ≤ 1 - f w₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hR0]
      exact mul_le_mul_of_nonneg_left h1 (sub_pos.2 hm).le
    linarith
  refine ⟨min (ε / 2) δ, lt_min (half_pos hε) hδ, fun w hw => ?_⟩
  have hmono : ∀ a, min (ε / 2) δ ≤ a →
      Real.exp (-a * ‖w‖ ^ 2) ≤ Real.exp (-min (ε / 2) δ * ‖w‖ ^ 2) := fun a ha => by
    refine Real.exp_le_exp.2 ?_
    nlinarith [sq_nonneg ‖w‖]
  by_cases h : dist w 0 < r
  · exact (hnear w h).trans (hmono _ (min_le_left _ _))
  · exact ((isMaxOn_iff.1 hmax w ⟨hw, h⟩).trans (hδ' w hw)).trans (hmono _ (min_le_right _ _))

/-- A continuous function homogeneous of degree two and positive off the origin is bounded below
by a multiple of the square of the norm. -/
theorem exists_mul_sq_norm_le {ν : Type*} [Fintype ν] {q : (ν → ℝ) → ℝ} (hc : Continuous q)
    (hq : ∀ (t : ℝ) w, q (t • w) = t ^ 2 * q w) (hpos : ∀ w, w ≠ 0 → 0 < q w) :
    ∃ ε > 0, ∀ w, ε * ‖w‖ ^ 2 ≤ q w := by
  have h0 : q 0 = 0 := by simpa using hq 0 0
  rcases isEmpty_or_nonempty ν with hν | hν
  · exact ⟨1, one_pos, fun w => by simp [Subsingleton.elim w 0, h0]⟩
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere (0 : ν → ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hc.continuousOn
  refine ⟨q w₀, hpos w₀ fun h => by simp [h] at hw₀, fun w => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp [h0]
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h : q w₀ ≤ q (‖w‖⁻¹ • w) :=
    isMinOn_iff.1 hmin (‖w‖⁻¹ • w) (by simp [norm_smul, hn])
  rw [hq] at h
  calc q w₀ * ‖w‖ ^ 2 ≤ ‖w‖⁻¹ ^ 2 * q w * ‖w‖ ^ 2 := by gcongr
    _ = q w := by field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {G : Type*} [TopologicalSpace G] [CompactSpace G] [T2Space G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
  {n : Type*} [Fintype n] [DecidableEq n] {φ : G →* Matrix n n ℂ} (hφ : Continuous φ)
  (hinj : Function.Injective φ) (hu : ∀ g, φ g ∈ unitaryGroup n ℂ)

/-- The quadratic form `-tr (X ^ 2) / (n + 1)`. -/
def traceNorm (X : Matrix n n ℂ) : ℝ :=
  -(X ^ 2).trace.re / ((Fintype.card n : ℝ) + 1)

/-- It is homogeneous. -/
theorem traceNorm_smul (t : ℝ) (X : Matrix n n ℂ) : traceNorm (t • X) = t ^ 2 * traceNorm X := by
  rw [traceNorm, smul_pow, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, traceNorm]
  ring

/-- It is positive on skew-Hermitian matrices. -/
theorem traceNorm_pos {X : Matrix n n ℂ} (hX : Xᴴ = -X) (h0 : X ≠ 0) : 0 < traceNorm X := by
  open scoped ComplexOrder in
  have h1 : (X ^ 2).trace = -(Xᴴ * X).trace := by rw [hX, sq, neg_mul, trace_neg, neg_neg]
  have h2 : 0 < (Xᴴ * X).trace := by
    refine lt_of_le_of_ne ?_ fun h => h0 (trace_conjTranspose_mul_self_eq_zero_iff.1 h.symm)
    exact (posSemidef_conjTranspose_mul_self X).trace_nonneg
  rw [traceNorm, h1, Complex.neg_re, neg_neg]
  exact div_pos (Complex.lt_def.1 h2).1 (by positivity)

include hφ hinj hu in
/-- **The averages of the powers of the peaked function** decay like a power of the exponent with
a Gaussian integral over the volume of the group as the constant. -/
theorem tendsto_sqrt_pow_mul_integral_peak_pow (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] {ν : Type*} [Fintype ν] {b : Module.Basis ν ℝ E}
    {e : ν → GroupLieAlgebra 𝓘(ℝ, E) G} (hbe : ∀ i, b i = @id E (e i))
    (htr : ∀ v : E, (repDeriv φ v).trace = 0) :
    0 < (frameVolume (fun i => mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G) (e i))
        Set.univ).toReal ∧
      Tendsto (fun s : ℕ => √s ^ Fintype.card ν * ∫ g, peak (φ g) ^ s ∂μ) atTop
        (𝓝 ((frameVolume (fun i => mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G) (e i))
            Set.univ).toReal⁻¹ *
          ∫ v : ν → ℝ, Real.exp (-traceNorm (repDeriv φ (b.equivFun.symm v))))) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra (G := MonoidHom.mrange φ)
    (isCompact_range hφ).isClosed
  obtain ⟨bs, hbs⟩ := exists_basis_repDeriv hφ hinj h𝔤 b
  obtain ⟨ec, hec, hsm, U₀, hU₀, h0, -, hinjU, c, hc0, hc, hμ, hvol⟩ :=
    exists_coordChart_frameVolume hφ hinj μ h𝔤 hbs hbe
  have hecc : Continuous ec := hsm.continuous
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU₀.mem_nhds h0)
  set U : Set (ν → ℝ) := Metric.ball 0 ρ
  have hUm : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hUU₀ : U ⊆ U₀ := Metric.ball_subset_closedBall.trans hball
  have hec0 : ec 0 = 1 := expCoord_zero hinj hec
  have hnb : ec '' U ∈ 𝓝 (1 : G) := by
    obtain ⟨r, -, -, hr, -, -, -, hmem, -⟩ := exists_frameVolume_density b Metric.isOpen_ball
      (Metric.mem_ball_self hρ) hec0 hsm.contMDiffOn (hinjU.mono hUU₀)
      (mfderiv_expCoord_zero hφ hinj hec hbs)
    exact mem_of_superset hmem (Set.image_mono hr)
  have himgm : MeasurableSet (ec '' U) :=
    hUm.image_of_continuousOn_injOn hecc.continuousOn (hinjU.mono hUU₀)
  -- the integral in the chart
  set j := coordDensity bs
  have hjc : Continuous j := continuous_coordDensity bs
  have hchart : ∀ F : G → ℝ, Continuous F →
      ∫ g in ec '' U, F g ∂μ = c.toReal * ∫ w in U, F (ec w) * j w := by
    intro F hF
    have h1 : μ.restrict (ec '' U) = c • Measure.map ec ((volume.restrict U).withDensity
        fun w => ENNReal.ofReal (j w)) := by
      have hpre : ec ⁻¹' (ec '' U) ∩ U₀ = U := Set.Subset.antisymm
        (fun w ⟨⟨w', hw', he⟩, hw⟩ => hinjU (hUU₀ hw') hw he ▸ hw')
        fun w hw => ⟨Set.mem_image_of_mem _ hw, hUU₀ hw⟩
      rw [← Set.inter_eq_left.2 (Set.image_mono hUU₀), ← Measure.restrict_restrict himgm, hμ,
        Measure.restrict_smul, Measure.restrict_map hecc.measurable himgm,
        restrict_withDensity (hecc.measurable himgm),
        Measure.restrict_restrict (hecc.measurable himgm), hpre]
    rw [h1, integral_smul_measure, integral_map hecc.measurable.aemeasurable
      hF.aestronglyMeasurable, smul_eq_mul]
    congr 1
    rw [integral_withDensity_eq_integral_toReal_smul hjc.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (coordDensity_nonneg bs w), mul_comm]
  -- Laplace's method
  let X : (ν → ℝ) →L[ℝ] Matrix n n ℂ := ofCoordCLM bs
  have hX : ∀ w, X w = repDeriv φ (b.equivFun.symm w) := hbs
  have hskew : ∀ w, (X w)ᴴ = -X w := fun w =>
    conjTranspose_eq_neg hu ((h𝔤 _).1 (bs.equivFun.symm w).2)
  have hXinj : ∀ w, w ≠ 0 → X w ≠ 0 := fun w hw h => hw <| by
    rw [hX] at h
    exact b.equivFun.symm.map_eq_zero_iff.1 (repDeriv_injective hφ hinj (h.trans (map_zero _).symm))
  let f : (ν → ℝ) → ℝ := fun w => peak (φ (ec w))
  let q : (ν → ℝ) → ℝ := fun w => traceNorm (X w)
  have hfc : Continuous f := continuous_peak.comp (hφ.comp hecc)
  have hqc : Continuous q := by
    have : Continuous fun w => (X w ^ 2).trace := ((X.continuous.pow 2).matrix_trace)
    exact (Complex.continuous_re.comp this).neg.div_const _
  have hq : ∀ (t : ℝ) w, q (t • w) = t ^ 2 * q w := fun t w => by
    simp only [q, map_smul, traceNorm_smul]
  have ho : (fun w => f w - (1 - q w)) =o[𝓝 0] fun w => ‖w‖ ^ 2 :=
    (peak_exp_isLittleO X hskew fun w => by rw [hX]; exact htr _).congr_left fun w => by
      simp only [f, q, hec, traceNorm]
      rfl
  obtain ⟨ε, hε, hεq⟩ := exists_mul_sq_norm_le hqc hq fun w hw =>
    traceNorm_pos (hskew w) (hXinj w hw)
  have hlt1 : ∀ g : G, g ≠ 1 → peak (φ g) < 1 := fun g hg =>
    lt_of_le_of_ne (peak_le_one (hu g)) fun h => hg (hinj (by
      rw [eq_one_of_peak_eq_one (hu g) h, map_one]))
  obtain ⟨δ, hδ, hdom⟩ := exists_le_exp_neg (isCompact_closedBall (0 : ν → ℝ) ρ) hfc
    (fun w hw hw0 => hlt1 _ fun h => hw0 (hinjU (hball hw) h0 (h.trans hec0.symm))) ho hε hεq
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ν → ℝ) ρ).exists_bound_of_continuousOn
    hjc.continuousOn
  have hlap := LowDimensionalTopology.Witten.tendsto_sqrt_pow_mul_setIntegral_pow (m := 0) (H := fun _ => 1)
    hUm (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)) hfc hjc hδ
    (fun w _ => peak_nonneg _) (fun w hw => hdom w (Metric.ball_subset_closedBall hw)) ho hq
    (fun w hw => by simpa using hC w (Metric.ball_subset_closedBall hw)) fun v => by
      have h1 : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun t : ℝ => t • v := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have h2 := (hjc.tendsto 0).comp h1
      rw [show j 0 = 1 from coordDensity_zero bs] at h2
      exact h2.congr fun t => by simp
  -- the rest of the group
  obtain ⟨V, hV, hVo, hV1⟩ := mem_nhds_iff.1 hnb
  have hpc : Continuous fun g => peak (φ g) := continuous_peak.comp hφ
  have hps : ∀ s : ℕ, Continuous fun g => peak (φ g) ^ s := fun s => hpc.pow s
  obtain ⟨m, hm0, hm1, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ m < 1 ∧ ∀ g ∉ ec '' U, peak (φ g) ≤ m := by
    rcases Vᶜ.eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, one_pos, fun g hg => absurd (hV (Set.compl_empty_iff.1 hemp ▸ trivial)) hg⟩
    · obtain ⟨g₀, hg₀, hmax⟩ :=
        hVo.isClosed_compl.isCompact.exists_isMaxOn hne hpc.continuousOn
      exact ⟨peak (φ g₀), peak_nonneg _, hlt1 _ fun h => hg₀ (h ▸ hV1), fun g hg =>
        isMaxOn_iff.1 hmax g fun h => hg (hV h)⟩
  have hrest : Tendsto (fun s : ℕ => √s ^ Fintype.card ν * ∫ g in (ec '' U)ᶜ, peak (φ g) ^ s ∂μ)
      atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun s => mul_nonneg (by positivity)
      (integral_nonneg fun g => pow_nonneg (peak_nonneg _) s)) ?_
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one (Fintype.card ν)
        (r := m) (by rwa [abs_of_nonneg hm0]))
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
    refine mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩) _) ?_
      (integral_nonneg fun g => pow_nonneg (peak_nonneg _) s) (by positivity)
    refine (setIntegral_mono_on
      ((hps s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
      (integrableOn_const (measure_ne_top μ _)) himgm.compl
      fun g hg => pow_le_pow_left₀ (peak_nonneg _) (hm g hg) s).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (pow_nonneg hm0 s) measureReal_le_one
  have hmain : Tendsto (fun s : ℕ => √s ^ Fintype.card ν * ∫ g in ec '' U, peak (φ g) ^ s ∂μ) atTop
      (𝓝 (c.toReal * ∫ v : ν → ℝ, Real.exp (-traceNorm (repDeriv φ (b.equivFun.symm v))))) := by
    refine ((hlap.const_mul c.toReal).congr fun s => ?_).trans (le_of_eq ?_)
    · rw [hchart _ (hps s), add_zero, mul_left_comm]
    · simp only [q, hX, mul_one]
  have hsum := hmain.add hrest
  rw [add_zero] at hsum
  rw [hvol]
  refine ⟨ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hc) (ENNReal.inv_ne_top.2 hc0), ?_⟩
  rw [ENNReal.toReal_inv, inv_inv]
  refine hsum.congr fun s => ?_
  rw [← mul_add, integral_add_compl himgm
    ((hps s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]

end FurtherProofs.VerlindeVolume
