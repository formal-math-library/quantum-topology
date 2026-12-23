/-
Limits in the mean of smooth functions on the plane with converging `∂̄`.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.DbarLocal

/-!
# Smooth limits

A sequence of smooth functions on an open set of the plane that is Cauchy in the mean over compact
sets together with its derivatives, and whose `∂̄` converge to a smooth function, has a smooth
limit.

## Main results

* `FurtherTheory.Faithful.exists_contDiffOn_limit`
-/

open Complex MeasureTheory Set Filter Topology Metric
open StableMappingClass.Moduli
open scoped ContDiff ENNReal

noncomputable section

namespace FurtherTheory.Faithful

/-- Convergence to zero of means as integrals and as lower integrals. -/
theorem tendsto_lintegral_enorm_iff {α E : Type*} [NormedAddCommGroup E] {l : Filter α}
    {K : Set ℂ} {F : α → ℂ → E} (hF : ∀ n, IntegrableOn (F n) K) :
    Tendsto (fun n => ∫⁻ z in K, ‖F n z‖ₑ) l (𝓝 0) ↔
      Tendsto (fun n => ∫ z in K, ‖F n z‖) l (𝓝 0) := by
  have e : ∀ n, ∫⁻ z in K, ‖F n z‖ₑ = ENNReal.ofReal (∫ z in K, ‖F n z‖) := fun n => by
    rw [ofReal_integral_norm_eq_lintegral_enorm (hF n)]
  simp only [e]
  refine ⟨fun h => ?_, fun h => by simpa using ENNReal.tendsto_ofReal h⟩
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).congr fun n => ?_
  exact ENNReal.toReal_ofReal (integral_nonneg fun z => norm_nonneg _)

/-- Convergence in square mean over a set of finite area is convergence in the mean. -/
theorem tendsto_lintegral_of_sq {α E : Type*} [NormedAddCommGroup E] {l : Filter α} {K : Set ℂ}
    (hK : volume K ≠ ⊤) {F : α → ℂ → E} (hF : ∀ n, IntegrableOn (F n) K)
    (h2 : ∀ n, IntegrableOn (fun z => ‖F n z‖ ^ 2) K)
    (h : Tendsto (fun n => ∫ z in K, ‖F n z‖ ^ 2) l (𝓝 0)) :
    Tendsto (fun n => ∫⁻ z in K, ‖F n z‖ₑ) l (𝓝 0) := by
  have := isFiniteMeasure_restrict.2 hK
  refine (tendsto_lintegral_enorm_iff hF).2 ?_
  have h0 : Tendsto (fun n => √((volume K).toReal * ∫ z in K, ‖F n z‖ ^ 2)) l (𝓝 0) := by
    simpa using (h.const_mul (volume K).toReal).sqrt
  refine squeeze_zero (fun n => integral_nonneg fun z => norm_nonneg _) (fun n => ?_) h0
  refine Real.le_sqrt_of_sq_le ?_
  set m := ∫ z in K, ‖F n z‖ with hm
  -- the mean square deviation
  have h3 : 0 ≤ ∫ z in K, ((volume K).toReal * ‖F n z‖ - m) ^ 2 :=
    integral_nonneg fun z => sq_nonneg _
  have e : ∫ z in K, ((volume K).toReal * ‖F n z‖ - m) ^ 2 =
      (volume K).toReal * ((volume K).toReal * (∫ z in K, ‖F n z‖ ^ 2) - m ^ 2) := by
    have e1 : ∀ z, ((volume K).toReal * ‖F n z‖ - m) ^ 2 = (volume K).toReal ^ 2 * ‖F n z‖ ^ 2 -
        2 * m * (volume K).toReal * ‖F n z‖ + m ^ 2 := fun z => by ring
    have hi : IntegrableOn (fun z => (volume K).toReal ^ 2 * ‖F n z‖ ^ 2 -
        2 * m * (volume K).toReal * ‖F n z‖) K := ((h2 n).const_mul _).sub ((hF n).norm.const_mul _)
    simp only [e1]
    rw [integral_add hi (integrable_const _), integral_sub ((h2 n).const_mul _)
      ((hF n).norm.const_mul _), integral_const_mul, integral_const_mul, ← hm, setIntegral_const,
      smul_eq_mul]
    change _ + (volume K).toReal * _ = _
    ring
  rw [e] at h3
  rcases (ENNReal.toReal_nonneg (a := volume K)).eq_or_lt with h4 | h4
  · have hz : volume K = 0 := (ENNReal.toReal_eq_zero_iff _).1 h4.symm |>.resolve_right hK
    rw [hm, setIntegral_measure_zero _ hz]
    simp [← h4]
  · linarith [nonneg_of_mul_nonneg_right h3 h4]

/-- Limits in the mean over an open set are unique among continuous functions. -/
theorem eqOn_of_tendsto_lintegral {E : Type*} [NormedAddCommGroup E] {B : Set ℂ} (hB : IsOpen B)
    {f : ℕ → ℂ → E} {g g' : ℂ → E} (hf : ∀ n, ContinuousOn (f n) B) (hg : ContinuousOn g B)
    (hg' : ContinuousOn g' B) (h : Tendsto (fun n => ∫⁻ z in B, ‖f n z - g z‖ₑ) atTop (𝓝 0))
    (h' : Tendsto (fun n => ∫⁻ z in B, ‖f n z - g' z‖ₑ) atTop (𝓝 0)) : EqOn g g' B := by
  have hle : ∀ n, ∫⁻ z in B, ‖g z - g' z‖ₑ ≤
      (∫⁻ z in B, ‖f n z - g z‖ₑ) + ∫⁻ z in B, ‖f n z - g' z‖ₑ := fun n => by
    have hm : AEMeasurable (fun z => ‖f n z - g z‖ₑ) (volume.restrict B) :=
      (((hf n).sub hg).aestronglyMeasurable hB.measurableSet).enorm
    rw [← lintegral_add_left' hm]
    refine lintegral_mono fun z => ?_
    rw [← enorm_neg (f n z - g z), neg_sub]
    exact (enorm_add_le _ _).trans_eq' (by congr 1; abel)
  have h0 : ∫⁻ z in B, ‖g z - g' z‖ₑ = 0 :=
    le_antisymm (ge_of_tendsto' (by simpa using h.add h') hle) zero_le
  have hm : AEMeasurable (fun z => ‖g z - g' z‖ₑ) (volume.restrict B) :=
    ((hg.sub hg').aestronglyMeasurable hB.measurableSet).enorm
  rw [lintegral_eq_zero_iff' hm] at h0
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hB hg hg'
  filter_upwards [h0] with z hz
  exact sub_eq_zero.1 (enorm_eq_zero.1 hz)

variable {U : Set ℂ} {f : ℕ → ℂ → ℂ} {σ : ℂ → ℂ}

/-- The limit near one point. -/
theorem exists_ball_limit (hU : IsOpen U) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U)
    (hσ : ContDiffOn ℝ ∞ σ U)
    (h1 : ∀ K, IsCompact K → K ⊆ U →
      Tendsto (fun n => ∫⁻ z in K, ‖wirtingerBar (f n) z - σ z‖ₑ) atTop (𝓝 0))
    (h2 : ∀ K, IsCompact K → K ⊆ U → Tendsto (fun p : ℕ × ℕ =>
      ∫⁻ z in K, ‖wirtinger (f p.1) z - wirtinger (f p.2) z‖ₑ) atTop (𝓝 0))
    (h3 : ∀ K, IsCompact K → K ⊆ U → Tendsto (fun p : ℕ × ℕ =>
      ∫⁻ z in K, ‖f p.1 z - f p.2 z‖ₑ) atTop (𝓝 0)) {c : ℂ} (hc : c ∈ U) :
    ∃ (t : ℝ) (g : ℂ → ℂ), 0 < t ∧ ball c t ⊆ U ∧ ContDiffOn ℝ ∞ g (ball c t) ∧
      (∀ z ∈ ball c t, wirtingerBar g z = σ z) ∧
      Tendsto (fun n => ∫⁻ z in ball c t, ‖f n z - g z‖ₑ) atTop (𝓝 0) := by
  obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hc)
  set t := ε / 4 with ht
  have ht0 : 0 < t := by positivity
  have hsub4 : closedBall c (4 * t) ⊆ U := by rwa [ht, show 4 * (ε / 4) = ε by ring]
  have hsub2 : closedBall c (2 * t) ⊆ U := (closedBall_subset_closedBall (by linarith)).trans hsub4
  have hsub1 : closedBall c t ⊆ U := (closedBall_subset_closedBall (by linarith)).trans hsub4
  have hcK := isCompact_closedBall c (2 * t)
  have hd := fun n => contDiffOn_wirtinger hU (hf n)
  have hi : ∀ {K : Set ℂ} {F : ℂ → ℂ}, IsCompact K → K ⊆ U → ContinuousOn F U → IntegrableOn F K :=
    fun hK hKU hF => (hF.mono hKU).integrableOn_compact hK
  obtain ⟨a, g, hg, hgi, hbar, hlim⟩ := exists_limit_of_tendsto_wirtingerBar hU ht0 hsub4 hσ hf
    ((tendsto_lintegral_enorm_iff fun n => hi hcK hsub2
      ((hd n).2.continuousOn.sub hσ.continuousOn)).1 (h1 _ hcK hsub2))
    ((tendsto_lintegral_enorm_iff fun p : ℕ × ℕ => hi hcK hsub2
      ((hd p.1).1.continuousOn.sub (hd p.2).1.continuousOn)).1 (h2 _ hcK hsub2))
  have hBK : ball c t ⊆ closedBall c t := ball_subset_closedBall
  have hfi : ∀ n, IntegrableOn (f n) (ball c t) := fun n =>
    (hi (isCompact_closedBall c t) hsub1 (hf n).continuousOn).mono_set hBK
  have hBi : ∀ b : ℂ, IntegrableOn (fun _ => b) (ball c t) := fun b =>
    integrableOn_const measure_ball_lt_top.ne
  set v := (volume (ball c t)).toReal with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (measure_ball_pos volume c ht0).ne' measure_ball_lt_top.ne
  have hff : ∀ p q, IntegrableOn (fun z => f p z - f q z) (ball c t) := fun p q =>
    (hfi p).sub (hfi q)
  have hconst : ∀ b : ℂ, ∫ _ in ball c t, ‖b‖ = v * ‖b‖ := fun b => by
    rw [setIntegral_const, smul_eq_mul]; rfl
  -- the constants converge
  have h3' : Tendsto (fun p : ℕ × ℕ => ∫ z in ball c t, ‖f p.1 z - f p.2 z‖) atTop (𝓝 0) := by
    refine (tendsto_lintegral_enorm_iff fun p : ℕ × ℕ => hff p.1 p.2).1 ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h3 _ (isCompact_closedBall c t) hsub1) (fun _ => zero_le) fun p => lintegral_mono_set hBK
  have hag : ∀ n, IntegrableOn (fun z => f n z - a n - g z) (ball c t) := fun n =>
    ((hfi n).sub (hBi (a n))).sub hgi
  have hac : CauchySeq a := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 ?_
    have h4 : Tendsto (fun p : ℕ × ℕ => v⁻¹ * ((∫ z in ball c t, ‖f p.1 z - f p.2 z‖) +
        (∫ z in ball c t, ‖f p.1 z - a p.1 - g z‖) + ∫ z in ball c t, ‖f p.2 z - a p.2 - g z‖))
        atTop (𝓝 0) := by
      have := ((h3'.add (hlim.comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_fst))).add
        (hlim.comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_snd))).const_mul v⁻¹
      simpa using this
    refine squeeze_zero (fun p => dist_nonneg) (fun p => ?_) h4
    have hi2 : IntegrableOn (fun z => ‖f p.1 z - f p.2 z‖ + ‖f p.1 z - a p.1 - g z‖) (ball c t) :=
      (hff p.1 p.2).norm.add (hag p.1).norm
    rw [← div_eq_inv_mul, le_div_iff₀ hv0, mul_comm, dist_eq_norm, ← hconst,
      ← integral_add (hff p.1 p.2).norm (hag p.1).norm, ← integral_add hi2 (hag p.2).norm]
    refine integral_mono (hBi (a p.1 - a p.2)).norm (hi2.add (hag p.2).norm) fun z => ?_
    have e : a p.1 - a p.2 = (f p.1 z - f p.2 z) - (f p.1 z - a p.1 - g z) +
      (f p.2 z - a p.2 - g z) := by ring
    simp only
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  obtain ⟨α, hα⟩ := cauchySeq_tendsto_of_complete hac
  refine ⟨t, fun z => g z + α, ht0, hBK.trans hsub1, hg.add contDiffOn_const, fun z hz => ?_, ?_⟩
  · rw [← hbar z hz, wirtingerBar, wirtingerBar, fderiv_add_const]
  · refine (tendsto_lintegral_enorm_iff fun n => (hfi n).sub (hgi.add (hBi α))).2 ?_
    have h5 : Tendsto (fun n => (∫ z in ball c t, ‖f n z - a n - g z‖) + v * ‖a n - α‖) atTop
        (𝓝 0) := by
      simpa using hlim.add (((hα.sub_const α).norm).const_mul v)
    refine squeeze_zero (fun n => integral_nonneg fun z => norm_nonneg _) (fun n => ?_) h5
    rw [← hconst, ← integral_add (hag n).norm (hBi (a n - α)).norm]
    refine integral_mono ((hfi n).sub (hgi.add (hBi α))).norm ((hag n).norm.add
      (hBi (a n - α)).norm) fun z => ?_
    have e : f n z - (g z + α) = (f n z - a n - g z) + (a n - α) := by ring
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [e]
    exact norm_add_le _ _

/-- **Smooth limits.** -/
theorem exists_contDiffOn_limit (hU : IsOpen U) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U)
    (hσ : ContDiffOn ℝ ∞ σ U)
    (h1 : ∀ K, IsCompact K → K ⊆ U →
      Tendsto (fun n => ∫⁻ z in K, ‖wirtingerBar (f n) z - σ z‖ₑ) atTop (𝓝 0))
    (h2 : ∀ K, IsCompact K → K ⊆ U → Tendsto (fun p : ℕ × ℕ =>
      ∫⁻ z in K, ‖wirtinger (f p.1) z - wirtinger (f p.2) z‖ₑ) atTop (𝓝 0))
    (h3 : ∀ K, IsCompact K → K ⊆ U → Tendsto (fun p : ℕ × ℕ =>
      ∫⁻ z in K, ‖f p.1 z - f p.2 z‖ₑ) atTop (𝓝 0)) :
    ∃ g : ℂ → ℂ, ContDiffOn ℝ ∞ g U ∧ (∀ z ∈ U, wirtingerBar g z = σ z) ∧
      ∀ K, IsCompact K → K ⊆ U → Tendsto (fun n => ∫⁻ z in K, ‖f n z - g z‖ₑ) atTop (𝓝 0) := by
  choose! t g ht hsub hg hbar hlim using fun c (hc : c ∈ U) =>
    exists_ball_limit hU hf hσ h1 h2 h3 hc
  have key : ∀ c ∈ U, EqOn (fun z => g z z) (g c) (ball c (t c)) := fun c hc z hz => by
    have hzU := hsub c hc hz
    have hmono : ∀ c' ∈ U, ball c (t c) ∩ ball z (t z) ⊆ ball c' (t c') →
        Tendsto (fun n => ∫⁻ w in ball c (t c) ∩ ball z (t z), ‖f n w - g c' w‖ₑ) atTop (𝓝 0) :=
      fun c' hc' hB => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim c' hc')
        (fun _ => zero_le) fun n => lintegral_mono_set hB
    exact eqOn_of_tendsto_lintegral (isOpen_ball.inter isOpen_ball)
      (fun n => (hf n).continuousOn.mono (inter_subset_left.trans (hsub c hc)))
      ((hg z hzU).continuousOn.mono inter_subset_right)
      ((hg c hc).continuousOn.mono inter_subset_left) (hmono z hzU inter_subset_right)
      (hmono c hc inter_subset_left) ⟨hz, mem_ball_self (ht z hzU)⟩
  have hev : ∀ c ∈ U, (fun z => g z z) =ᶠ[𝓝 c] g c := fun c hc =>
    eventually_of_mem (ball_mem_nhds c (ht c hc)) (key c hc)
  refine ⟨fun z => g z z, fun c hc => ?_, fun c hc => ?_, fun K hK hKU => ?_⟩
  · exact (((hg c hc).contDiffAt (ball_mem_nhds c (ht c hc))).congr_of_eventuallyEq
      (hev c hc)).contDiffWithinAt
  · rw [← hbar c hc c (mem_ball_self (ht c hc)), wirtingerBar, wirtingerBar, (hev c hc).fderiv_eq]
  · obtain ⟨S, hSK, hS⟩ := hK.elim_nhds_subcover (fun c => ball c (t c)) fun c hc =>
      ball_mem_nhds c (ht c (hKU hc))
    have hsum : Tendsto (fun n => ∑ c ∈ S, ∫⁻ z in ball c (t c), ‖f n z - g c z‖ₑ) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum S fun c hc => hlim c (hKU (hSK c hc))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun n => ?_
    have hS' : K ⊆ ⋃ c : S, ball (c : ℂ) (t c) := fun z hz => by
      obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 (hS hz)
      exact mem_iUnion.2 ⟨⟨c, hc⟩, hzc⟩
    refine (lintegral_mono_set hS').trans ((lintegral_iUnion_le _ _).trans (le_of_eq ?_))
    rw [Finset.tsum_subtype S fun c => ∫⁻ z in ball c (t c), ‖f n z - g z z‖ₑ]
    exact Finset.sum_congr rfl fun c hc => setLIntegral_congr_fun measurableSet_ball
      fun z hz => by rw [← key c (hKU (hSK c hc)) hz]

end FurtherTheory.Faithful
