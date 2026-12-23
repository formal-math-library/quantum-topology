/-
Maps of surfaces with small area where a function is large.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.Decay
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.ImageSlices
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.SliceLength
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.SurfaceMeasure
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Maps with small area where a function is large

Under the conditions for monotonicity, a map of a surface whose area is small enough where a
function `ρ` is large is locally constant where `ρ` is a little larger.

## Main result

* `FurtherProofs.OoguriVafa.exists_forall_mfderiv_eq_zero`
-/

open Manifold MeasureTheory Module Set SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.OoguriVafa

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The norm is at most the sum of the absolute values of finitely many linear functions. -/
theorem exists_norm_le_sum : ∃ (n : ℕ) (l : Fin n → V →L[ℝ] ℝ), ∀ v, ‖v‖ ≤ ∑ i, |l i v| := by
  let b := finBasis ℝ V
  refine ⟨finrank ℝ V, fun i => ‖b i‖ • (b.coord i).toContinuousLinearMap, fun v => ?_⟩
  calc ‖v‖ = ‖∑ i, b.repr v i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ i, ‖b.repr v i • b i‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl fun i _ => by
      change _ = |‖b i‖ * b.repr v i|
      rw [norm_smul, abs_mul, abs_norm, mul_comm, Real.norm_eq_abs]

/-- **A map with small area where `ρ` is large** is locally constant where it is a little larger. -/
theorem exists_forall_mfderiv_eq_zero {C : ℝ} (hC : 1 ≤ C) : ∃ c > 0, ∀ {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
    [CompactSpace S] {α : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 2]→L[ℝ] ℝ} {f : S → V}
    {κ : S → V →L[ℝ] ℝ} {ρ : S → ℝ} {r₀ r₁ a b : ℝ} {χ : ℝ → ℝ},
    HasPrimitiveBeyond α f κ ρ C r₀ r₁ → ContinuousInCharts (𝓡∂ 2) α →
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f → ContMDiff (𝓡∂ 2) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ κ →
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ρ → r₀ < a → a < b → b < r₁ → Continuous χ → (∀ t, 0 ≤ χ t) →
    (∀ t ≤ r₀, χ t = 0) → (∀ t ≥ a, χ t = 1) →
    integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) (fun p => χ (ρ p) • α p) <
      c * (b - a) ^ 2 → ∀ p, b < ρ p → mfderiv (𝓡∂ 2) 𝓘(ℝ, V) f p = 0 := by
  obtain ⟨n, l, hlv⟩ := exists_norm_le_sum V
  have hC0 : 0 < C := one_pos.trans_le hC
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = C ^ 2 + C * ∑ i, ‖l i‖ := ⟨_, rfl⟩
  have hNl : 0 ≤ C * ∑ i, ‖l i‖ := mul_nonneg hC0.le (Finset.sum_nonneg fun i _ => norm_nonneg _)
  have hN0 : 0 < N := by
    rw [hN]
    positivity
  refine ⟨(100 * N ^ 2)⁻¹, by positivity, fun {S} _ _ _ _ {α f κ ρ r₀ r₁ a b χ} h hα hf hκ hρ ha hab
    hbr hχ hχ0 hχr hχa hE p hp => ?_⟩
  let : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  have hpos : ∀ p, r₀ < ρ p → 0 ≤ density α p := fun p hp => by
    refine nonneg_of_mul_nonneg_right (le_trans ?_ (h.sq_norm_le p hp)) hC0
    positivity
  obtain ⟨ν, hν, hint⟩ : ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ∀ φ : ℝ → ℝ, Continuous φ →
      ∫ t, φ t ∂ν = integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
        fun p => φ (ρ p) • χ (ρ p) • α p := by
    obtain ⟨μ, hμ, hint⟩ := exists_measure_integral_eq (α := fun p => χ (ρ p) • α p)
      (fun c v => (hχ.comp hρ.continuous).continuousOn.smul (hα c v)) fun p => by
        change 0 ≤ χ (ρ p) * density α p
        rcases le_or_gt (ρ p) r₀ with h | h
        · rw [hχr _ h, zero_mul]
        · exact mul_nonneg (hχ0 _) (hpos p h)
    exact ⟨μ.map ρ, inferInstance, fun φ hφ => (integral_map
      hρ.continuous.measurable.aemeasurable hφ.aestronglyMeasurable).trans
      (hint _ (hφ.comp hρ.continuous))⟩
  have hint' : ∀ φ : ℝ → ℝ, Continuous φ → (∀ t ≤ a, φ t = 0) → ∫ t, φ t ∂ν =
      integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) fun p => φ (ρ p) • α p :=
    fun φ hφ h => by
      rw [hint φ hφ]
      refine congrArg _ (funext fun p => ?_)
      rcases le_total (ρ p) a with hp | hp
      · rw [h _ hp, zero_smul, zero_smul]
      · rw [hχa _ hp, one_smul]
  have hle : ∀ {φ : ℝ → ℝ} {A : Set ℝ}, MeasurableSet A → (∀ t, 0 ≤ φ t) → (∀ t, φ t ≤ 1) →
      (∀ t ∉ A, φ t = 0) → ∫ t, φ t ∂ν ≤ ν.real A := fun {φ A} hA h0 h1 h2 => by
    rw [← integral_indicator_one hA]
    refine integral_mono_of_nonneg (.of_forall h0) ((integrable_const 1).indicator hA)
      (.of_forall fun t => ?_)
    by_cases ht : t ∈ A
    · exact (h1 t).trans_eq (indicator_of_mem ht (1 : ℝ → ℝ)).symm
    · exact (h2 t ht).trans_le (indicator_of_notMem ht _).ge
  have hlc : ∀ i, Continuous fun p => l i (f p) := fun i => (l i).continuous.comp hf.continuous
  have hνb : ν (Ici b) = 0 := by
    refine measure_Ici_eq_zero_of_lt (h := fun r => ∑ i, sliceLength ρ (fun p => l i (f p)) r) hN0
      hab (fun r => Finset.sum_nonneg fun i _ => sliceLength_nonneg)
      (Finset.measurable_sum _ fun i _ =>
        measurable_sliceLength hρ.continuous (hlc i)).aestronglyMeasurable
      (fun s hs t ht hst => ?_) (fun r hr d hd => ?_) ?_
    · have h0 : 0 ≤ ν.real (Ioo s t) := measureReal_nonneg
      have h1 : ∀ i, ∫⁻ r in Ioo s t, ENNReal.ofReal (sliceLength ρ (fun p => l i (f p)) r) ≤
          ENNReal.ofReal (C * ‖l i‖ * ν.real (Ioo s t)) := fun i =>
        lintegral_sliceLength_le hρ.continuous (hlc i) fun g ψ hg hψ hgψ hψ1 hψ0 => by
          have h2 : ∀ p, ρ p ∈ Ioo s t → ρ p ∈ Ioo r₀ r₁ := fun p hp =>
            ⟨ha.trans (hs.1.trans hp.1), hp.2.trans (ht.2.trans hbr)⟩
          refine (volume_image_le_integral hα hf hρ (fun p hp => h.sq_norm_le p (h2 p hp).1)
            (fun p hp => h.abs_le p (h2 p hp)) (l i) hg hψ hgψ hψ0).trans
              (ENNReal.ofReal_le_ofReal ?_)
          rw [← hint' ψ hψ fun x hx => hψ0 x fun h => (hs.1.trans h.1).not_ge hx]
          exact mul_le_mul_of_nonneg_left (hle measurableSet_Ioo
            (fun x => (abs_nonneg _).trans (hgψ x)) hψ1 hψ0) (mul_nonneg hC0.le (norm_nonneg _))
      have h2 : ∀ r, ENNReal.ofReal (∑ i, sliceLength ρ (fun p => l i (f p)) r) =
          ∑ i, ENNReal.ofReal (sliceLength ρ (fun p => l i (f p)) r) := fun r =>
        ENNReal.ofReal_sum_of_nonneg fun i _ => sliceLength_nonneg
      simp only [h2]
      rw [lintegral_finsetSum _ fun i _ =>
        (measurable_sliceLength hρ.continuous (hlc i)).ennreal_ofReal]
      refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Ioo s t)), ← ENNReal.ofReal_mul hN0.le,
        ← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (mul_nonneg hC0.le (norm_nonneg _)) h0]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_right ?_ h0
      rw [hN]
      linarith [sq_nonneg C]
    · have hd0 : 0 ≤ ∑ i, sliceLength ρ (fun p => l i (f p)) r :=
        Finset.sum_nonneg fun i _ => sliceLength_nonneg
      obtain ⟨δ₀, hδ₀, h⟩ := h.exists_forall_integral_le hα hf hκ hρ hC
        (r := r) ⟨ha.trans hr.1, hr.2.trans hbr⟩ (fun p hp q hq => (hlv _).trans
          (Finset.sum_le_sum fun i _ => (map_sub (l i) _ _).symm ▸
            abs_sub_le_sliceLength hρ.continuous (hlc i) hp hq)) hd
      refine ⟨min δ₀ (r - a), lt_min hδ₀ (sub_pos.2 hr.1), fun δ hδ => ?_⟩
      obtain ⟨hδ1, hδ2⟩ := lt_min_iff.1 hδ.2
      obtain ⟨κ, ψ, hκ, hψ, h1, h2, h3, h4, h5, h6⟩ := exists_step r hδ.1
      have h7 : ∀ t ≤ a, ψ t = 0 := fun t ht => h6 t fun h => by linarith [h.1]
      have h8 := h δ ⟨hδ.1, hδ1⟩ κ ψ hκ hψ h2 h3 h4 h6
      rw [← hint' κ hκ.continuous fun t ht => h2 t (by linarith), ← hint' ψ hψ h7] at h8
      have h9 : ν.real (Ici (r + δ)) ≤ ∫ t, κ t ∂ν := by
        rw [← integral_indicator_one measurableSet_Ici]
        refine integral_mono_of_nonneg (.of_forall fun t => indicator_nonneg (by simp) t)
          (.of_bound hκ.continuous.aestronglyMeasurable 1 (.of_forall fun t => ?_))
          (.of_forall fun t => ?_)
        · rw [Real.norm_eq_abs, abs_of_nonneg (h1 t).1]
          exact (h1 t).2
        · by_cases ht : t ∈ Ici (r + δ)
          · exact (indicator_of_mem ht _).trans_le (h3 t ht).ge
          · exact (indicator_of_notMem ht _).trans_le (h1 t).1
      have h10 : ∫ t, ψ t ∂ν ≤ ν.real (Icc (r - δ) (r + δ)) := hle measurableSet_Icc
        (fun t => nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (h4 t))
          (one_div_pos.2 hδ.1)) h5 fun t ht => h6 t fun h => ht (Ioo_subset_Icc_self h)
      have h11 : 0 ≤ d := hd0.trans hd.le
      refine (h9.trans h8).trans (mul_le_mul ?_ h10 ?_ ?_)
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h11) hδ.1.le
      · exact integral_nonneg fun t => nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (h4 t))
          (one_div_pos.2 hδ.1)
      · exact div_nonneg (mul_nonneg hN0.le h11) hδ.1.le
    · have h1 : ν.real univ = integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
          fun p => χ (ρ p) • α p := by
        have h2 := hint (fun _ => 1) continuous_const
        simp only [integral_const, smul_eq_mul, mul_one, one_smul] at h2
        exact h2
      rw [← h1, inv_mul_eq_div, lt_div_iff₀' (by positivity)] at hE
      exact (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _))
        (by positivity)).trans_lt hE
  -- the density vanishes
  have hα0 : density α p = 0 := by
    by_contra hne
    let φ : ℝ → ℝ := fun t => expNegInvGlue (t - b)
    have hφ : Continuous φ :=
      (expNegInvGlue.contDiff (n := 0)).continuous.comp (continuous_sub_right b)
    have hφb : ∀ t ≤ b, φ t = 0 := fun t ht => expNegInvGlue.zero_of_nonpos (sub_nonpos.2 ht)
    have h1 : ∫ t, φ t ∂ν = 0 := integral_eq_zero_of_ae <| by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hνb] with t ht
      exact hφb t (not_le.1 ht).le
    rw [hint' φ hφ fun t ht => hφb t (ht.trans hab.le)] at h1
    refine (integral_pos_of_nonneg (α := fun p => φ (ρ p) • α p) (p := p) (fun c v =>
      (hφ.comp hρ.continuous).continuousOn.smul (hα c v)) (fun p => ?_) ?_).ne' h1
    · change 0 ≤ φ (ρ p) * density α p
      rcases le_or_gt (ρ p) b with h | h
      · rw [hφb _ h, zero_mul]
      · exact mul_nonneg (expNegInvGlue.nonneg _) (hpos p ((ha.trans hab).trans h))
    · exact mul_pos (expNegInvGlue.pos_of_pos (sub_pos.2 hp))
        (lt_of_le_of_ne' (hpos p ((ha.trans hab).trans hp)) hne)
  have h1 := h.sq_norm_le p ((ha.trans hab).trans hp)
  rw [hα0, mul_zero] at h1
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => ?_)
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have h2 : ‖partialDeriv f i p‖ ^ 2 ≤ 0 := by
    fin_cases i <;> [skip; skip] <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      linarith [sq_nonneg ‖partialDeriv f 0 p‖, sq_nonneg ‖partialDeriv f 1 p‖]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)))

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
