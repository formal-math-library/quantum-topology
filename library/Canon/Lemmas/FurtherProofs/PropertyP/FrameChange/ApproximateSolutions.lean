/-
Solutions for frames which converge to a frame approximately solve the equation for this frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChargeLoss
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Constants
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.EnergyBound

/-!
# Solutions for nearby frames

Let frames converge to a frame `e`.  Solutions of the perturbed equation of anti-self-duality for
these frames approximately solve the equation for `e`, if the perturbation vanishes where the frames
change.

## Main results

* `FurtherProofs.PropertyP.IsFrameNear.energyDensity_le`: the energy for two frames.
* `FurtherProofs.PropertyP.IsFrameNear.lintegral_energyDensity_le`: the energy of a solution for a
  frame close to `e`.
* `FurtherProofs.PropertyP.IsFramePath.exists_isApproximateSolution`: the theorem.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {hf : IsLocalFrameOn I E ∞ f univ}
  {A : Fin 4 → M → ℍ[ℝ]} {x : M} {δ : ℝ}

variable (he A x) in
/-- The components of the curvature are bounded by the energy. -/
theorem norm_curvature_le_sqrt (i j : Fin 4) :
    ‖curvature he A i j x‖ ≤ √(energyDensity he A x) :=
  Real.le_sqrt_of_sq_le (sq_norm_curvature_le he A i j x)

variable (he A x) in
private theorem sum_norm_curvature_le :
    ∑ k, ∑ l, ‖curvature he A k l x‖ ≤ 16 * √(energyDensity he A x) := by
  refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
    norm_curvature_le_sqrt he A x k l).trans_eq ?_
  simp
  ring

variable [CompleteSpace E]

private theorem energyDensity_formIn_le_of_isNearOne (h : IsNearOne (frameMatrix he f x) δ)
    (hδ : δ ≤ 1 / 4) (hA : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) x) :
    energyDensity hf (formIn he f A) x ≤ 2 ^ 10 * energyDensity he A x := by
  have h0 := energyDensity_nonneg he A x
  have hδ0 := h.nonneg
  have h1 : ∀ i j, ‖curvature hf (formIn he f A) i j x‖ ^ 2 ≤ 169 * energyDensity he A x := by
    intro i j
    have h2 := h.norm_rotated_sub_le (by linarith) (fun k l => curvature he A k l x) i j
    have h3 := norm_le_norm_add_norm_sub' (rotated (frameMatrix he f x)
      (fun k l => curvature he A k l x) i j) (curvature he A i j x)
    have h4 := norm_curvature_le_sqrt he A x i j
    have h5 := sum_norm_curvature_le he A x
    have h6 : 3 * δ * ∑ k, ∑ l, ‖curvature he A k l x‖ ≤ 3 / 4 * (16 * √(energyDensity he A x)) :=
      mul_le_mul (by linarith) h5 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        norm_nonneg _) (by norm_num)
    rw [curvature_formIn (he := he) (hf := hf) hA]
    calc _ ≤ (13 * √(energyDensity he A x)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt h0]; norm_num
  refine (Finset.sum_le_sum fun i _ => add_le_add (h1 _ _) (h1 _ _)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

namespace IsFrameNear

variable {K : Set M} (h : IsFrameNear he f K δ)
include h

/-- **The energy for a frame close to `e`.** -/
theorem energyDensity_formIn_le (hδ : δ ≤ 1 / 8) (hA : IsConnection I q A) :
    energyDensity hf (formIn he f A) x ≤ 2 ^ 10 * energyDensity he A x :=
  energyDensity_formIn_le_of_isNearOne (h.isNearOne x) (by linarith)
    fun i => (hA i).1.mdifferentiableAt (by simp)

theorem energyDensity_le (hδ : δ ≤ 1 / 8) (hA : IsConnection I q (formIn he f A)) :
    energyDensity he A x ≤ 2 ^ 10 * energyDensity hf (formIn he f A) x := by
  have h1 := energyDensity_formIn_le_of_isNearOne (he := hf) (hf := he)
    (h.isNearOne_symm hf hδ x) (by linarith) (A := formIn he f A)
      fun i => (hA i).1.mdifferentiableAt (by simp)
  rwa [formIn_formIn hf he] at h1

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) f q}

omit [CompleteSpace E] in
/-- The equation for the frame `e` at a solution for a frame close to `e`. -/
theorem norm_selfDualCurvature_add_le (hδ : δ ≤ 1 / 8) (hPP' : IsSameTerm he P P')
    (hA : IsConnection I q A) {i : Fin 3}
    (h0 : selfDualCurvature hf (formIn he f A) i x + P'.toFun (formIn he f A) i x = 0) :
    ‖selfDualCurvature he A i x + P.toFun A i x‖ ≤ 96 * δ * √(energyDensity he A x) := by
  have hδ0 := (h.isNearOne x).nonneg
  rw [hPP'.toFun_eq hA] at h0
  rw [eq_neg_of_add_eq_zero_right h0, ← sub_eq_add_neg, norm_sub_rev]
  refine (h.norm_selfDualCurvature_sub_le hf hδ hA i x).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_norm_curvature_le he A x) (by positivity)).trans_eq ?_
  ring

omit [CompleteSpace E] in
/-- Outside of `K` the equation is the same. -/
theorem selfDualCurvature_add_eq_zero (hPP' : IsSameTerm he P P') (hA : IsConnection I q A)
    {i : Fin 3} (hx : x ∉ K)
    (h0 : selfDualCurvature hf (formIn he f A) i x + P'.toFun (formIn he f A) i x = 0) :
    selfDualCurvature he A i x + P.toFun A i x = 0 := by
  rwa [hPP'.toFun_eq hA, h.selfDualCurvature_eq hf hA i hx] at h0

omit [CompleteSpace E] in
/-- The energy density of a solution for a frame close to `e`. -/
theorem energyDensity_le_add (hδ : δ ≤ 1 / 400) (hPP' : IsSameTerm he P P')
    (hA : IsConnection I q A)
    (h0 : ∀ i, selfDualCurvature hf (formIn he f A) i x + P'.toFun (formIn he f A) i x = 0) :
    energyDensity he A x ≤ 4 * (∑ i, ‖P.toFun A i x‖) ^ 2 + 4 * chargeDensity he A x := by
  have hE := energyDensity_nonneg he A x
  have hδ0 := (h.isNearOne x).nonneg
  have h1 : ∀ i, ‖selfDualCurvature he A i x‖ ^ 2 ≤
      2 * ‖P.toFun A i x‖ ^ 2 + 1 / 6 * energyDensity he A x := fun i => by
    have h2 := h.norm_selfDualCurvature_add_le (by linarith) hPP' hA (h0 i)
    have h3 : ‖selfDualCurvature he A i x‖ ≤ ‖P.toFun A i x‖ + 1 / 4 * √(energyDensity he A x) := by
      have h4 := norm_sub_le (selfDualCurvature he A i x + P.toFun A i x) (P.toFun A i x)
      rw [add_sub_cancel_right] at h4
      nlinarith [Real.sqrt_nonneg (energyDensity he A x)]
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [Real.sq_sqrt hE, sq_nonneg (‖P.toFun A i x‖ - 1 / 4 * √(energyDensity he A x))]
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  have h3 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => ‖P.toFun A i x‖)
    fun _ _ => norm_nonneg _
  have h4 := energyDensity_eq he A x
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

end IsFrameNear

end Pointwise

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E₄ ∞ e univ} {hf : IsLocalFrameOn I E₄ ∞ f univ}
  {A : Fin 4 → M → ℍ[ℝ]} {δ : ℝ} {K : Set M} {P : Perturbation (I := I) e q}

/-- A solution for a frame close to `e` has finite energy. -/
theorem IsFrameNear.integrable_energyDensity [BoundarylessManifold I M] (h : IsFrameNear he f K δ)
    {P' : Perturbation (I := I) f q} (hδ : δ ≤ 1 / 8) (hB : IsSolution hf P' (formIn he f A))
    (hA : IsConnection I q A) : Integrable (energyDensity he A) (frameVolume e) := by
  have h2 : Integrable (energyDensity hf (formIn he f A)) (frameVolume e) :=
    hB.integrable.of_measure_le_smul ENNReal.coe_ne_top (h.frameVolume_ge hf hδ)
  refine (h2.const_mul (2 ^ 10)).mono' hA.continuous_energyDensity.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (energyDensity_nonneg he A x)]
  exact h.energyDensity_le hδ hB.isConnection

/-- **The energy of a solution for a frame close to `e`.** -/
theorem IsFrameNear.lintegral_energyDensity_le [BoundarylessManifold I M]
    (h : IsFrameNear he f K δ) {P' : Perturbation (I := I) f q} (hδ : δ ≤ 1 / 400)
    (hPP' : IsSameTerm he P P') (hB : IsSolution hf P' (formIn he f A)) (hA : IsConnection I q A)
    (hP : frameVolume e P.support ≠ ⊤) {a : ℝ} (ha : charge he A ≤ a) :
    ∫⁻ x, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤
      ENNReal.ofReal (4 * (P.bound ^ 2 * (frameVolume e P.support).toReal) +
        8 * Real.pi ^ 2 * a) := by
  set μ := frameVolume e
  set U := toMeasurable μ P.support
  have hUm : MeasurableSet U := measurableSet_toMeasurable _ _
  have hU : μ U = μ P.support := measure_toMeasurable _
  have h1 : Integrable (energyDensity he A) μ := h.integrable_energyDensity (by linarith) hB hA
  have h2 : Integrable (chargeDensity he A) μ :=
    h1.mono' hA.continuous_chargeDensity.aestronglyMeasurable
      (ae_of_all _ fun x => abs_chargeDensity_le he A x)
  have h3 : Integrable (U.indicator fun _ => (P.bound : ℝ) ^ 2) μ :=
    (integrable_indicator_iff hUm).2 (integrableOn_const (hU.trans_ne hP))
  have h4 : ∀ x, (∑ i, ‖P.toFun A i x‖) ^ 2 ≤ U.indicator (fun _ => (P.bound : ℝ) ^ 2) x := by
    intro x
    by_cases hx : x ∈ P.support
    · rw [indicator_of_mem (subset_toMeasurable μ _ hx)]
      have h5 := P.sum_norm_le hA x
      gcongr
    · have h5 : ∑ i, ‖P.toFun A i x‖ = 0 := Finset.sum_eq_zero fun i _ => by
        rw [P.eq_zero i hx, norm_zero]
      rw [h5, zero_pow two_ne_zero]
      exact indicator_nonneg (fun _ _ => sq_nonneg _) x
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ (energyDensity_nonneg he _))]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (integral_mono h1 ((h3.const_mul 4).add (h2.const_mul 4)) fun x =>
    (h.energyDensity_le_add hδ hPP' hA fun i => hB.selfDualCurvature_add i x).trans
      (add_le_add (mul_le_mul_of_nonneg_left (h4 x) (by norm_num)) le_rfl)).trans ?_
  rw [integral_add' (h3.const_mul 4) (h2.const_mul 4), integral_const_mul, integral_const_mul,
    integral_indicator_const _ hUm, smul_eq_mul, measureReal_def, hU]
  rw [charge, inv_mul_le_iff₀ (by positivity)] at ha
  linarith

variable [I.Boundaryless] [T2Space M] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {p : Λ → Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}

/-- **Solutions for frames which converge to `e`** approximately solve the equation for `e`. -/
theorem IsFramePath.exists_isApproximateSolution (h : IsFramePath he p K) (hK : IsCompact K)
    (hτ : Continuous τ) (hP : frameVolume e P.support ≠ ⊤) (hPK : Disjoint K (closure P.support))
    {κ : Type*} {l : Filter κ} {s : κ → Λ} {t₀ : Λ} (hs : Tendsto s l (𝓝 t₀))
    (hnear : ∀ δ > 0, ∀ᶠ n in l, IsFrameNear he (p (s n)) K δ)
    {P' : ∀ n, Perturbation (I := I) (p (s n)) q} (hPP' : ∀ n, IsSameTerm he P (P' n))
    {A : κ → Fin 4 → M → ℍ[ℝ]} (hA : ∀ n, IsConnection I q (A n))
    (hB : ∀ n, IsSolution (h.isLocalFrameOn (s n)) (P' n) (formIn he (p (s n)) (A n))) {a : ℝ}
    (ha : ∀ᶠ n in l, charge he (A n) ≤ a) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, IsApproximateSolution he P τ ε l A := by
  have hP0 : ∀ n i {x}, x ∉ P.support → P.toFun (A n) i x = 0 := fun n i x hx => P.eq_zero i hx
  have hPb : ∀ n i x, ‖P.toFun (A n) i x‖ ≤ P.bound := fun n i x =>
    (Finset.single_le_sum (f := fun i => ‖P.toFun (A n) i x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (P.sum_norm_le (hA n) x)
  obtain ⟨ε₁, hε₁, hreg⟩ := h.exists_energyDensity_le hK (isCompact_closedBall t₀ 1)
  refine ⟨ε₁ / 2 ^ 16, by positivity, fun ε hε => ⟨hA, ?_, fun x => ?_, ?_, ?_⟩⟩
  · refine ⟨(4 * (P.bound ^ 2 * (frameVolume e P.support).toReal) + 8 * Real.pi ^ 2 * a).toNNReal,
      ((hnear (1 / 400) (by norm_num)).and ha).mono fun n hn => ?_⟩
    exact hn.1.lintegral_energyDensity_le le_rfl (hPP' n) (hB n) (hA n) hP hn.2
  · refine ⟨P.bound, univ, univ_mem, (hnear (min (1 / 8) (ε / 96)) (lt_min (by norm_num)
      (div_pos hε.1 (by norm_num)))).mono fun n hn y _ i => ?_⟩
    have h1 := hn.norm_selfDualCurvature_add_le (min_le_left _ _) (hPP' n) (hA n)
      ((hB n).selfDualCurvature_add i y)
    have h2 := norm_sub_le (selfDualCurvature he (A n) i y + P.toFun (A n) i y) (P.toFun (A n) i y)
    rw [add_sub_cancel_right] at h2
    have h3 : 96 * min (1 / 8) (ε / 96) * √(energyDensity he (A n) y) ≤
        ε * √(energyDensity he (A n) y) :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_right (1 / 8) (ε / 96)]) (Real.sqrt_nonneg _)
    linarith [hPb n i y]
  · refine ⟨P.bound + 1, fun x hx => ?_⟩
    by_cases hxK : x ∈ K
    · obtain ⟨V, hV, hVn⟩ := hx
      obtain ⟨V', hV', N, hN⟩ := hreg x hxK (V ∩ (closure P.support)ᶜ) (inter_mem hV
        (isClosed_closure.isOpen_compl.mem_nhds (disjoint_left.1 hPK hxK)))
      have hsmall : ∀ᶠ n in l, ∀ y ∈ V', √(energyDensity he (A n) y) ≤ √(2 ^ 10 * N) := by
        filter_upwards [hnear (1 / 8) (by norm_num), hVn,
          hs.eventually_mem (Metric.closedBall_mem_nhds t₀ one_pos)] with n h1 h2 h3 y hy
        refine Real.sqrt_le_sqrt ((h1.energyDensity_le (hf := h.isLocalFrameOn (s n)) le_rfl
          (hB n).isConnection).trans (mul_le_mul_of_nonneg_left (hN (s n) h3 _
            (fun i => ((hB n).isConnection i).1) (fun i z hz => ?_) ?_ y hy) (by positivity)))
        · have h4 := (hB n).selfDualCurvature_add i z
          rwa [(hPP' n).toFun_eq (hA n), hP0 n i fun h => hz.2 (subset_closure h), add_zero] at h4
        · calc _ ≤ ∫⁻ z in V, ENNReal.ofReal (2 ^ 10) *
                ENNReal.ofReal (energyDensity he (A n) z) ∂((64 : ℝ≥0) : ℝ≥0∞) • frameVolume e :=
                lintegral_mono' (Measure.restrict_mono inter_subset_left
                  (h1.frameVolume_le (h.isLocalFrameOn (s n)) le_rfl)) fun z => by
                    rw [← ENNReal.ofReal_mul (by positivity)]
                    exact ENNReal.ofReal_le_ofReal (h1.energyDensity_formIn_le le_rfl (hA n))
            _ ≤ 64 * (ENNReal.ofReal (2 ^ 10) * ENNReal.ofReal ε) := by
                rw [Measure.restrict_smul, lintegral_smul_measure,
                  lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                exact mul_le_mul_right (mul_le_mul_right h2 _) _
            _ ≤ ENNReal.ofReal ε₁ := by
                have h4 := hε.2
                rw [le_div_iff₀ (by positivity)] at h4
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
                  ← ENNReal.ofReal_mul (by positivity)]
                exact ENNReal.ofReal_le_ofReal (by linarith)
      set c := √(2 ^ 10 * N)
      have hc : 0 ≤ c := Real.sqrt_nonneg _
      have := isLocallyFiniteMeasure_frameVolume he
      obtain ⟨O, hxO, hO, hOm⟩ := (frameVolume e).exists_isOpen_measure_lt_top x
      set W := interior V' ∩ O
      have hW : IsOpen W := isOpen_interior.inter hO
      have hW' : (frameVolume e).restrict W univ ≠ ⊤ := by
        rw [Measure.restrict_apply_univ]
        exact ((measure_mono inter_subset_right).trans_lt hOm).ne
      have hnorm : ∀ δ ∈ Ioc (0 : ℝ) (1 / 8), ∀ᶠ n in l, ∀ y ∈ W, ∀ i,
          ‖selfDualCurvature he (A n) i y + P.toFun (A n) i y‖ ≤ 96 * δ * c := fun δ hδ => by
        filter_upwards [hsmall, hnear δ hδ.1] with n h1 h2 y hy i
        exact (h2.norm_selfDualCurvature_add_le hδ.2 (hPP' n) (hA n)
          ((hB n).selfDualCurvature_add i y)).trans (mul_le_mul_of_nonneg_left
            (h1 y (interior_subset hy.1)) (mul_nonneg (by norm_num) hδ.1.le))
      refine ⟨W, hW.mem_nhds ⟨mem_interior_iff_mem_nhds.2 hV', hxO⟩, ?_, fun r hr => ?_⟩
      · have hδ : 0 < 1 / (96 * (c + 1)) := by positivity
        refine (hnorm _ ⟨lt_min (by norm_num) hδ, min_le_left _ _⟩).mono fun n h1 y hy i => ?_
        have h2 := norm_sub_le (selfDualCurvature he (A n) i y + P.toFun (A n) i y)
          (P.toFun (A n) i y)
        have h3 : 96 * min (1 / 8) (1 / (96 * (c + 1))) * c ≤ 1 := by
          calc _ ≤ 96 * (1 / (96 * (c + 1))) * (c + 1) := by
                gcongr
                · exact min_le_right _ _
                · linarith
            _ = 1 := by field_simp
        rw [add_sub_cancel_right] at h2
        linarith [hPb n i y, h1 y hy i]
      · refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
        set m := (frameVolume e).restrict W univ ^ r.toReal⁻¹
        have hm : m ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hW'
        have h1 : Tendsto (fun δ : ℝ => m * ENNReal.ofReal (3 * (96 * δ * c))) (𝓝 0) (𝓝 0) := by
          have h2 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (Continuous.tendsto
            (by fun_prop : Continuous fun δ : ℝ => 3 * (96 * δ * c)) 0)) (.inr hm)
          simpa using h2
        obtain ⟨δ, h2, h3⟩ := (((h1.eventually (ge_mem_nhds hη)).filter_mono
          nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8))).exists
        refine (hnorm δ h3).mono fun n h4 => ?_
        refine (eLpNorm_le_of_ae_bound (ae_restrict_of_forall_mem hW.measurableSet
          fun y hy => ?_)).trans h2
        refine (norm_le_sum_norm _).trans ?_
        rw [Fin.sum_univ_succ]
        refine (add_le_add norm_zero.le (Finset.sum_le_sum fun i _ => h4 y hy i)).trans_eq ?_
        simp
    · have hoff : ∀ᶠ n in l, ∀ y ∈ Kᶜ, ∀ i,
          selfDualCurvature he (A n) i y + P.toFun (A n) i y = 0 :=
        (hnear (1 / 8) (by norm_num)).mono fun n hn y hy i =>
          hn.selfDualCurvature_add_eq_zero (hPP' n) (hA n) hy ((hB n).selfDualCurvature_add i y)
      refine ⟨Kᶜ, hK.isClosed.isOpen_compl.mem_nhds hxK, hoff.mono fun n hn y hy i => ?_,
        fun r _ => tendsto_const_nhds.congr' (hoff.mono fun n hn => ?_)⟩
      · rw [eq_neg_of_add_eq_zero_left (hn y hy i), norm_neg]
        exact (hPb n i y).trans (le_add_of_nonneg_right zero_le_one)
      · refine ((eLpNorm_congr_ae (g := 0) (ae_restrict_of_forall_mem
          hK.isClosed.isOpen_compl.measurableSet fun y hy => ?_)).trans eLpNorm_zero).symm
        ext i : 1
        exact Fin.cases rfl (hn y hy) i
  · obtain ⟨R, hR⟩ := (hK.image hτ).bddAbove
    refine ⟨R, fun t => (hnear (1 / 8) (by norm_num)).mono fun n hn x hx _ i => ?_⟩
    exact hn.selfDualCurvature_add_eq_zero (hPP' n) (hA n)
      (fun hxK => (hR (mem_image_of_mem τ hxK)).not_gt hx) ((hB n).selfDualCurvature_add i x)

end FurtherProofs.PropertyP
