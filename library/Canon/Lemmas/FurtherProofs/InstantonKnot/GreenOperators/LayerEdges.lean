/-
Smooth functions in the layers of a wide strip, near the edges of the strip.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LayerTests

/-!
# Smooth solutions near the edges

For right-hand sides in the layers of a wide strip the equation on the strip has small smooth
solutions. We cut them off in the middle of the strip `[0, 1] × ℝ`, so that only the part near the
edges is left. The error is small, too, if the layers are thin.

## Main result

* `FloerAnalysis.exists_isStripTest_edge`: the solutions near the edges.
-/

open MeasureTheory Set Complex
open scoped BoundedContinuousFunction ContDiff
open FurtherProofs.InstantonKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

/-- A cut-off function near the edges of the interval. -/
private theorem exists_edgeCutoff {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ (ψ : ℝ → ℝ) (M : ℝ), 0 ≤ M ∧
    ContDiff ℝ ∞ ψ ∧ (∀ s, ψ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s ∈ Icc ℓ (1 - ℓ), ψ s = 0) ∧
      (∀ s ∉ Ioo (0 : ℝ) 1, ψ s = 1) ∧ ∀ s, |deriv ψ s| ≤ M := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = fun s : ℝ =>
    Real.smoothTransition (s / ℓ) * Real.smoothTransition ((1 - s) / ℓ) := ⟨_, rfl⟩
  have h1 : ContDiff ℝ ∞ θ := by
    rw [hθ]
    exact (Real.smoothTransition.contDiff.comp (contDiff_id.div_const ℓ)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ℓ))
  have h2 (s : ℝ) : θ s ∈ Icc (0 : ℝ) 1 := hθ ▸
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have h3 (s : ℝ) (hs : s ∉ Ioo (0 : ℝ) 1) : θ s = 0 := by
    rw [hθ]
    rcases le_or_gt s 0 with h | h
    · simp [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hℓ.le)]
    · have h4 : 1 - s ≤ 0 := sub_nonpos.2 (not_lt.1 fun h5 => hs ⟨h, h5⟩)
      simp [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h4 hℓ.le)]
  have h4 : HasCompactSupport θ := .intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun s hs =>
    h3 s fun h => hs (Ioo_subset_Icc_self h)
  obtain ⟨M, hM⟩ := (h1.continuous_deriv (by simp)).bounded_above_of_compact_support h4.deriv
  refine ⟨fun s => 1 - θ s, M, (norm_nonneg _).trans (hM 0), contDiff_const.sub h1,
    fun s => ⟨sub_nonneg.2 (h2 s).2, sub_le_self _ (h2 s).1⟩, fun s hs => ?_,
    fun s hs => by simp [h3 s hs], fun s => ?_⟩
  · have h5 : θ s = 1 := by
      rw [hθ]
      simp [Real.smoothTransition.one_of_one_le ((one_le_div hℓ).2 hs.1),
        Real.smoothTransition.one_of_one_le ((one_le_div hℓ).2 (by linarith [hs.2] : ℓ ≤ 1 - s))]
    simp [h5]
  · rw [deriv_const_sub, abs_neg]
    exact hM s

variable {d : ℕ} {α β : ℝ} {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
  {m c : Fin d → ℝ × ℝ →ᵇ ℝ} {a : ℂ → EuclideanSpace ℂ (Fin d)} {ψ : ℝ → ℝ}

/-- The operator on the wide strip, for multiples of functions. -/
private theorem wideOperator_smul (hψ : ContDiff ℝ ∞ ψ) (ha : ContDiff ℝ ∞ a) (z : ℂ) :
    wideOperator S m c (fun z => ψ z.re • a z) z =
      ψ z.re • wideOperator S m c a z - (I * deriv ψ z.re) • a z := by
  have h1 := (((hψ.differentiable (by simp) z.re).hasDerivAt.comp_hasFDerivAt z
    reCLM.hasFDerivAt).smul (ha.differentiable (by simp) z).hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun z : ℂ => ψ z.re • a z) z = _ := h1
  rw [wideOperator, wideOperator, h2]
  ext j
  simp
  ring

/-- **Smooth solutions for right-hand sides in the layers**, that are zero in the middle of the
strip `[0, 1] × ℝ`. -/
theorem exists_isStripTest_edge (d : ℕ) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (A : ℝ)
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {ε ℓ : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) : ∃ L₀ > 0,
    ∀ {r α β : ℝ} {B : Fin d → Set ℝ} {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
      {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
      {θ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] F}, 0 < r →
      α ∈ Icc (-L₀) 0 → β ∈ Icc 1 (1 + L₀) →
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) → ‖θ‖ ≤ A → ‖S‖ ≤ A →
      (clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S) θ).IsInvertible →
      (∀ x, ‖x‖ ≤ A * ‖clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S) θ x‖) →
        ∀ h : SquarePaths (IntervalFunctions d α β),
          (changeInterval α β 0 1).compLpL 2 volume h = 0 → ∀ τ > 0,
          ∃ (a₀ a : ℂ → EuclideanSpace ℂ (Fin d)) (y₀ x y : SquarePaths (IntervalFunctions d α β)),
            IsStripTest α β a₀ ∧ IsPlanePath (wideOperator S m c a₀) y₀ ∧ ‖y₀ - h‖ ≤ τ ∧
            IsStripTest α β a ∧ IsPlanePath a x ∧ IsPlanePath (wideOperator S m c a) y ∧
            ‖x‖ ≤ ε * ‖h‖ + τ ∧ ‖y - h‖ ≤ ε * ‖h‖ + τ ∧
            (∀ z : ℂ, z.re ∈ Icc ℓ (1 - ℓ) → a z = 0) ∧
            ∀ z : ℂ, z.re ∉ Ioo 0 1 → wideOperator S m c a z = wideOperator S m c a₀ z := by
  obtain ⟨ψ, M, hM, hψ, hψ1, hψ0, hψe, hψM⟩ := exists_edgeCutoff hℓ
  obtain ⟨L₀, hL₀, h0⟩ := exists_isStripTest_near d hK hκ A F (ε := ε / (1 + M)) (by positivity)
  refine ⟨L₀, hL₀, fun {r α β B m m' c c' S θ} hr hα hβ hw hθ hS hT hTA h hh τ hτ => ?_⟩
  obtain ⟨a₀, x₀, y₀, ha₀, hx₀, hy₀, n1, n2⟩ := h0 hr hα hβ hw hθ hS hT hTA h hh (τ / (2 + M))
    (by positivity)
  have hαβ : α < β := by linarith [hα.2, hβ.1]
  have hc := ha₀.contDiff.continuous
  obtain ⟨a, ha'⟩ : ∃ a, a = fun z : ℂ => ψ z.re • a₀ z := ⟨_, rfl⟩
  have ha : IsStripTest α β a := by
    have h1 (z : ℂ) (hz : z.re ∉ Ioo 0 1) : a z = a₀ z := by
      rw [ha']
      simp [hψe _ hz]
    refine ⟨ha' ▸ (hψ.comp reCLM.contDiff).smul ha₀.contDiff, ha₀.hasCompactSupport.mono
      fun z hz h2 => hz (by simp [ha', h2]), fun t => ?_, fun t => ?_⟩
    · rw [h1 _ fun h => h.1.not_ge hα.2]
      exact ha₀.left t
    · rw [h1 _ fun h => h.2.not_ge hβ.1]
      exact ha₀.right t
  have hop (z : ℂ) : wideOperator S m c a z =
      ψ z.re • wideOperator S m c a₀ z - (I * deriv ψ z.re) • a₀ z := by
    rw [ha']
    exact wideOperator_smul hψ ha₀.contDiff z
  obtain ⟨x, x', x'', hx, hx', hx'', -⟩ := ha.exists_path hαβ
  have hy := isPlanePath_wideOperator hα.2 hβ.1 (S := S) (m := m) (c := c) hx hx' hx''
  obtain ⟨y, hy'⟩ : ∃ y, y = x' + (x'' + fibreMul volume 2
    (sliceTerm α β (wallField m c) + pageStripTerm α β S) x) := ⟨_, rfl⟩
  rw [← hy'] at hy
  -- the error of the derivative
  have hψ' : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  obtain ⟨v, hv⟩ := exists_isPlanePath (α := α) (β := β)
    (f := fun z => (I * deriv ψ z.re) • a₀ z) (by fun_prop)
    (ha₀.hasCompactSupport.mono fun z hz h2 => hz (by simp [h2]))
  have n3 : ‖v‖ ≤ M * ‖x₀‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hv, hx₀] with t h1 h2
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [h1, h2] with s h3 h4
    rw [h3, h4, norm_smul, norm_mul, norm_I, one_mul, norm_real]
    exact mul_le_mul_of_nonneg_right (hψM s) (norm_nonneg _)
  have n4 : ‖x‖ ≤ ‖x₀‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hx, hx₀] with t h1 h2
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h1, h2] with s h3 h4
    rw [h3, h4, ha', norm_smul, Real.norm_of_nonneg (hψ1 s).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hψ1 s).2
  have n5 : ‖y + v - h‖ ≤ ‖y₀ - h‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hy, hv, hy₀, Lp.coeFn_sub (y + v) h, Lp.coeFn_add y v, Lp.coeFn_sub y₀ h,
      (changeInterval α β 0 1).coeFn_compLpL (p := 2) h,
      (hh ▸ Lp.coeFn_zero (IntervalFunctions d 0 1) 2 volume :
        (changeInterval α β 0 1).compLpL 2 volume h =ᵐ[volume] 0)] with t h1 h2 h3 h4 h5 h6 h7 h8
    rw [h4, Pi.sub_apply, h5, Pi.add_apply, h6, Pi.sub_apply]
    have h9 : changeInterval α β 0 1 (h t) = 0 := h7.symm.trans h8
    have h10 := (ae_restrict_iff' measurableSet_Icc).1
      (coeFn_changeInterval (α := (0 : ℝ)) (β := 1) (h t))
    have h11 := (ae_restrict_iff' measurableSet_Icc).1 (Lp.coeFn_zero (EuclideanSpace ℂ (Fin d)) 2
      (volume.restrict (Icc (0 : ℝ) 1)))
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h1, h2, h3, Lp.coeFn_sub (y t + v t) (h t), Lp.coeFn_add (y t) (v t),
      Lp.coeFn_sub (y₀ t) (h t), ae_restrict_of_ae h10, ae_restrict_of_ae h11,
      ae_restrict_mem measurableSet_Icc] with s e1 e2 e3 e4 e5 e6 e7 e8 hs
    rw [e4, Pi.sub_apply, e5, Pi.add_apply, e6, Pi.sub_apply, e1, e2, e3, hop, sub_add_cancel]
    by_cases h12 : s ∈ Icc (0 : ℝ) 1
    · have h13 : h t s = 0 := by
        have h14 := e7 h12
        rw [h9, e8 h12, indicator_of_mem hs] at h14
        exact h14.symm
      rw [h13, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg (hψ1 s).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hψ1 s).2
    · rw [hψe s fun h => h12 (Ioo_subset_Icc_self h), one_smul]
  have key {H u w : ℝ} (hH : 0 ≤ H) (k1 : u ≤ ε / (1 + M) * H + τ / (2 + M))
      (k2 : w ≤ τ / (2 + M)) : w ≤ τ ∧ u ≤ ε * H + τ ∧ w + M * u ≤ ε * H + τ := by
    have hτ' : (2 + M) * (τ / (2 + M)) = τ := by field_simp
    have t1 : 0 ≤ M * (τ / (2 + M)) := by positivity
    have t2 : 0 ≤ M * (ε / (1 + M) * H) := by positivity
    have t3 : (1 + M) * (ε / (1 + M) * H) = ε * H := by field_simp
    have t4 := mul_le_mul_of_nonneg_left k1 hM
    have t5 : 0 < τ / (2 + M) := by positivity
    have t6 : 0 ≤ ε / (1 + M) * H := by positivity
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨k1, k2, k3⟩ := key (norm_nonneg h) n1 n2
  refine ⟨a₀, a, y₀, x, y, ha₀, hy₀, k1, ha, hx, hy, n4.trans k2, ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  · have h1 := norm_sub_le (y + v - h) v
    rw [show y + v - h - v = y - h by abel] at h1
    exact h1.trans ((add_le_add n5 n3).trans k3)
  · rw [ha']
    simp [hψ0 _ hz]
  · have h1 : deriv ψ z.re = 0 :=
      IsLocalMax.deriv_eq_zero (.of_forall fun x => (hψ1 x).2.trans_eq (hψe _ hz).symm)
    rw [hop, hψe _ hz, h1, one_smul, ofReal_zero, mul_zero, zero_smul, sub_zero]

end FloerAnalysis
