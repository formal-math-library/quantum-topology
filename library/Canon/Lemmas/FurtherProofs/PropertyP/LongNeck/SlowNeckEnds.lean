/-
The ends of long necks with little energy in the direction of time.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SliceSeparation
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SmallTerm

/-!
# The ends of necks with little energy

If a solution with little energy in the direction of time runs from one point of a quiet system to
another one, whatever the length of the neck, then these points are equivalent.

## Main results

* `FurtherProofs.PropertyP.eventually_isGaugeEquivalent_of_near`: connections which have
  transforms close to each other are equivalent.
* `FurtherProofs.PropertyP.SliceTerm.IsQuietSystem.exists_isGaugeEquivalent`: the two ends.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {f : Fin 3 → (y : N) → TangentSpace J y}

/-- The distance of two forms, measured along connections which have transforms close to them. -/
theorem norm_gaugeTransform_inv_mul_sub_le {v w : N → ℍ[ℝ]} (hv : v ∈ gaugeGroup J q)
    (hw : w ∈ gaugeGroup J q) (A B x z : Fin 3 → N → ℍ[ℝ]) (i : Fin 3) (y : N) :
    ‖gaugeTransform f ((fun y => (v y)⁻¹) * w) x i y - z i y‖ ≤
      ‖gaugeTransform f v A i y - x i y‖ + ‖A i y - B i y‖ +
        ‖gaugeTransform f w B i y - z i y‖ := by
  have hn (u : N → ℍ[ℝ]) (hu : u ∈ gaugeGroup J q) (A B : Fin 3 → N → ℍ[ℝ]) :
      ‖gaugeTransform f u A i y - gaugeTransform f u B i y‖ = ‖A i y - B i y‖ := by
    rw [gaugeTransform, gaugeTransform, add_sub_add_right_eq_sub, ← sub_mul, ← mul_sub, norm_mul,
      norm_mul, norm_inv, hu.2.1 y, inv_one, one_mul, mul_one]
  have h1 := hn _ (mul_mem (inv_mem_gaugeGroup hv) hw) x (gaugeTransform f v A)
  rw [gaugeTransform_inv_mul hv hw, norm_sub_rev (x i y)] at h1
  rw [← h1, ← hn w hw A B]
  simpa only [dist_eq_norm] using dist_triangle4 (gaugeTransform f ((fun y => (v y)⁻¹) * w) x i y)
    (gaugeTransform f w A i y) (gaugeTransform f w B i y) (z i y)

/-- **Connections which have transforms close to each other** are equivalent. -/
theorem eventually_isGaugeEquivalent_of_near [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold J N]
    [T2Space N] [CompactSpace N] (hf : IsLocalFrameOn J E ∞ f univ) (ht : IsTwist f q)
    {x z : Fin 3 → N → ℍ[ℝ]} (hx : IsConnection J q x) (hz : IsConnection J q z) :
    ∀ᶠ ρ : ℝ in 𝓝 0, ∀ (A B : Fin 3 → N → ℍ[ℝ]) (v w : N → ℍ[ℝ]), IsConnection J q A →
      IsConnection J q B → v ∈ gaugeGroup J q → w ∈ gaugeGroup J q →
      (∀ i y, ‖gaugeTransform f v A i y - x i y‖ ≤ ρ) →
      (∀ i y, ‖gaugeTransform f w B i y - z i y‖ ≤ ρ) →
      ∫ y, ∑ i, ‖A i y - B i y‖ ^ 2 ∂frameVolume f ≤ ρ → IsGaugeEquivalent f q x z := by
  have := isLocallyFiniteMeasure_frameVolume hf
  by_cases h : IsGaugeEquivalent f q x z
  · exact .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ => h
  obtain ⟨ε, hε, H⟩ := exists_lt_eLpNorm_gaugeTransform_sub hf ht hx hz h
  have h1 : Continuous fun ρ : ℝ => 6 * ρ ^ 2 * (frameVolume f).real univ + 3 * ρ := by fun_prop
  filter_upwards [(h1.tendsto' 0 0 (by simp)).eventually_lt_const
    (show (0 : ℝ) < (ε : ℝ) ^ 2 by positivity)] with ρ hρ A B v w hA hB hv hw hvA hwB hAB
  obtain ⟨i, hi⟩ := H _ (mul_mem (inv_mem_gaugeGroup hv) hw)
  refine absurd hi (not_lt.2 ?_)
  have hc : Continuous fun y => ∑ i, ‖A i y - B i y‖ ^ 2 := continuous_finsetSum _ fun i _ =>
    ((hA i).1.continuous.sub (hB i).1.continuous).norm.pow 2
  have hI := hc.integrable_of_hasCompactSupport (μ := frameVolume f) (.of_compactSpace _)
  have h2 : ∀ y, ‖(gaugeTransform f ((fun y => (v y)⁻¹) * w) x i - z i) y‖ₑ ^ 2 ≤
      ENNReal.ofReal (6 * ρ ^ 2 + 3 * ∑ i, ‖A i y - B i y‖ ^ 2) := fun y => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _)
      ((norm_gaugeTransform_inv_mul_sub_le hv hw A B x z i y).trans
        (add_le_add (add_le_add (hvA i y) le_rfl) (hwB i y))) 2).trans ?_)
    have h3 := Finset.single_le_sum (f := fun i => ‖A i y - B i y‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖A i y - B i y‖ - ρ)]
  have h3 := (lintegral_mono h2).trans_eq (ofReal_integral_eq_lintegral_ofReal
    ((integrable_const _).fun_add (hI.const_mul 3)) (.of_forall fun y => by positivity)).symm
  have h4 := eLpNorm_nnreal_pow_eq_lintegral (f := gaugeTransform f ((fun y => (v y)⁻¹) * w) x i -
    z i) (μ := frameVolume f) (p := 2) two_ne_zero
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] at h4
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, h4]
  refine h3.trans ?_
  rw [integral_add (integrable_const _) (hI.const_mul 3), integral_const, integral_const_mul,
    smul_eq_mul, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow ε.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Slice

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {G κ : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {S : SliceTerm f.isFrame q}
  {x : κ → Form N}

/-- **The ends of a neck with little energy** are near equivalent critical points. -/
theorem SliceTerm.IsQuietSystem.exists_isGaugeEquivalent [Finite κ] (hS : S.IsQuietSystem x)
    (ht : IsTwist f.toFun q) :
    ∃ ε > 0, ∀ (B : Fin 4 → ℝ × N → ℍ[ℝ]) (a b : ℝ) (k l : κ) (v w : N → ℍ[ℝ]), a ≤ b →
      IsConnectionOver (𝓡 3) q univ B → S.IsSlowSolution (Icc a b) B ε →
      v ∈ gaugeGroup (𝓡 3) q → w ∈ gaugeGroup (𝓡 3) q →
      (∀ i y, ‖gaugeTransform f.toFun v (timeSlice B a) i y - x k i y‖ ≤ ε) →
      (∀ i y, ‖gaugeTransform f.toFun w (timeSlice B b) i y - x l i y‖ ≤ ε) →
      IsGaugeEquivalent f.toFun q (x k) (x l) := by
  obtain ⟨ε₀, hε₀, r, hr, K, hK⟩ := hS.exists_near_Icc
  -- a distance which separates the critical points
  obtain ⟨ρ, hρ, hsep⟩ : ∃ ρ > 0, ∀ (k l : κ) (A B : Form N) (v w : N → ℍ[ℝ]),
      IsConnection (𝓡 3) q A → IsConnection (𝓡 3) q B → v ∈ gaugeGroup (𝓡 3) q →
      w ∈ gaugeGroup (𝓡 3) q → (∀ i y, ‖gaugeTransform f.toFun v A i y - x k i y‖ ≤ ρ) →
      (∀ i y, ‖gaugeTransform f.toFun w B i y - x l i y‖ ≤ ρ) →
      ∫ y, ∑ i, ‖A i y - B i y‖ ^ 2 ∂frameVolume f.toFun ≤ ρ →
      IsGaugeEquivalent f.toFun q (x k) (x l) := by
    have h1 := (eventually_all.2 fun k => eventually_all.2 fun l =>
      eventually_isGaugeEquivalent_of_near f.isFrame ht (hS.isCritical k).1
        (hS.isCritical l).1).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨ρ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ρ, h3, h2⟩
  obtain ⟨R, hR, hR1⟩ : ∃ R, K * Real.exp (-r * R) < ρ ∧ 1 ≤ R := by
    have h1 : Tendsto (fun R => K * Real.exp (-r * R)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_comp_nhds_zero.2 ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg
        (neg_lt_zero.2 hr))).const_mul K
    exact ((h1.eventually_lt_const hρ).and (eventually_ge_atTop 1)).exists
  have hερ : min ε₀ (ρ / (2 * R)) ≤ ρ :=
    (min_le_right _ _).trans (div_le_self hρ.le (by linarith))
  refine ⟨min ε₀ (ρ / (2 * R)), by positivity, fun B a b k l v w hab hB hslow hv hw hva hwb => ?_⟩
  obtain ⟨u, C, hu, hC, hCu, hCv⟩ := hB.exists_temporalGauge ht
  have hcmp : ∀ (c t : ℝ) (k l : κ) (v w : N → ℍ[ℝ]), a ≤ c → c ≤ t → t ≤ b → t - c ≤ 2 * R →
      v ∈ gaugeGroup (𝓡 3) q → w ∈ gaugeGroup (𝓡 3) q →
      (∀ i y, ‖gaugeTransform f.toFun v (timeSlice B c) i y - x k i y‖ ≤ ρ) →
      (∀ i y, ‖gaugeTransform f.toFun w (timeSlice B t) i y - x l i y‖ ≤ ρ) →
      IsGaugeEquivalent f.toFun q (x k) (x l) := fun c t k l v w hac hct htb hR' hv hw hvc hwt => by
    refine hsep k l (C c) (C t) _ _ (hC.isConnection c) (hC.isConnection t)
      (mul_mem (inv_mem_gaugeGroup (hu c)) hv) (mul_mem (inv_mem_gaugeGroup (hu t)) hw)
      (fun i y => ?_) (fun i y => ?_) ?_
    · rw [hCu, gaugeTransform_inv_mul (hu c) hv]
      exact hvc i y
    · rw [hCu, gaugeTransform_inv_mul (hu t) hw]
      exact hwt i y
    · simp only [norm_sub_rev (C c _ _)]
      refine (hslow.integral_norm_sub_sq_le hu hC hCv hac hct htb).trans ?_
      have h1 := mul_le_mul hR' (min_le_right ε₀ (ρ / (2 * R))) (by positivity) (by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at h1
  rcases le_or_gt (b - a) (2 * R) with h1 | h1
  · exact hcmp a b k l v w le_rfl hab le_rfl h1 hv hw (fun i y => (hva i y).trans hερ)
      fun i y => (hwb i y).trans hερ
  obtain ⟨k', w', -, hw', h2⟩ := hK B a b (by linarith) ⟨hslow.exists_isConnectionOver,
    hslow.eq_zero, fun c d hcd h => (hslow.integral_le c d hcd h).trans (min_le_left _ _)⟩
  have h3 : ∀ t, R ≤ t - a → R ≤ b - t → ∀ i y,
      ‖gaugeTransform f.toFun (w' t) (timeSlice B t) i y - x k' i y‖ ≤ ρ := fun t h3 h4 i y => by
    refine ((h2 t ⟨by linarith, by linarith⟩).norm_sub_le i y).trans ?_
    rcases le_total 0 K with h5 | h5
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h5) hR.le
      nlinarith [le_min h3 h4]
    · exact (mul_nonpos_of_nonpos_of_nonneg h5 (Real.exp_pos _).le).trans hρ.le
  exact (hcmp a (a + R) k k' v _ le_rfl (by linarith) (by linarith) (by linarith) hv (hw' _)
    (fun i y => (hva i y).trans hερ) (h3 _ (by linarith) (by linarith))).trans
      (hcmp (b - R) b k' l _ w (by linarith) (by linarith) le_rfl (by linarith) (hw' _) hw
        (h3 _ (by linarith) (by linarith)) fun i y => (hwb i y).trans hερ)

end FurtherProofs.PropertyP
