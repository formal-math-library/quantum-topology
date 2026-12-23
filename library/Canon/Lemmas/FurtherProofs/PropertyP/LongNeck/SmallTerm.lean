/-
The slice term on long necks with little energy in the direction of time.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.WeakCrossing
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TimeLaw
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.CylinderCharge
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.QuietSlices

/-!
# The slice term on necks with little energy

On a neck let the ends of a solution with little energy in the direction of time be close to points
of a quiet system.  Near the ends the solution moves little, and far from them it is exponentially
close to a point of the system.  So the slice term is small in the square mean over the whole neck,
whatever its length.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.lintegral_toFun_sq_le_formSize`: the term near a connection
  at which it vanishes.
* `FurtherProofs.PropertyP.SliceTerm.IsQuietSystem.exists_setLIntegral_le`: the term on necks.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter FarTopology.InstantonClosed
open InstantonFloer (isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- Functions which decay exponentially from two times have small integrals far from both. -/
theorem exists_setLIntegral_exp_le {r : ℝ} (hr : 0 < r) : ∃ K, 0 ≤ K ∧ ∀ a b R, 0 ≤ R →
    ∫⁻ t in Ioo (a + R) (b - R), ENNReal.ofReal (Real.exp (-r * min (t - a) (b - t)) ^ 2) ≤
      ENNReal.ofReal (K * Real.exp (-r * R)) := by
  have h0 := memLp_exp_neg_mul_abs hr one_ne_zero ENNReal.one_ne_top
  rw [memLp_one_iff_integrable] at h0
  have hi (c : ℝ) : Integrable fun t : ℝ => Real.exp (-r * |t - c|) := h0.comp_sub_right c
  have hc (c : ℝ) : ∫ t, Real.exp (-r * |t - c|) = ∫ s, Real.exp (-r * |s|) :=
    integral_sub_right_eq_self (fun s => Real.exp (-r * |s|)) c
  refine ⟨2 * ∫ s, Real.exp (-r * |s|), by positivity, fun a b R hR => ?_⟩
  refine (setLIntegral_mono' measurableSet_Ioo (g := fun t => ENNReal.ofReal (Real.exp (-r * R) *
    (Real.exp (-r * |t - a|) + Real.exp (-r * |t - b|)))) fun t ht => ?_).trans
      ((setLIntegral_le_lintegral _ _).trans ?_)
  · have h1 : 0 ≤ t - a ∧ 0 ≤ b - t := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [abs_sub_comm t b, abs_of_nonneg h1.1, abs_of_nonneg h1.2, sq]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (Real.exp_le_exp.2 ?_) ?_ (Real.exp_pos _).le
      (Real.exp_pos _).le)
    · have h2 : R ≤ min (t - a) (b - t) := le_min (by linarith [ht.1]) (by linarith [ht.2])
      nlinarith
    · rcases min_choice (t - a) (b - t) with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (Real.exp_pos _).le
      · exact le_add_of_nonneg_left (Real.exp_pos _).le
  · rw [← ofReal_integral_eq_lintegral_ofReal (((hi a).fun_add (hi b)).const_mul _)
      (.of_forall fun t => by positivity), integral_const_mul, integral_add (hi a) (hi b), hc, hc]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] {G : Type*} [Group G] [MulAction G N]
  {q : G → ℍ[ℝ]} {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}
  {S : SliceTerm hf q} {A x : Fin 3 → N → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] in
/-- A gauge transformation of a transform. -/
theorem gaugeTransform_inv_mul {u w : N → ℍ[ℝ]} (hu : u ∈ gaugeGroup J q) (hw : w ∈ gaugeGroup J q)
    (A : Fin 3 → N → ℍ[ℝ]) : gaugeTransform f ((fun y => (u y)⁻¹) * w) (gaugeTransform f u A) =
      gaugeTransform f w A := by
  have h1 := inv_mem_gaugeGroup hu
  have h2 : (u * ((fun y => (u y)⁻¹) * w)) = w :=
    funext fun y => mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hu y) (w y)
  rw [← gaugeTransform_mul (hu.1.mdifferentiable (by simp))
    ((mul_mem h1 hw).1.mdifferentiable (by simp)) (ne_zero_of_mem_gaugeGroup hu), h2]

/-- The term of a connection is bounded in the square mean by the distance from one at which it
vanishes. -/
theorem SliceTerm.lintegral_toFun_sq_le_formSize (ht : IsTwist f q) (hA : IsConnection J q A)
    (hx : IsConnection J q x) (hx0 : S.toFun x = 0) :
    ∫⁻ y, ∑ i, ‖S.toFun A i y‖ₑ ^ 2 ∂frameVolume f ≤
      S.majorant.bound ^ 2 * ∫⁻ y, formSize (A - x) y ^ 2 ∂frameVolume f := by
  have h1 : ∀ y, ∑ i, ‖S.toFun A i y‖ₑ ^ 2 ≤ S.majorant.toFun (formSize (A - x)) y ^ 2 :=
    fun y => by
      have h2 := S.formSize_mul_sub_le (f := fun _ => 1) y hA hx contMDiff_const fun g y => by
        rw [mul_one, mul_inv_cancel₀ (ht.ne_zero g)]
      simp only [hx0, Pi.zero_apply, mul_zero, zero_sub, mul_one, frameDeriv_fun_const, zero_add,
        one_mul] at h2
      refine le_trans ?_ (pow_le_pow_left' h2 2)
      rw [sq (formSize _ _), formSize, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [enorm_neg, sq]
      refine mul_le_mul_right ?_ _
      have h3 := Finset.single_le_sum (f := fun i => ‖-S.toFun A i y‖ₑ) (fun _ _ => zero_le) hi
      rwa [enorm_neg] at h3
  have h2 : ∀ u : N → ℝ≥0∞, ∫⁻ y, u y ^ 2 ∂frameVolume f = eLpNorm u 2 (frameVolume f) ^ 2 :=
    fun u => by
      simpa using (eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := frameVolume f) (p := 2)
        two_ne_zero).symm
  have h3 : Measurable (formSize (A - x)) := Finset.measurable_fun_sum _ fun i _ =>
    ((hA i).1.continuous.sub (hx i).1.continuous).enorm.measurable
  refine (lintegral_mono h1).trans ?_
  rw [h2, h2, ← mul_pow]
  exact pow_le_pow_left' (S.majorant.eLpNorm_le h3 one_le_two) 2

/-- The term at the end of a path which starts near a connection at which it vanishes. -/
theorem SliceTerm.lintegral_toFun_sq_le_of_norm_sub_le [BoundarylessManifold J N] [CompactSpace N]
    (ht : IsTwist f q) {B : Fin 3 → N → ℍ[ℝ]} (hA : IsConnection J q A) (hB : IsConnection J q B)
    (hx : IsConnection J q x) (hx0 : S.toFun x = 0) {w : N → ℍ[ℝ]} (hw : w ∈ gaugeGroup J q)
    {ε η : ℝ} (h : ∀ i y, ‖gaugeTransform f w B i y - x i y‖ ≤ ε)
    (hη : ∫ y, ∑ i, ‖A i y - B i y‖ ^ 2 ∂frameVolume f ≤ η) :
    ∫⁻ y, ∑ i, ‖S.toFun A i y‖ₑ ^ 2 ∂frameVolume f ≤ ENNReal.ofReal
      (S.majorant.bound ^ 2 * (6 * η + 18 * ε ^ 2 * (frameVolume f).real univ)) := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have hn : ∀ y (a : ℍ[ℝ]), ‖(w y)⁻¹ * a * w y‖ = ‖a‖ := fun y a => by
    rw [norm_mul, norm_mul, norm_inv, hw.2.1 y, inv_one, one_mul, mul_one]
  have h1 := lintegral_toFun_sq_le_formSize (S := S) ht (hA.gaugeTransform ht hf hw) hx hx0
  have h2 : ∀ i y, ‖S.toFun (gaugeTransform f w A) i y‖ₑ = ‖S.toFun A i y‖ₑ := fun i y => by
    rw [S.toFun_gaugeTransform ht hA hw, ← ofReal_norm, hn, ofReal_norm]
  simp only [h2] at h1
  refine h1.trans ?_
  have hc : Continuous fun y => ∑ i, ‖A i y - B i y‖ ^ 2 := continuous_finsetSum _ fun i _ =>
    ((hA i).1.continuous.sub (hB i).1.continuous).norm.pow 2
  have hi := hc.integrable_of_hasCompactSupport (μ := frameVolume f) (.of_compactSpace _)
  have h3 : ∀ y, formSize (gaugeTransform f w A - x) y ^ 2 ≤
      ENNReal.ofReal (6 * ∑ i, ‖A i y - B i y‖ ^ 2 + 18 * ε ^ 2) := fun y => by
    have h4 : ∀ i, ‖(gaugeTransform f w A - x) i y‖ ≤ ‖A i y - B i y‖ + ε := fun i => by
      have h5 : (gaugeTransform f w A - x) i y = (w y)⁻¹ * (A i y - B i y) * w y +
          (gaugeTransform f w B i y - x i y) := by
        simp only [Pi.sub_apply, gaugeTransform]
        noncomm_ring
      rw [h5]
      exact (norm_add_le _ _).trans (add_le_add (hn y _).le (h i y))
    have h5 : formSize (gaugeTransform f w A - x) y =
        ENNReal.ofReal (∑ i, ‖(gaugeTransform f w A - x) i y‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
      simp only [ofReal_norm]
      rfl
    rw [h5, ← ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.sum_le_sum fun i _ => h4 i) 2).trans ?_)
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (‖A 0 y - B 0 y‖ - ‖A 1 y - B 1 y‖),
      sq_nonneg (‖A 0 y - B 0 y‖ - ‖A 2 y - B 2 y‖), sq_nonneg (‖A 1 y - B 1 y‖ - ‖A 2 y - B 2 y‖),
      sq_nonneg (‖A 0 y - B 0 y‖ + ‖A 1 y - B 1 y‖ + ‖A 2 y - B 2 y‖ - 3 * ε)]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_coe_nnreal]
  refine mul_le_mul_right ((lintegral_mono h3).trans ?_) _
  rw [← ofReal_integral_eq_lintegral_ofReal ((hi.const_mul 6).fun_add (integrable_const _))
    (.of_forall fun y => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add (hi.const_mul 6) (integrable_const _), integral_const_mul, integral_const,
    smul_eq_mul]
  linarith

end Slice

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {G κ : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {S : SliceTerm f.isFrame q}
  {x : κ → Form N}

/-- A solution with little energy in the direction of time moves little in the temporal gauge. -/
theorem SliceTerm.IsSlowSolution.integral_norm_sub_sq_le {B : Fin 4 → ℝ × N → ℍ[ℝ]} {a b ε : ℝ}
    (h : S.IsSlowSolution (Icc a b) B ε) {u : ℝ → N → ℍ[ℝ]} {C : ℝ → Form N}
    (hu : ∀ t, u t ∈ gaugeGroup (𝓡 3) q) (hC : IsConnectionPath (𝓡 3) q C)
    (hCv : ∀ t i y, formVelocity C t i y = (u t y)⁻¹ *
      curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ (t, y) * u t y) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    ∫ y, ∑ i, ‖C t i y - C s i y‖ ^ 2 ∂frameVolume f.toFun ≤ (t - s) * ε := by
  refine (FarTopology.InstantonClosed.integral_norm_sub_sq_le hC.contMDiff hst).trans
    (mul_le_mul_of_nonneg_left ?_ (by linarith))
  have h1 := h.integral_le s t hst (Icc_subset_Icc has htb)
  rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc] at h1
  refine (integral_congr_ae (.of_forall fun τ => integral_congr_ae (.of_forall fun y =>
    Finset.sum_congr rfl fun i _ => ?_))).trans_le h1
  rw [hCv, inner_conj ((hu τ).2.1 y), real_inner_self_eq_norm_sq]

/-- **Solutions with little energy in the direction of time** whose ends are near critical points:
the term is small in the square mean, whatever the length of the neck. -/
theorem SliceTerm.IsQuietSystem.exists_setLIntegral_le (hS : S.IsQuietSystem x)
    (ht : IsTwist f.toFun q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (B : Fin 4 → ℝ × N → ℍ[ℝ]) (a b : ℝ) (k l : κ) (v w : N → ℍ[ℝ]), a ≤ b →
      IsConnectionOver (𝓡 3) q univ B →
      (∀ t ∈ Icc a b, ∀ i y, selfDualCurvature (isLocalFrameOn_cylinderFrame f.isFrame) B i (t, y) +
        S.toFun (timeSlice B t) i y = 0) → v ∈ gaugeGroup (𝓡 3) q → w ∈ gaugeGroup (𝓡 3) q →
      (∀ i y, ‖gaugeTransform f.toFun v (timeSlice B a) i y - x k i y‖ ≤ ε) →
      (∀ i y, ‖gaugeTransform f.toFun w (timeSlice B b) i y - x l i y‖ ≤ ε) →
      ∫ t in a..b, ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ
        (t, y)‖ ^ 2 ∂frameVolume f.toFun ≤ ε →
      ∫⁻ t in Ioc a b, ∫⁻ y, ∑ i, ‖S.toFun (timeSlice B t) i y‖ₑ ^ 2 ∂frameVolume f.toFun ≤
        ENNReal.ofReal δ := by
  have := isLocallyFiniteMeasure_frameVolume f.isFrame
  obtain ⟨ε₀, hε₀, r, hr, K, hK⟩ := hS.exists_near_Icc
  obtain ⟨K₁, hK₁, hexp⟩ := exists_setLIntegral_exp_le hr
  set V := (frameVolume f.toFun).real univ
  set M : ℝ := S.majorant.bound ^ 2
  have hV : 0 ≤ V := measureReal_nonneg
  have hM : 0 ≤ M := by positivity
  obtain ⟨R, hR, hR1⟩ : ∃ R, M * (18 * K ^ 2 * V) * (K₁ * Real.exp (-r * R)) < δ / 3 ∧ 1 ≤ R := by
    have h1 : Tendsto (fun R => M * (18 * K ^ 2 * V) * (K₁ * Real.exp (-r * R))) atTop (𝓝 0) := by
      have h2 := (Real.tendsto_exp_comp_nhds_zero.2 ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg
        (neg_lt_zero.2 hr))).const_mul (M * (18 * K ^ 2 * V) * K₁)
      simpa [mul_assoc] using h2
    exact ((h1.eventually_lt_const (by positivity)).and (eventually_ge_atTop 1)).exists
  obtain ⟨ε, hε, hεR, hεε⟩ : ∃ ε, 0 < ε ∧ M * (6 * (R * ε) + 18 * ε ^ 2 * V) * R < δ / 3 ∧
      ε ≤ ε₀ := by
    have h1 : Continuous fun ε : ℝ => M * (6 * (R * ε) + 18 * ε ^ 2 * V) * R := by fun_prop
    have h2 := (h1.tendsto' 0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨ε, h3, h4⟩ := ((h2.eventually_lt_const (show 0 < δ / 3 by positivity)).and
      (Ioc_mem_nhdsGT hε₀)).exists
    exact ⟨ε, h4.1, h3, h4.2⟩
  refine ⟨ε, hε, fun B a b k l v w hab hB h0 hv hw hva hwb hF => ?_⟩
  obtain ⟨u, C, hu, hC, hCu, hCv⟩ := hB.exists_temporalGauge ht
  have hBt : ∀ t, IsConnection (𝓡 3) q (timeSlice B t) :=
    (hB.isConnectionPath contDiff_id fun _ => mem_univ _).isConnection
  have hslow := S.isSlowSolution_Icc isOpen_univ (subset_univ _) hB h0 hF
  have hslow' := S.isSlowSolution_Icc isOpen_univ (subset_univ _) hB h0 (hF.trans hεε)
  set p : ℝ → ℝ≥0∞ := fun t => ∫⁻ y, ∑ i, ‖S.toFun (timeSlice B t) i y‖ₑ ^ 2 ∂frameVolume f.toFun
  have hx (k) : S.toFun (x k) = 0 := hS.toFun_eq_zero k
  -- the energy of the path in the temporal gauge
  have hE : ∀ s t, a ≤ s → s ≤ t → t ≤ b → t - s ≤ R →
      ∫ y, ∑ i, ‖C t i y - C s i y‖ ^ 2 ∂frameVolume f.toFun ≤ R * ε := fun s t has hst htb h1 =>
    (hslow.integral_norm_sub_sq_le hu hC hCv has hst htb).trans
      (mul_le_mul_of_nonneg_right h1 hε.le)
  -- the term near the ends
  have hend : ∀ c t (k : κ) (w : N → ℍ[ℝ]), w ∈ gaugeGroup (𝓡 3) q →
      (∀ i y, ‖gaugeTransform f.toFun w (timeSlice B c) i y - x k i y‖ ≤ ε) →
      ∫ y, ∑ i, ‖C t i y - C c i y‖ ^ 2 ∂frameVolume f.toFun ≤ R * ε →
      p t ≤ ENNReal.ofReal (M * (6 * (R * ε) + 18 * ε ^ 2 * V)) := fun c t k w hw hwc hct => by
    have h1 := S.lintegral_toFun_sq_le_of_norm_sub_le ht (hC.isConnection t) (hC.isConnection c)
      (hS.isCritical k).1 (hx k) (mul_mem (inv_mem_gaugeGroup (hu c)) hw) (fun i y => by
        rw [hCu, gaugeTransform_inv_mul (hu c) hw]
        exact hwc i y) hct
    refine le_trans (le_of_eq (lintegral_congr fun y => Finset.sum_congr rfl fun i _ => ?_)) h1
    rw [hCu, S.toFun_gaugeTransform ht (hBt t) (hu t), ← ofReal_norm, ← ofReal_norm, norm_mul,
      norm_mul, norm_inv, (hu t).2.1 y, inv_one, one_mul, mul_one]
  -- the term far from the ends
  have hmid : ∀ t ∈ Ioo (a + R) (b - R), p t ≤ ENNReal.ofReal (M * (18 * K ^ 2 * V)) *
      ENNReal.ofReal (Real.exp (-r * min (t - a) (b - t)) ^ 2) := fun t htR => by
    obtain ⟨k, w, -, hw, h1⟩ := hK B a b (by linarith [htR.1, htR.2]) hslow'
    refine (S.lintegral_toFun_sq_le_of_norm_sub_le ht (hBt t) (hBt t) (hS.isCritical k).1 (hx k)
      (hw t) (h1 t ⟨by linarith [htR.1], by linarith [htR.2]⟩).norm_sub_le (η := 0)
        (by simp)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hI : Ioc a b ⊆ (Icc a (min b (a + R)) ∪ Ioo (a + R) (b - R)) ∪ Icc (max a (b - R)) b :=
    fun t ht => by
      rcases le_or_gt t (a + R) with h1 | h1
      · exact Or.inl (Or.inl ⟨ht.1.le, le_min ht.2 h1⟩)
      rcases lt_or_ge t (b - R) with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨max_le ht.1.le h2, ht.2⟩
  have hthird : ∀ c d, d - c ≤ R → (∀ t ∈ Icc c d, p t ≤
      ENNReal.ofReal (M * (6 * (R * ε) + 18 * ε ^ 2 * V))) →
      ∫⁻ t in Icc c d, p t ≤ ENNReal.ofReal (δ / 3) := fun c d hcd h1 => by
    refine (setLIntegral_mono' measurableSet_Icc h1).trans ?_
    rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hcd (by positivity)).trans hεR.le)
  refine (lintegral_mono_set hI).trans ((lintegral_union_le _ _ _).trans ((add_le_add
    ((lintegral_union_le _ _ _).trans (add_le_add (hthird _ _ ?_ fun t h1 => ?_) ?_))
      (hthird _ _ ?_ fun t h1 => ?_)).trans_eq (b := ENNReal.ofReal (δ / 3) +
        ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3)) ?_))
  · linarith [min_le_right b (a + R)]
  · exact hend a t k v hv hva (hE a t le_rfl h1.1 (h1.2.trans (min_le_left _ _))
      (by linarith [h1.2.trans (min_le_right _ _)]))
  · refine (setLIntegral_mono' measurableSet_Ioo hmid).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hexp a b R (by linarith)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hR.le
  · linarith [le_max_right a (b - R)]
  · refine hend b t l w hw hwb ?_
    simp only [norm_sub_rev (C t _ _)]
    exact hE t b ((le_max_left _ _).trans h1.1) h1.2 le_rfl
      (by linarith [(le_max_right _ _).trans h1.1])
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end FurtherProofs.PropertyP
