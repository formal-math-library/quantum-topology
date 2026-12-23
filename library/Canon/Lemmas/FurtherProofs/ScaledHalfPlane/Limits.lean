/-
The limits of terms of order zero at the ends of a half plane with marked points.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Rotation

/-!
# Limits at the ends

The limits of a term of order zero at a real marked point and at infinity add up, and a term that
has continuous limits is bounded at the scale.  The term `endTerm S` about a point of the closed
lower half plane has the limit `S` at infinity.

## Main definitions

* `ScaledHalfPlane.HasLimits`: continuous terms with given limits at all ends.

## Main results

* `ScaledHalfPlane.HasLimits.isTerm`: they are bounded at the scale.
* `ScaledHalfPlane.isSmall_of_ends`: terms that tend to zero at all ends do so at the scale.
* `ScaledHalfPlane.exists_hasLimits`: all continuous limits occur.
-/

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {X : Finset ℂ} {B B' : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {a : ℂ}
  {T T' : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

theorem hasEnd_iff : HasEnd B a T ↔ Tendsto (fun z => (starRingEnd ℂ) (z - a) • B z - T (z - a).arg)
    (𝓝[upperHalf \ {a}] a) (𝓝 0) := by
  rw [(nhdsWithin_hasBasis Metric.nhds_basis_closedBall _).tendsto_iff Metric.nhds_basis_closedBall]
  refine forall₂_congr fun ε hε => exists_congr fun δ => and_congr_right fun hδ => ?_
  simp only [mem_inter_iff, mem_closedBall_iff_norm, Set.mem_sdiff, mem_singleton_iff, sub_zero]
  exact ⟨fun h z hz => h z hz.2.1 hz.2.2 hz.1, fun h z h1 h2 h3 => h z ⟨h3, h1, h2⟩⟩

theorem hasTop_iff : HasTop B T ↔ Tendsto (fun z => (starRingEnd ℂ) z • B z - T z.arg)
    (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) := by
  rw [(hasBasis_cobounded_norm.inf_principal _).tendsto_iff Metric.nhds_basis_closedBall]
  refine forall₂_congr fun ε hε => exists_congr fun δ => ?_
  simp only [mem_inter_iff, mem_closedBall_iff_norm, sub_zero, true_and, mem_ofPred_eq]
  exact ⟨fun h z hz => h z hz.2 hz.1, fun h z h1 h2 => h z ⟨h2, h1⟩⟩

theorem HasEnd.add (h : HasEnd B a T) (h' : HasEnd B' a T') :
    HasEnd (fun z => B z + B' z) a fun θ => T θ + T' θ := by
  rw [hasEnd_iff] at *
  refine (add_zero (0 : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) ▸ h.add h').congr fun z => ?_
  rw [smul_add]
  abel

theorem HasTop.add (h : HasTop B T) (h' : HasTop B' T') :
    HasTop (fun z => B z + B' z) fun θ => T θ + T' θ := by
  rw [hasTop_iff] at *
  refine (add_zero (0 : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) ▸ h.add h').congr fun z => ?_
  rw [smul_add]
  abel

theorem HasEnd.sub (h : HasEnd B a T) (h' : HasEnd B' a T) :
    HasEnd (fun z => B z - B' z) a fun _ => 0 := by
  rw [hasEnd_iff] at *
  refine (sub_zero (0 : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) ▸ h.sub h').congr fun z => ?_
  rw [smul_sub]
  abel

theorem HasTop.sub (h : HasTop B T) (h' : HasTop B' T) :
    HasTop (fun z => B z - B' z) fun _ => 0 := by
  rw [hasTop_iff] at *
  refine (sub_zero (0 : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) ▸ h.sub h').congr fun z => ?_
  rw [smul_sub]
  abel

/-- A term that is continuous at a point contributes nothing to the end there. -/
theorem hasEnd_of_continuousWithinAt (h : ContinuousWithinAt B upperHalf a) :
    HasEnd B a fun _ => 0 := by
  rw [hasEnd_iff]
  have h1 : Tendsto (fun z => (starRingEnd ℂ) (z - a)) (𝓝[upperHalf \ {a}] a) (𝓝 0) := by
    refine (Continuous.tendsto' (by fun_prop) a 0 (by simp)).mono_left inf_le_left
  have h2 := h1.smul (h.mono_left (nhdsWithin_mono a sdiff_subset))
  rw [zero_smul ℂ (B a)] at h2
  exact h2.congr fun z => (sub_zero _).symm

theorem HasEnd.smul {χ : ℂ → ℝ} (h : HasEnd B a fun _ => 0) (hχ : ∀ z, |χ z| ≤ 1) :
    HasEnd (fun z => χ z • B z) a fun _ => 0 := by
  rw [hasEnd_iff] at *
  refine squeeze_zero_norm (fun z => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 h)
  rw [sub_zero, sub_zero, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hχ z)) (norm_nonneg _)

theorem HasTop.smul {χ : ℂ → ℝ} (h : HasTop B fun _ => 0) (hχ : ∀ z, |χ z| ≤ 1) :
    HasTop (fun z => χ z • B z) fun _ => 0 := by
  rw [hasTop_iff] at *
  refine squeeze_zero_norm (fun z => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 h)
  rw [sub_zero, sub_zero, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hχ z)) (norm_nonneg _)

theorem HasEnd.congr (h : HasEnd B a T) (h' : B =ᶠ[𝓝[upperHalf \ {a}] a] B') : HasEnd B' a T :=
  hasEnd_iff.2 ((hasEnd_iff.1 h).congr' (h'.mono fun z hz => by rw [hz]))

theorem HasTop.congr (h : HasTop B T) (h' : B =ᶠ[cobounded ℂ ⊓ 𝓟 upperHalf] B') : HasTop B' T :=
  hasTop_iff.2 ((hasTop_iff.1 h).congr' (h'.mono fun z hz => by rw [hz]))

/-- A condition that holds near the real marked points and near infinity holds off a compact set. -/
theorem exists_isCompact (hX : IsMarking X) {p : ℂ → Prop}
    (hend : ∀ a ∈ X, a.im = 0 → ∀ᶠ z in 𝓝[upperHalf \ {a}] a, p z)
    (htop : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, p z) :
    ∃ K ⊆ upperHalf \ X, IsCompact K ∧ ∀ z ∈ upperHalf \ X, z ∉ K → p z := by
  have h : ∀ a ∈ X, ∃ U, IsOpen U ∧ a ∈ U ∧ ∀ z ∈ U, z ∈ upperHalf → z ≠ a → p z := fun a ha => by
    obtain h0 | h0 := (hX.2 a ha).lt_or_eq
    · exact ⟨{z | z.im < 0}, isOpen_lt Complex.continuous_im continuous_const, h0,
        fun z (hz : z.im < 0) hz' => absurd hz hz'.not_gt⟩
    · obtain ⟨U, hU, haU, h1⟩ := mem_nhdsWithin.1 (hend a ha h0)
      exact ⟨U, hU, haU, fun z hz h2 h3 => h1 ⟨hz, h2, h3⟩⟩
  choose! U hU haU hp using h
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm.inf_principal _).mem_iff.1 htop
  refine ⟨(Metric.closedBall 0 R ∩ upperHalf) \ ⋃ a ∈ X, U a, fun z hz => ⟨hz.1.2, fun ha =>
    hz.2 (mem_biUnion ha (haU z ha))⟩, ((isCompact_closedBall 0 R).inter_right
      isClosed_upperHalf).diff (isOpen_biUnion hU), fun z hz hzK => ?_⟩
  by_cases h1 : z ∈ ⋃ a ∈ X, U a
  · obtain ⟨a, ha, h2⟩ := mem_iUnion₂.1 h1
    exact hp a ha z h2 hz.1 fun h3 => hz.2 (h3 ▸ ha)
  · refine hR ⟨?_, hz.1⟩
    by_contra h2
    exact hzK ⟨⟨mem_closedBall_zero_iff.2 (not_le.1 h2).le, hz.1⟩, h1⟩

theorem eventually_scale_le (hX : X.Nonempty) :
    ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, scale X z ≤ 2 * ‖z‖ := by
  obtain ⟨x₀, hx₀⟩ := hX
  have h : ∀ᶠ z in cobounded ℂ, ‖x₀‖ + 1 ≤ ‖z‖ :=
    hasBasis_cobounded_norm.mem_of_mem trivial
  refine (h.mono fun z hz => ?_).filter_mono inf_le_left
  have h1 : z ≠ x₀ := by
    rintro rfl
    linarith
  linarith [scale_le hx₀ h1, norm_sub_le z x₀]

theorem isSmall_of_ends (hX : IsMarking X) (hend : ∀ a ∈ X, a.im = 0 → HasEnd B a fun _ => 0)
    (htop : HasTop B fun _ => 0) : IsSmall X B := fun ε hε => by
  refine exists_isCompact hX (fun a ha ha' => ?_) ?_
  · have h1 := hasEnd_iff.1 (hend a ha ha')
    filter_upwards [h1.eventually (Metric.closedBall_mem_nhds 0 hε), self_mem_nhdsWithin]
      with z h2 h3
    rw [sub_zero, dist_zero_right, norm_smul, RCLike.norm_conj] at h2
    exact (mul_le_mul_of_nonneg_right (scale_le ha h3.2) (norm_nonneg _)).trans h2
  · have h1 := hasTop_iff.1 htop
    filter_upwards [h1.eventually (Metric.closedBall_mem_nhds 0 (half_pos hε)),
      eventually_scale_le hX.1] with z h2 h3
    rw [sub_zero, dist_zero_right, norm_smul, RCLike.norm_conj] at h2
    have := mul_le_mul_of_nonneg_right h3 (norm_nonneg (B z))
    linarith

theorem arg_mem_Icc {z : ℂ} (hz : z ∈ upperHalf) : z.arg ∈ Icc 0 Real.pi :=
  ⟨Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z⟩

/-- The argument is continuous on the half plane without the origin. -/
theorem continuousOn_arg : ContinuousOn Complex.arg (upperHalf \ {0}) := fun z hz => by
  by_cases h : z ∈ Complex.slitPlane
  · exact (Complex.continuousAt_arg h).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (h.1.lt_of_ne fun h' =>
      hz.2 (Complex.ext h' h.2)) h.2).mono sdiff_subset

theorem continuousOn_endTerm (hT : ContinuousOn T (Icc 0 Real.pi)) :
    ContinuousOn (endTerm T) (upperHalf \ {0}) :=
  (Complex.continuous_conj.continuousOn.inv₀ fun z hz => by simpa using hz.2).smul
    (hT.comp continuousOn_arg fun z hz => arg_mem_Icc hz.1)

/-- The values of a continuous term are bounded. -/
theorem exists_norm_le_of_continuousOn (hT : ContinuousOn T (Icc 0 Real.pi)) :
    ∃ M, ∀ z ∈ upperHalf, ‖T z.arg‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hT
  exact ⟨M, fun z hz => hM _ (arg_mem_Icc hz)⟩

theorem isTerm_of_ends (hX : IsMarking X) (hB : ContinuousOn B (upperHalf \ X))
    (hend : ∀ a ∈ X, a.im = 0 → ∃ T, ContinuousOn T (Icc 0 Real.pi) ∧ HasEnd B a T)
    (htop : ∃ T, ContinuousOn T (Icc 0 Real.pi) ∧ HasTop B T) : IsTerm X B := by
  refine ⟨aestronglyMeasurable_of_continuousOn hB, ?_⟩
  have h1 : ∀ a ∈ X, ∃ M, 0 ≤ M ∧ (a.im = 0 →
      ∀ᶠ z in 𝓝[upperHalf \ {a}] a, scale X z * ‖B z‖ ≤ M) := fun a ha => by
    by_cases ha' : a.im = 0
    · obtain ⟨T, hT, hBT⟩ := hend a ha ha'
      obtain ⟨M, hM⟩ := exists_norm_le_of_continuousOn hT
      refine ⟨|M| + 1, by positivity, fun _ => ?_⟩
      filter_upwards [(hasEnd_iff.1 hBT).eventually (Metric.closedBall_mem_nhds 0 one_pos),
        self_mem_nhdsWithin] with z h2 h3
      have h4 : z - a ∈ upperHalf := by simpa [upperHalf, ha'] using h3.1
      have h5 := norm_le_norm_add_norm_sub' ((starRingEnd ℂ) (z - a) • B z) (T (z - a).arg)
      rw [dist_zero_right] at h2
      rw [norm_smul, RCLike.norm_conj] at h5
      refine (mul_le_mul_of_nonneg_right (scale_le ha h3.2) (norm_nonneg _)).trans ?_
      linarith [hM _ h4, le_abs_self M]
    · exact ⟨0, le_rfl, fun h => absurd h ha'⟩
  choose! M hM0 hM using h1
  obtain ⟨T, hT, hBT⟩ := htop
  obtain ⟨M', hM'⟩ := exists_norm_le_of_continuousOn hT
  obtain ⟨K, hK, hKc, h1⟩ := exists_isCompact hX
    (p := fun z => scale X z * ‖B z‖ ≤ ∑ a ∈ X, M a + 2 * (|M'| + 1))
    (fun a ha ha' => (hM a ha ha').mono fun z hz => by
      linarith [Finset.single_le_sum hM0 ha, abs_nonneg M']) (by
    filter_upwards [(hasTop_iff.1 hBT).eventually (Metric.closedBall_mem_nhds 0 one_pos),
      eventually_scale_le hX.1, (eventually_principal.2 fun z hz => hz).filter_mono inf_le_right]
      with z h2 h3 h4
    have h5 := norm_le_norm_add_norm_sub' ((starRingEnd ℂ) z • B z) (T z.arg)
    rw [dist_zero_right] at h2
    rw [norm_smul, RCLike.norm_conj] at h5
    have h6 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (B z))
    linarith [hM' _ h4, le_abs_self M', Finset.sum_nonneg hM0])
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (f := fun z => scale X z * ‖B z‖)
    (((continuousOn_scale hX).mul hB.norm).mono hK)
  refine ⟨∑ a ∈ X, M a + 2 * (|M'| + 1) + |C|, fun z hz => ?_⟩
  have h2 := Finset.sum_nonneg hM0
  by_cases h3 : z ∈ K
  · linarith [(le_abs_self _).trans (hC z h3), le_abs_self C, abs_nonneg M']
  · linarith [h1 z hz h3, abs_nonneg C]

theorem endTerm_smul {t : ℝ} (ht : 0 < t) (z : ℂ) :
    endTerm T (t • z) = (t : ℂ)⁻¹ • endTerm T z := by
  rw [endTerm, endTerm, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_inv, mul_smul,
    Complex.arg_real_mul z ht]

theorem conj_smul_endTerm {z : ℂ} (hz : z ≠ 0) : (starRingEnd ℂ) z • endTerm T z = T z.arg := by
  rw [endTerm, smul_smul, mul_inv_cancel₀ (by simpa using hz), one_smul]

theorem hasEnd_endTerm (a : ℂ) (T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) :
    HasEnd (fun z => endTerm T (z - a)) a T := fun ε hε => by
  refine ⟨1, one_pos, fun z _ hz _ => ?_⟩
  rw [conj_smul_endTerm (sub_ne_zero.2 hz), sub_self, norm_zero]
  exact hε.le

theorem hasTop_endTerm (hT : ContinuousOn T (Icc 0 Real.pi)) {b : ℂ} (hb : b.im ≤ 0) :
    HasTop (fun z => endTerm T (z - b)) T := fun ε hε => by
  let A : Set ℂ := {u | 0 ≤ u.im ∧ 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 2}
  have hA : IsCompact A := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_upperHalf.inter
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))) ?_
    exact Metric.isBounded_closedBall.subset fun u hu => mem_closedBall_zero_iff.2 hu.2.2
  have hc : ContinuousOn (endTerm T) A := by
    refine (continuousOn_endTerm hT).mono fun u hu => ⟨hu.1, fun h => ?_⟩
    have := hu.2.1
    rw [mem_singleton_iff.1 h, norm_zero] at this
    linarith
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1
    (hA.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨‖b‖ / δ + 2 * ‖b‖ + 1, fun z hz hR => ?_⟩
  have h0 : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hR
  have h2 : ‖z‖⁻¹ * ‖b‖ < δ := by
    rw [inv_mul_eq_div, div_lt_iff₀ h0, ← div_lt_iff₀' hδ]
    linarith [norm_nonneg b]
  have h3 : ‖z‖⁻¹ * ‖b‖ ≤ 1 / 2 := by
    rw [inv_mul_eq_div, div_le_iff₀ h0]
    have : 0 ≤ ‖b‖ / δ := by positivity
    linarith
  have hn (y : ℂ) : ‖(‖z‖⁻¹ : ℝ) • y‖ = ‖z‖⁻¹ * ‖y‖ := by rw [norm_smul, norm_inv, norm_norm]
  have hz1 : ‖z‖⁻¹ * ‖z‖ = 1 := inv_mul_cancel₀ h0.ne'
  have h5 : ‖(‖z‖⁻¹ : ℝ) • (z - b) - (‖z‖⁻¹ : ℝ) • z‖ = ‖z‖⁻¹ * ‖b‖ := by
    rw [← smul_sub, hn, sub_sub_cancel_left, norm_neg]
  have h6 := abs_norm_sub_norm_le ((‖z‖⁻¹ : ℝ) • (z - b)) ((‖z‖⁻¹ : ℝ) • z)
  rw [h5, hn z, hz1, abs_le] at h6
  have hi : 0 ≤ ‖z‖⁻¹ := inv_nonneg.2 h0.le
  have h4 := h1 ((‖z‖⁻¹ : ℝ) • (z - b)) ⟨?_, by linarith, by linarith⟩ ((‖z‖⁻¹ : ℝ) • z)
    ⟨?_, by rw [hn, hz1]; norm_num, by rw [hn, hz1]; norm_num⟩ (by rwa [dist_eq_norm, h5])
  · have h7 : ∀ c : ℂ, ‖c • endTerm T (z - b) - c • endTerm T z‖ =
        ‖c‖ * ‖endTerm T (z - b) - endTerm T z‖ := fun c => by
      rw [← smul_sub c (endTerm T (z - b)) (endTerm T z), norm_smul]
    rw [endTerm_smul (inv_pos.2 h0), endTerm_smul (inv_pos.2 h0), dist_eq_norm, h7, norm_inv,
      Complex.norm_real, norm_inv, inv_inv, norm_norm] at h4
    rw [← conj_smul_endTerm (T := T) (norm_pos_iff.1 h0), h7, RCLike.norm_conj]
    exact h4.le
  · rw [Complex.smul_im, Complex.sub_im]
    exact mul_nonneg hi (by linarith [show 0 ≤ z.im from hz])
  · rw [Complex.smul_im]
    exact mul_nonneg hi hz

theorem continuousOn_endTerm_sub (hT : ContinuousOn T (Icc 0 Real.pi)) {b : ℂ} (hb : b.im ≤ 0) :
    ContinuousOn (fun z => endTerm T (z - b)) (upperHalf \ {b}) :=
  (continuousOn_endTerm hT).comp (by fun_prop) fun z hz => ⟨by
    have : 0 ≤ z.im := hz.1
    simpa [upperHalf] using hb.trans this, fun h => hz.2 (sub_eq_zero.1 h)⟩

/-- The term of order zero `B` is continuous and has the limits `T a` at the real marked points and
`T'` at infinity. -/
structure HasLimits (X : Finset ℂ) (B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ)
    (T : ℂ → ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (T' : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) : Prop where
  continuousOn : ContinuousOn B (upperHalf \ X)
  hasEnd : ∀ a ∈ X, a.im = 0 → ContinuousOn (T a) (Icc 0 Real.pi) ∧ HasEnd B a (T a)
  hasTop : ContinuousOn T' (Icc 0 Real.pi) ∧ HasTop B T'

theorem HasLimits.isTerm {T : ℂ → ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} (h : HasLimits X B T T')
    (hX : IsMarking X) : IsTerm X B :=
  isTerm_of_ends hX h.continuousOn (fun a ha ha' => ⟨T a, h.hasEnd a ha ha'⟩) ⟨T', h.hasTop⟩

theorem isMarking_singleton (ha : a.im ≤ 0) : IsMarking {a} :=
  ⟨Finset.singleton_nonempty a, by simpa using ha⟩

theorem HasLimits.congr {T T₁ : ℂ → ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} (h : HasLimits X B T T')
    (hT : ∀ a ∈ X, a.im = 0 → T a = T₁ a) : HasLimits X B T₁ T' :=
  ⟨h.continuousOn, fun a ha ha' => hT a ha ha' ▸ h.hasEnd a ha ha', h.hasTop⟩

theorem hasLimits_endTerm (hT' : ContinuousOn T' (Icc 0 Real.pi)) (ha : a.im ≤ 0) :
    HasLimits {a} (fun z => endTerm T' (z - a)) (fun _ => T') T' where
  continuousOn := by simpa using continuousOn_endTerm_sub hT' ha
  hasEnd b hb _ := by
    obtain rfl := Finset.mem_singleton.1 hb
    exact ⟨hT', hasEnd_endTerm b T'⟩
  hasTop := ⟨hT', hasTop_endTerm hT' ha⟩

theorem hasTop_zero : HasTop (0 : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) fun _ => 0 := fun ε hε =>
  ⟨0, fun z _ _ => by
    rw [Pi.zero_apply, sub_zero, norm_smul, norm_zero, mul_zero]
    exact hε.le⟩

/-- All continuous limits occur. -/
theorem exists_hasLimits {T : ℂ → ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hT : ∀ a ∈ X, a.im = 0 → ContinuousOn (T a) (Icc 0 Real.pi))
    (hT' : ContinuousOn T' (Icc 0 Real.pi)) : ∃ B, HasLimits X B T T' := by
  induction X using Finset.induction_on with
  | empty =>
    refine ⟨fun z => endTerm T' (z - -Complex.I), ?_, by simp, hT', hasTop_endTerm hT' (by simp)⟩
    refine (continuousOn_endTerm_sub hT' (by simp)).mono fun z hz => ⟨hz.1, ?_⟩
    rintro rfl
    have := hz.1
    norm_num [upperHalf] at this
  | insert a X ha ih =>
    obtain ⟨B, hB⟩ := ih fun b hb => hT b (Finset.mem_insert_of_mem hb)
    by_cases ha' : a.im = 0
    · let χ : ℂ → ℝ := fun z => max 0 (min 1 (2 - ‖z - a‖))
      have hχ : Continuous χ := by fun_prop
      have hTa := hT a (Finset.mem_insert_self a X) ha'
      have hc := hχ.continuousOn.smul (continuousOn_endTerm_sub hTa ha'.le)
      refine ⟨fun z => B z + χ z • endTerm (T a) (z - a), ?_, fun b hb hb' => ⟨hT b hb hb', ?_⟩,
        hT', ?_⟩
      · rw [Finset.coe_insert]
        exact (hB.continuousOn.mono (sdiff_subset_sdiff_right (subset_insert _ _))).add
          (hc.mono (sdiff_subset_sdiff_right (singleton_subset_iff.2 (mem_insert _ _))))
      · have hb0 : b ∈ upperHalf := hb'.ge
        obtain hba | hba := eq_or_ne b a
        · have h1 : HasEnd (fun z => χ z • endTerm (T a) (z - a)) a (T a) := by
            refine (hasEnd_endTerm a (T a)).congr (eventually_nhdsWithin_of_eventually_nhds ?_)
            filter_upwards [Metric.ball_mem_nhds a one_pos] with z hz
            have h2 : χ z = 1 := by
              rw [mem_ball_iff_norm] at hz
              simp only [χ]
              rw [min_eq_left (by linarith), max_eq_right zero_le_one]
            rw [h2]
            exact (one_smul ℝ (endTerm (T a) (z - a))).symm
          have h2 := (hasEnd_of_continuousWithinAt
            ((hB.continuousOn a ⟨hba ▸ hb0, ha⟩).mono_of_mem_nhdsWithin
              (nhdsWithin_sdiff (X := X) ha ▸ self_mem_nhdsWithin))).add h1
          rw [hba]
          simpa only [zero_add] using h2
        · have h1 : ContinuousWithinAt (fun z => χ z • endTerm (T a) (z - a)) upperHalf b :=
            (hc b ⟨hb0, hba⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _
              (isOpen_compl_singleton.mem_nhds hba))
          simpa only [add_zero] using (hB.hasEnd b ((Finset.mem_insert.1 hb).resolve_left hba)
            hb').2.add (hasEnd_of_continuousWithinAt h1)
      · have h1 : HasTop (fun z => χ z • endTerm (T a) (z - a)) fun _ => 0 := by
          refine hasTop_zero.congr (Eventually.filter_mono inf_le_left ?_)
          filter_upwards [hasBasis_cobounded_norm.mem_of_mem (i := ‖a‖ + 2) trivial] with z hz
          have h2 : χ z = 0 := by
            have : ‖a‖ + 2 ≤ ‖z‖ := hz
            simp only [χ]
            exact max_eq_left ((min_le_right _ _).trans (by linarith [norm_sub_norm_le z a]))
          rw [h2]
          exact (zero_smul ℝ (endTerm (T a) (z - a))).symm
        simpa only [add_zero] using hB.hasTop.2.add h1
    · refine ⟨B, hB.continuousOn.mono ?_, fun b hb hb' => hB.hasEnd b ?_ hb', hB.hasTop⟩
      · rw [Finset.coe_insert]
        exact sdiff_subset_sdiff_right (subset_insert _ _)
      · exact (Finset.mem_insert.1 hb).resolve_left fun h => ha' (h ▸ hb')

end ScaledHalfPlane

end
