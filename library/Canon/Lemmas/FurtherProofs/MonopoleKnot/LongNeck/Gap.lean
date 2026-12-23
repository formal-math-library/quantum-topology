/-
The gap of a spinor on a manifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutJets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracOperator

/-!
# The gap of a spinor on long necks

If a spinor on a manifold with a long neck is close to spinors with a gap on the two halves, it has
a gap, and the constant does not depend on the length of the neck.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.hasPhaseGap`: the gap on a long neck.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_zero norm_sq_eq_integral)

noncomputable section

namespace FurtherProofs.InstantonKnot

open MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {T : MetricFrame I M 4} {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {j : OpenPartialHomeomorph L M} {s : L → ℝ} {s' : R → ℝ} {r δ ε B : ℝ} {χ : L → ℝ} {χ' G : M → ℝ}
  {φ : M → ℍ[ℝ]} {φ' : L → ℍ[ℝ]} {φ'' : R → ℍ[ℝ]} {C : ℝ≥0}

/-- The cut-off on the left half is zero where the spinor need not be close. -/
private theorem abs_norm_sub_norm_le (X : LongNeck T' s T'' s' T r)
    (h' : ∀ y, X.time y < r / 2 → |‖φ y‖ - ‖φ' (X.left.symm y)‖| ≤ ε) {x : L}
    (hx : x ∈ X.left.source) (h0 : neckLeft (s x / r - 1) ≠ 0) :
    |‖φ (X.left x)‖ - ‖φ' x‖| ≤ ε := by
  have h1 := h' (X.left x) ?_
  · rwa [X.left.left_inv hx] at h1
  · rw [← X.isSharedCutoff.apply_eq x hx] at h0
    by_contra h2
    refine h0 (neckLeft_eq_zero ?_)
    rw [le_div_iff₀ X.pos]
    linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

namespace MetricFrame.IsSharedCutoff

/-- Functions which are cut off are integrable. -/
theorem integrable_sq_mul (h : T'.IsSharedCutoff T j δ χ χ') (hG : Integrable G T.volume) :
    Integrable (fun y => χ' y ^ 2 * G y) T.volume :=
  hG.bdd_mul (c := 1) (h.contMDiff'.continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun y => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (h.abs_le y))

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I' L] [SigmaCompactSpace L]

/-- Lebesgue norms of functions which are cut off agree on both manifolds. -/
theorem eLpNorm_smul_comp (h : T'.IsSharedCutoff T j δ χ χ') {f : M → ℝ}
    (hf : AEStronglyMeasurable f T.volume) (p : ℝ≥0∞) :
    eLpNorm (fun x => χ x • f (j x)) p T'.volume = eLpNorm (fun y => χ' y • f y) p T.volume := by
  have h0 : AEStronglyMeasurable (fun y => χ' y • f y) T.volume :=
    h.contMDiff'.continuous.aestronglyMeasurable.smul hf
  have h1 := h.toIsIdentification.eLpNorm_indicator_comp (p := p) h0
  rw [(indicator_eq_self (s := j.target)).2 fun y hy => by_contra fun h2 =>
    hy (by simp [h.symm.eq_zero h2])] at h1
  refine Eq.trans (congrArg (eLpNorm · p T'.volume) (funext fun x => ?_)) h1
  by_cases hx : x ∈ j.source
  · simp [hx, h.apply_eq x hx]
  · simp [hx, h.eq_zero hx]

/-- Integrals against the square of the cut-off agree on both manifolds. -/
theorem integral_sq_mul_comp (h : T'.IsSharedCutoff T j δ χ χ')
    (hG : AEStronglyMeasurable G T.volume) :
    ∫ x, χ x ^ 2 * G (j x) ∂T'.volume = ∫ y, χ' y ^ 2 * G y ∂T.volume := by
  have h0 : AEStronglyMeasurable (fun y => χ' y ^ 2 * G y) T.volume :=
    (h.contMDiff'.continuous.pow 2).aestronglyMeasurable.mul hG
  have h1 := h.toIsIdentification.integral_comp h0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := j.target) fun y hy => by
    simp [h.symm.eq_zero hy]] at h1
  rw [← h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := j.source) fun x hx => by
    simp [h.eq_zero hx]]
  exact setIntegral_congr_fun j.open_source.measurableSet fun x hx => by
    simp only [h.apply_eq x hx]

/-- Functions which are cut off and carried to the other manifold are integrable. -/
theorem integrable_sq_mul_comp (h : T'.IsSharedCutoff T j δ χ χ') (hG : Integrable G T.volume) :
    Integrable (fun x => χ x ^ 2 * G (j x)) T'.volume := by
  have h1 := memLp_one_iff_integrable.1
    (h.toIsIdentification.memLp_indicator_comp (memLp_one_iff_integrable.2 hG))
  refine (h1.bdd_mul (f := fun x => χ x ^ 2) (c := 1)
    (h.contMDiff.continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)).congr
      (ae_of_all _ fun x => ?_)
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (h.abs_le_left x)
  · by_cases hx : x ∈ j.source
    · simp [hx]
    · simp [h.eq_zero hx]

variable [T2Space L]

/-- The gap of a spinor for the part of a function on one half. -/
theorem integral_sq_mul_sq_le (h : T'.IsSharedCutoff T j δ χ χ') (hC : HasPhaseGap T' φ' C)
    (hφ : AEStronglyMeasurable φ T.volume) (hB : ∀ y, ‖φ y‖ ^ 2 ≤ B)
    (hφ' : ∀ x ∈ j.source, χ x ≠ 0 → |‖φ (j x)‖ - ‖φ' x‖| ≤ ε)
    (J : (MetricBundle.trivial T ℝ).jets) :
    ∫ y, χ' y ^ 2 * (MetricBundle.trivial T ℝ).jetValue J y ^ 2 ∂T.volume ≤
      2 * C * (∫ y, χ' y ^ 2 * ‖(MetricBundle.trivial T ℝ).jetGradient J y‖ ^ 2 ∂T.volume +
        (δ ^ 2 + ε ^ 2) * ‖(MetricBundle.trivial T ℝ).jetValue J‖ ^ 2 +
          ∫ y, χ' y ^ 2 * (‖φ y‖ ^ 2 * (MetricBundle.trivial T ℝ).jetValue J y ^ 2) ∂T.volume) := by
  set f := (MetricBundle.trivial T ℝ).jetValue J
  set g := (MetricBundle.trivial T ℝ).jetGradient J
  set K := h.cutJets h.toIsIdentification.trivial J
  have hf : Integrable (fun y => f y ^ 2) T.volume := (Lp.memLp f).integrable_sq
  have hg : Integrable (fun y => ‖g y‖ ^ 2) T.volume := (Lp.memLp g).norm.integrable_sq
  have hφf : Integrable (fun y => ‖φ y‖ ^ 2 * f y ^ 2) T.volume :=
    hf.bdd_mul (hφ.norm.pow 2) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hB y)
  -- the values
  have h0 : (MetricBundle.trivial T' ℝ).jetValue K =ᵐ[T'.volume] fun x => χ x * f (j x) := by
    rw [h.jetValue_cutJets h.toIsIdentification.trivial]
    exact h.coeFn_cutLp f
  have h1 : ‖(MetricBundle.trivial T' ℝ).jetValue K‖ ^ 2 = ∫ y, χ' y ^ 2 * f y ^ 2 ∂T.volume := by
    rw [norm_sq_eq_integral h0, ← h.integral_sq_mul_comp hf.1]
    simp [mul_pow]
  -- the gradients
  have h2 : ‖(MetricBundle.trivial T' ℝ).jetGradient K‖ ^ 2 ≤
      2 * (∫ y, χ' y ^ 2 * ‖g y‖ ^ 2 ∂T.volume + δ ^ 2 * ‖f‖ ^ 2) := by
    have h5 : ‖h.cutLp _ g‖ ^ 2 = ∫ y, χ' y ^ 2 * ‖g y‖ ^ 2 ∂T.volume := by
      rw [norm_sq_eq_integral (h.coeFn_cutLp g), ← h.integral_sq_mul_comp hg.1]
      simp [norm_smul, mul_pow]
    rw [← h5, ← mul_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_norm_add_norm_sub' _ (h.cutLp _ g)).trans
      (add_le_add_right (h.norm_jetGradient_cutJets_sub_le h.toIsIdentification.trivial J) _))
        2).trans add_sq_le
  -- the potential
  have h3 : ∫ x, ‖φ' x‖ ^ 2 * (MetricBundle.trivial T' ℝ).jetValue K x ^ 2 ∂T'.volume ≤
      2 * (∫ y, χ' y ^ 2 * (‖φ y‖ ^ 2 * f y ^ 2) ∂T.volume + ε ^ 2 * ‖f‖ ^ 2) := by
    have hG : Integrable (fun y => 2 * (‖φ y‖ ^ 2 * f y ^ 2 + ε ^ 2 * f y ^ 2)) T.volume :=
      (hφf.add (hf.const_mul _)).const_mul 2
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
      (h.integrable_sq_mul_comp hG) ?_).trans ?_
    · filter_upwards [h0] with x hx
      rw [hx]
      rcases eq_or_ne (χ x) 0 with h5 | h5
      · simp [h5]
      · have h6 := hφ' x (by_contra fun hxj => h5 (h.eq_zero hxj)) h5
        have h7 : ‖φ' x‖ ^ 2 ≤ 2 * (‖φ (j x)‖ ^ 2 + ε ^ 2) :=
          (pow_le_pow_left₀ (norm_nonneg _) (by linarith [neg_abs_le (‖φ (j x)‖ - ‖φ' x‖)]) 2).trans
            add_sq_le
        calc ‖φ' x‖ ^ 2 * (χ x * f (j x)) ^ 2 = χ x ^ 2 * (‖φ' x‖ ^ 2 * f (j x) ^ 2) := by ring
          _ ≤ χ x ^ 2 * (2 * (‖φ (j x)‖ ^ 2 + ε ^ 2) * f (j x) ^ 2) := by gcongr
          _ = _ := by ring
    · have hφf' := h.integrable_sq_mul hφf
      rw [h.integral_sq_mul_comp hG.1, norm_sq_eq_integral (f := f) Filter.EventuallyEq.rfl,
        ← integral_const_mul, ← integral_add hφf' (by simpa using hf.const_mul _),
        ← integral_const_mul]
      refine integral_mono (h.integrable_sq_mul hG)
        ((hφf'.add (by simpa using hf.const_mul _)).const_mul _) fun y => ?_
      have h8 : χ' y ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (h.abs_le y)
      have h9 := mul_le_mul_of_nonneg_right h8 (mul_nonneg (sq_nonneg ε) (sq_nonneg (f y)))
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (hC.norm_le K).1 2
  rw [← h1]
  refine h4.trans ((hC.sq_norm_le K).trans ?_)
  rw [mul_comm 2 (C : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((add_le_add h2 h3).trans (le_of_eq ?_)) C.coe_nonneg
  ring

/-- The norm in `L⁴` of the part of a function on one half. -/
theorem eLpNorm_four_smul_le (h : T'.IsSharedCutoff T j δ χ χ') (hC : HasPhaseGap T' φ' C)
    (hδ : δ ≤ 1) (J : (MetricBundle.trivial T ℝ).jets) :
    eLpNorm (fun y => χ' y • (MetricBundle.trivial T ℝ).jetValue J y) 4 T.volume ≤
      2 * C * ‖J‖ₑ := by
  set K := h.cutJets h.toIsIdentification.trivial J
  have h0 : (MetricBundle.trivial T' ℝ).jetValue K =ᵐ[T'.volume] fun x =>
      χ x • (MetricBundle.trivial T ℝ).jetValue J (j x) := by
    rw [h.jetValue_cutJets h.toIsIdentification.trivial]
    exact h.coeFn_cutLp _
  have h1 : ‖K‖ ≤ 2 * ‖J‖ := (h.norm_cutJets_le h.toIsIdentification.trivial J).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [← h.eLpNorm_smul_comp (Lp.aestronglyMeasurable _), ← eLpNorm_congr_ae h0]
  refine (hC.eLpNorm_le K).trans ?_
  rw [mul_comm 2 (C : ℝ≥0∞), mul_assoc]
  gcongr
  exact (ENNReal.coe_le_coe.2 (show ‖K‖₊ ≤ 2 * ‖J‖₊ from h1)).trans_eq (ENNReal.coe_mul _ _)

end MetricFrame.IsSharedCutoff

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L]
  [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R]

/-- **The gap of a spinor on long necks**: the constant does not depend on the length. -/
theorem LongNeck.hasPhaseGap (X : LongNeck T' s T'' s' T r) (hC' : HasPhaseGap T' φ' C)
    (hC'' : HasPhaseGap T'' φ'' C) (hφ : AEStronglyMeasurable φ T.volume)
    (h' : ∀ y, X.time y < r / 2 → |‖φ y‖ - ‖φ' (X.left.symm y)‖| ≤ ε)
    (h'' : ∀ y, -(r / 2) < X.time y → |‖φ y‖ - ‖φ'' (X.right.symm y)‖| ≤ ε) (hε : ε ≤ 1)
    (hr : neckSlope ≤ r) (hsmall : 8 * (C * ((neckSlope / r) ^ 2 + ε ^ 2)) ≤ 1) :
    HasPhaseGap T φ (4 * C + 2) := by
  have hB (y : M) : ‖φ y‖ ^ 2 ≤ 2 * C + 2 := by
    have hle {a b : ℝ} (ha : 0 ≤ a) (hb : b ^ 2 ≤ C) (h : |a - b| ≤ ε) : a ^ 2 ≤ 2 * C + 2 := by
      have h1 : a ^ 2 ≤ 2 * (b ^ 2 + (a - b) ^ 2) := by
        simpa using add_sq_le (a := b) (b := a - b)
      have h2 : (a - b) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (h.trans hε)
      linarith
    rcases lt_or_ge (X.time y) (r / 2) with h | h
    · exact hle (norm_nonneg _) (hC'.le _) (h' y h)
    · exact hle (norm_nonneg _) (hC''.le _) (h'' y (by linarith [X.pos]))
  have hl := X.isSharedCutoff
  have hl' := X.swap.isSharedCutoff
  refine ⟨hφ.norm.pow 2, fun x => sq_nonneg _, fun x => (hB x).trans ?_,
    fun J => ⟨WithLp.norm_fst_le _ J.1, WithLp.norm_snd_le _ J.1⟩, fun J => ?_,
      fun (J : (MetricBundle.trivial T ℝ).jets) => ?_⟩
  · push_cast
    linarith [C.coe_nonneg]
  · set f := (MetricBundle.trivial T ℝ).jetValue J
    have hδ : neckSlope / r ≤ 1 := (div_le_one X.pos).2 hr
    have h4 (y : M) : ‖f y‖ ≤
        ‖‖neckLeft (X.time y / r) • f y‖ + ‖neckLeft (X.swap.time y / r) • f y‖‖ := by
      rw [norm_smul, norm_smul, ← add_mul]
      refine (le_mul_of_one_le_left (norm_nonneg _) ?_).trans (Real.le_norm_self _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← X.neckLeft_sq_add y, ← sq_abs,
        ← sq_abs (neckLeft (X.swap.time y / r))]
      have h5 (t : ℝ) : |neckLeft t| ^ 2 ≤ |neckLeft t| := by
        rw [sq]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
      exact add_le_add (h5 _) (h5 _)
    have hL : AEStronglyMeasurable (fun y => neckLeft (X.time y / r) • f y) T.volume :=
      hl.contMDiff'.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)
    have hR : AEStronglyMeasurable (fun y => neckLeft (X.swap.time y / r) • f y) T.volume :=
      hl'.contMDiff'.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)
    refine (eLpNorm_mono h4).trans ((eLpNorm_add_le hL.norm hR.norm (by norm_num)).trans ?_)
    rw [eLpNorm_norm, eLpNorm_norm]
    refine (add_le_add (hl.eLpNorm_four_smul_le hC' hδ J)
      (hl'.eLpNorm_four_smul_le hC'' hδ J)).trans ?_
    rw [← add_mul, ← add_mul]
    gcongr
    push_cast
    norm_num
  · set f := (MetricBundle.trivial T ℝ).jetValue J
    set g := (MetricBundle.trivial T ℝ).jetGradient J
    have hf : Integrable (fun y => f y ^ 2) T.volume := (Lp.memLp f).integrable_sq
    have hφf : Integrable (fun y => ‖φ y‖ ^ 2 * f y ^ 2) T.volume :=
      hf.bdd_mul (hφ.norm.pow 2) (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hB y)
    have hadd {G : M → ℝ} (hG : Integrable G T.volume) :
        ∫ y, neckLeft (X.time y / r) ^ 2 * G y ∂T.volume +
          ∫ y, neckLeft (X.swap.time y / r) ^ 2 * G y ∂T.volume = ∫ y, G y ∂T.volume := by
      rw [← integral_add (hl.integrable_sq_mul hG) (hl'.integrable_sq_mul hG)]
      simp only [← add_mul, X.neckLeft_sq_add, one_mul]
    have h1 := hl.integral_sq_mul_sq_le hC' hφ hB (fun x => abs_norm_sub_norm_le X h') J
    have h2 := hl'.integral_sq_mul_sq_le hC'' hφ hB (fun x => abs_norm_sub_norm_le X.swap
      fun y hy => h'' y (by rw [swap_time] at hy; linarith)) J
    have hg : Integrable (fun y => ‖g y‖ ^ 2) T.volume := (Lp.memLp g).norm.integrable_sq
    have h3 := add_le_add h1 h2
    have hf' : ‖f‖ ^ 2 = ∫ y, f y ^ 2 ∂T.volume := by
      simpa using norm_sq_eq_integral (f := f) Filter.EventuallyEq.rfl
    have hg' : ‖g‖ ^ 2 = ∫ y, ‖g y‖ ^ 2 ∂T.volume := norm_sq_eq_integral Filter.EventuallyEq.rfl
    have hJ : ‖J‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 J.1
    have hP : 0 ≤ ∫ y, ‖φ y‖ ^ 2 * f y ^ 2 ∂T.volume := integral_nonneg fun y => by positivity
    have h4 : ‖f‖ ^ 2 ≤ 2 * C * (‖g‖ ^ 2 + ∫ y, ‖φ y‖ ^ 2 * f y ^ 2 ∂T.volume) +
        4 * (C * ((neckSlope / r) ^ 2 + ε ^ 2)) * ‖f‖ ^ 2 := by
      rw [hadd hf, ← hf'] at h3
      rw [hg', ← hadd hg, ← hadd hφf]
      refine h3.trans_eq ?_
      ring
    have h5 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖f‖)
    rw [hJ]
    push_cast
    linarith [sq_nonneg ‖g‖]

end FurtherProofs.InstantonKnot
