/-
Volumes of Levi forms on the complement of a hypersurface of affine space.
-/
import Canon.Lemmas.FurtherNotions.MongeAmpere.FubiniStudy
import Canon.Lemmas.FurtherNotions.MongeAmpere.Step

/-!
# Volumes of Levi forms off a hypersurface

On the complement of the zeros of a polynomial let a plurisubharmonic function differ from the
potential of the Fubini–Study form by a bounded function.  Then its volume form has finite volume,
and the logarithm of the polynomial is integrable for it.

## Main definition

* `FurtherNotions.MongeAmpere.exhaustion`: an exhaustion of the complement.

## Main results

* `FurtherNotions.MongeAmpere.exists_isExhaustion`
* `FurtherNotions.MongeAmpere.levi_exhaustion`
* `FurtherNotions.MongeAmpere.integrableOn_mul_det`
* `FurtherNotions.MongeAmpere.integrableOn_logDensity_mul_det`: the logarithm of the density.
-/

open FurtherTheory.Faithful Filter MeasureTheory Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff

noncomputable section

namespace FurtherNotions.MongeAmpere

variable {P : MvPolynomial (Fin 3) ℂ}

/-- A polynomial grows at most like a power of the norm of `(1, z)`. -/
theorem exists_norm_sq_eval_le (P : MvPolynomial (Fin 3) ℂ) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ z, ‖MvPolynomial.eval z P‖ ^ 2 ≤ M * normSqOne z ^ P.totalDegree := by
  obtain ⟨M, hM, h⟩ := exists_norm_eval_le P
  refine ⟨M ^ 2 * 2 ^ P.totalDegree, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM)
    (one_le_pow₀ one_le_two), fun z => ?_⟩
  have h0 := norm_nonneg z
  have h1 : (1 + ‖z‖) ^ 2 ≤ 2 * normSqOne z := by
    nlinarith [norm_sq_le_normSqOne z, sq_nonneg (1 - ‖z‖)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (h z) 2).trans ?_
  rw [mul_pow, ← pow_mul, mul_comm P.totalDegree, pow_mul, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h1 _) (sq_nonneg _)

/-- The logarithm of a polynomial, less a multiple of the potential. -/
def exhaustion (P : MvPolynomial (Fin 3) ℂ) (k : ℕ) (c : ℝ) (z : Fin 3 → ℂ) : ℝ :=
  Real.log (‖MvPolynomial.eval z P‖ ^ 2) - k * fubiniStudy z - c

/-- **The complement of the zeros of a polynomial** has an exhaustion. -/
theorem exists_isExhaustion (P : MvPolynomial (Fin 3) ℂ) : ∃ c : ℝ, ∀ k : ℕ, P.totalDegree < k →
    IsExhaustion {z | MvPolynomial.eval z P ≠ 0} (exhaustion P k c) := by
  obtain ⟨M, hM, h⟩ := exists_norm_sq_eval_le P
  have hMp : 0 < M := one_pos.trans_le hM
  have hc := MvPolynomial.continuous_eval P
  refine ⟨Real.log M + 1, fun k hk => ⟨isOpen_ne_fun hc continuous_const, fun z hz => ?_,
    fun z hz => ?_, fun R => ?_⟩⟩
  · have h1 : ContDiffAt ℝ ∞ (fun z => ‖MvPolynomial.eval z P‖ ^ 2) z :=
      ((AnalyticOnNhd.eval_mvPolynomial P z (mem_univ z)).contDiffAt.restrict_scalars ℝ).norm_sq ℝ
    exact ((h1.log (pow_ne_zero 2 (norm_ne_zero_iff.2 hz))).sub (contDiffAt_const.mul
      contDiff_fubiniStudy.contDiffAt)).sub contDiffAt_const
  · have h1 := Real.log_le_log (pow_pos (norm_pos_iff.2 hz) 2) (h z)
    rw [Real.log_mul hMp.ne' (pow_ne_zero _ (normSqOne_pos z).ne'),
      Real.log_pow (normSqOne z)] at h1
    have h2 : (P.totalDegree : ℝ) * fubiniStudy z ≤ k * fubiniStudy z :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk.le) (fubiniStudy_nonneg z)
    rw [exhaustion]
    rw [fubiniStudy] at h2 ⊢
    linarith
  · have e : {z | z ∈ {z | MvPolynomial.eval z P ≠ 0} ∧ -R ≤ exhaustion P k (Real.log M + 1) z} =
        {z | Real.exp (Real.log M + 1 - R) * normSqOne z ^ k ≤ ‖MvPolynomial.eval z P‖ ^ 2} := by
      ext z
      have h1 : 0 < Real.exp (Real.log M + 1 - R) * normSqOne z ^ k :=
        mul_pos (Real.exp_pos _) (pow_pos (normSqOne_pos z) k)
      have h2 : Real.log (Real.exp (Real.log M + 1 - R) * normSqOne z ^ k) =
          Real.log M + 1 - R + k * fubiniStudy z := by
        rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ (normSqOne_pos z).ne'), Real.log_exp,
          Real.log_pow, fubiniStudy]
      refine ⟨fun hz => ?_, fun hz => ?_⟩
      · rw [mem_ofPred_eq, ← Real.log_le_log_iff h1 (pow_pos (norm_pos_iff.2 hz.1) 2), h2]
        have h3 := hz.2
        rw [exhaustion] at h3
        linarith
      · have h3 : 0 < ‖MvPolynomial.eval z P‖ ^ 2 := h1.trans_le hz
        have h4 := Real.log_le_log h1 hz
        rw [h2] at h4
        refine ⟨fun h0 => ?_, ?_⟩
        · rw [h0] at h3
          simp at h3
        · rw [exhaustion]
          linarith
    rw [e]
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le
      (continuous_const.mul (contDiff_normSqOne.continuous.pow k)) (hc.norm.pow 2)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℂ))
      (r := M * Real.exp (R - Real.log M - 1))).subset fun z hz => mem_closedBall_zero_iff.2 ?_
    have h1 : Real.exp (Real.log M + 1 - R) * normSqOne z ^ k ≤ M * normSqOne z ^ P.totalDegree :=
      le_trans hz (h z)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
    have h2 : normSqOne z ≤ M * Real.exp (R - Real.log M - 1) := by
      have h3 : normSqOne z ≤ normSqOne z ^ (j + 1) :=
        le_self_pow₀ (one_le_normSqOne z) (Nat.succ_ne_zero j)
      have h4 := pow_pos (normSqOne_pos z) P.totalDegree
      have h5 : Real.exp (R - Real.log M - 1) * Real.exp (Real.log M + 1 - R) = 1 := by
        rw [← Real.exp_add, show R - Real.log M - 1 + (Real.log M + 1 - R) = 0 by ring,
          Real.exp_zero]
      have h6 : Real.exp (Real.log M + 1 - R) * normSqOne z ^ (j + 1) ≤ M := by
        rw [add_assoc, pow_add, ← mul_assoc, mul_right_comm] at h1
        exact le_of_mul_le_mul_right h1 h4
      calc normSqOne z ≤ Real.exp (R - Real.log M - 1) * (Real.exp (Real.log M + 1 - R) *
            normSqOne z ^ (j + 1)) := by rw [← mul_assoc, h5, one_mul]; exact h3
        _ ≤ Real.exp (R - Real.log M - 1) * M :=
          mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
        _ = _ := mul_comm _ _
    nlinarith [norm_sq_le_normSqOne z, sq_nonneg (1 - ‖z‖), norm_nonneg z]

/-- **The Levi form of the exhaustion** is a multiple of the Fubini–Study form. -/
theorem levi_exhaustion {z : Fin 3 → ℂ} (hz : MvPolynomial.eval z P ≠ 0) (k : ℕ) (c : ℝ) :
    levi (exhaustion P k c) z = (-(k : ℝ) : ℂ) • levi fubiniStudy z := by
  have hG : ContDiff ℝ ∞ fun s : ℝ => -(k : ℝ) * s - c := by fun_prop
  have h1 : levi (fun y => -(k : ℝ) * fubiniStudy y - c) z =
      (-(k : ℝ) : ℂ) • levi fubiniStudy z := by
    have h2 : deriv (fun s : ℝ => -(k : ℝ) * s - c) = fun _ => -(k : ℝ) := funext fun s => by
      simp
    refine (levi_comp (hG.contDiffAt.of_le (by norm_cast)) contDiff_fubiniStudy.contDiffAt).trans ?_
    rw [h2]
    simp
  rw [← h1, levi_comp_add (U := {z | MvPolynomial.eval z P ≠ 0}) (τ := id) (V := univ)
    (φ := fun y => -(k : ℝ) * fubiniStudy y - c) (G := fun y => MvPolynomial.eval y P)
    (isOpen_ne_fun (MvPolynomial.continuous_eval P) continuous_const) hz differentiableOn_id
    isOpen_univ (hG.comp contDiff_fubiniStudy).contDiffOn (mapsTo_univ _ _)
    ((AnalyticOnNhd.eval_mvPolynomial P).differentiableOn.mono (subset_univ _)) (fun _ h => h)
    fun y _ => by rw [exhaustion, id]; ring]
  have h3 : jacobian (id : (Fin 3 → ℂ) → Fin 3 → ℂ) z = 1 := by
    ext b a
    simp [jacobian, Matrix.one_apply, Pi.single_apply]
  rw [h3]
  simp

variable {φ : (Fin 3 → ℂ) → ℝ} {B : ℝ}

/-- **Mixed volumes.** The exhaustion is integrable for the volume form of a function that differs
from the potential of the Fubini–Study form by a bounded function. -/
theorem integrableOn_exhaustion_mul_det {c : ℝ} {k : ℕ}
    (h : IsExhaustion {z | MvPolynomial.eval z P ≠ 0} (exhaustion P k c)) (hP : P ≠ 0)
    (hφ : ∀ z, MvPolynomial.eval z P ≠ 0 → ContDiffAt ℝ ∞ φ z)
    (hφ0 : ∀ z, MvPolynomial.eval z P ≠ 0 → (levi φ z).PosSemidef)
    (hB : ∀ z, MvPolynomial.eval z P ≠ 0 → |φ z - fubiniStudy z| ≤ B) :
    IntegrableOn (fun z => exhaustion P k c z * (levi φ z).det.re)
      {z | MvPolynomial.eval z P ≠ 0} := by
  set U := {z | MvPolynomial.eval z P ≠ 0} with hU
  have hψ : ∀ z ∈ U, ContDiffAt ℝ ∞ fubiniStudy z := fun z _ => contDiff_fubiniStudy.contDiffAt
  have hψ0 : ∀ z ∈ U, (levi fubiniStudy z).PosSemidef := fun z _ => posSemidef_levi_fubiniStudy z
  have hv := fun z (hz : z ∈ U) => levi_exhaustion hz k c
  have step : ∀ {α β : (Fin 3 → ℂ) → ℝ}, (∀ z ∈ U, ContDiffAt ℝ ∞ α z) →
      (∀ z ∈ U, ContDiffAt ℝ ∞ β z) → (∀ z ∈ U, (levi α z).PosSemidef) →
      (∀ z ∈ U, (levi β z).PosSemidef) →
      IntegrableOn (fun z => exhaustion P k c z *
        (pairing (levi fubiniStudy z) (mixedCofactor (levi α z) (levi β z))).re) U →
      IntegrableOn (fun z => exhaustion P k c z *
        (pairing (levi φ z) (mixedCofactor (levi α z) (levi β z))).re) U :=
    fun hα hβ hα0 hβ0 hi => h.integrableOn_of_levi (Nat.cast_nonneg k) hφ hψ hφ0 hψ0 hv hB
      (isDivergenceFree_mixedCofactor h.isOpen hα hβ)
      (fun z hz A hA => pairing_mixedCofactor_nonneg hA (hα0 z hz) (hβ0 z hz)) hi
  have h0 : IntegrableOn (fun z => exhaustion P k c z * (pairing (levi fubiniStudy z)
      (mixedCofactor (levi fubiniStudy z) (levi fubiniStudy z))).re) U := by
    refine (((((integrable_log_norm_eval_mul_det hP).const_mul 2).sub
      (integrable_fubiniStudy_mul_det.const_mul k)).sub
        (integrable_det_fubiniStudy.const_mul c)).const_mul 6).integrableOn.congr_fun
          (fun z _ => ?_) h.isOpen.measurableSet
    simp only [pairing_mixedCofactor_self, Pi.sub_apply, exhaustion, Real.log_pow]
    simp
    ring
  have h1 := step hψ hψ hψ0 hψ0 h0
  simp only [pairing_mixedCofactor_comm (A := levi φ _)] at h1
  have h2 := step hφ hψ hφ0 hψ0 h1
  simp only [mixedCofactor_comm (A := levi φ _) (B := levi fubiniStudy _)] at h2
  simp only [pairing_mixedCofactor_comm (A := levi φ _) (B := levi fubiniStudy _)] at h2
  have h3 := step hφ hφ hφ0 hφ0 h2
  refine IntegrableOn.congr_fun (Integrable.const_mul h3 6⁻¹) (fun z _ => ?_)
    h.isOpen.measurableSet
  simp only [pairing_mixedCofactor_self]
  simp
  ring

/-- **The volume is finite**, and the potential and the logarithm of the polynomial are integrable,
for the volume form of a function that differs from the potential of the Fubini–Study form by a
bounded function. -/
theorem integrableOn_mul_det (hP : P ≠ 0)
    (hφ : ∀ z, MvPolynomial.eval z P ≠ 0 → ContDiffAt ℝ ∞ φ z)
    (hφ0 : ∀ z, MvPolynomial.eval z P ≠ 0 → (levi φ z).PosSemidef)
    (hB : ∀ z, MvPolynomial.eval z P ≠ 0 → |φ z - fubiniStudy z| ≤ B) :
    IntegrableOn (fun z => (levi φ z).det.re) {z | MvPolynomial.eval z P ≠ 0} ∧
      IntegrableOn (fun z => fubiniStudy z * (levi φ z).det.re) {z | MvPolynomial.eval z P ≠ 0} ∧
        IntegrableOn (fun z => Real.log ‖MvPolynomial.eval z P‖ * (levi φ z).det.re)
          {z | MvPolynomial.eval z P ≠ 0} := by
  obtain ⟨c, hc⟩ := exists_isExhaustion P
  have h1 := integrableOn_exhaustion_mul_det (hc _ (Nat.lt_succ_self _)) hP hφ hφ0 hB
  have h2 := integrableOn_exhaustion_mul_det (hc (P.totalDegree + 2) (by omega)) hP hφ hφ0 hB
  have hm : MeasurableSet {z | MvPolynomial.eval z P ≠ 0} :=
    (hc _ (Nat.lt_succ_self _)).isOpen.measurableSet
  have hd : ContinuousOn (fun z => (levi φ z).det.re) {z | MvPolynomial.eval z P ≠ 0} := fun z hz =>
    ((Complex.continuous_re.comp (continuous_id.matrix_det (n := Fin 3))).continuousAt.comp
      (continuousAt_pi.2 fun a => continuousAt_pi.2 fun b =>
        (contDiffAt_levi (hφ z hz) a b).continuousAt)).continuousWithinAt
  have h3 : IntegrableOn (fun z => (levi φ z).det.re) {z | MvPolynomial.eval z P ≠ 0} := by
    refine Integrable.mono h1 (hd.aestronglyMeasurable hm) ((ae_restrict_iff' hm).2
      (Eventually.of_forall fun z hz => ?_))
    have h4 := (hc _ (Nat.lt_succ_self _)).le_neg_one z hz
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine le_mul_of_one_le_left (abs_nonneg _) ?_
    rw [abs_of_nonpos (by linarith)]
    linarith
  have h4 : IntegrableOn (fun z => fubiniStudy z * (levi φ z).det.re)
      {z | MvPolynomial.eval z P ≠ 0} := by
    refine IntegrableOn.congr_fun (Integrable.sub h1 h2) (fun z _ => ?_) hm
    simp only [Pi.sub_apply, exhaustion]
    push_cast
    ring
  refine ⟨h3, h4, IntegrableOn.congr_fun (Integrable.const_mul ((Integrable.add h1
    (Integrable.const_mul h4 (P.totalDegree + 1))).add (Integrable.const_mul h3 c)) 2⁻¹)
      (fun z _ => ?_) hm⟩
  simp only [Pi.add_apply, exhaustion, Real.log_pow]
  push_cast
  ring

/-- **The Ricci potential is integrable** for the volume form of a function that differs from the
potential of the Fubini–Study form by a bounded function, if the density of the volume form has at
most a pole along the zeros of a polynomial. -/
theorem integrableOn_logDensity_mul_det (hP : P ≠ 0)
    (hφ : ∀ z, MvPolynomial.eval z P ≠ 0 → ContDiffAt ℝ ∞ φ z)
    (hφ0 : ∀ z, MvPolynomial.eval z P ≠ 0 → (levi φ z).PosSemidef)
    (hB : ∀ z, MvPolynomial.eval z P ≠ 0 → |φ z - fubiniStudy z| ≤ B) {C : ℝ} {k : ℕ}
    (hC : ∀ z, ‖MvPolynomial.eval z P‖ * (levi φ z).det.re ≤ C * normSqOne z ^ k) :
    IntegrableOn (fun z => (4 * φ z + Real.log (levi φ z).det.re) * (levi φ z).det.re)
      {z | MvPolynomial.eval z P ≠ 0} := by
  obtain ⟨h1, h2, h3⟩ := integrableOn_mul_det hP hφ hφ0 hB
  set U := {z | MvPolynomial.eval z P ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (MvPolynomial.continuous_eval P) continuous_const
  have hφc : ContinuousOn φ U := fun z hz => (hφ z hz).continuousAt.continuousWithinAt
  have hd := h1.aestronglyMeasurable
  have hφm : AEStronglyMeasurable φ (volume.restrict U) := hφc.aestronglyMeasurable hU.measurableSet
  refine Integrable.mono' (((integrable_det_fubiniStudy.const_mul
    (Real.exp (4 * B))).integrableOn (s := U)).add ((h1.const_mul (4 * B + |Real.log C|)).add
      ((h2.const_mul (4 + k)).add h3.norm)))
    (((hφm.const_mul 4).add (Real.measurable_log.comp_aemeasurable
      hd.aemeasurable).aestronglyMeasurable).mul hd) ((ae_restrict_iff' hU.measurableSet).2
        (Eventually.of_forall fun z hz => ?_))
  have hf0 : 0 ≤ (levi φ z).det.re := (Complex.le_def.1 (hφ0 z hz).det_nonneg).1
  have hW : (levi fubiniStudy z).det.re = Real.exp (-(4 * fubiniStudy z)) := by
    rw [det_levi_fubiniStudy, Complex.ofReal_re, Real.exp_neg, fubiniStudy, ← Real.log_rpow
      (normSqOne_pos z), Real.exp_log (Real.rpow_pos_of_pos (normSqOne_pos z) _)]
    norm_cast
  have hψ := fubiniStudy_nonneg z
  obtain ⟨hB1, hB2⟩ := abs_le.1 (hB z hz)
  simp only [Pi.add_apply, Real.norm_eq_abs, hW]
  set f := (levi φ z).det.re
  have hk : (0 : ℝ) ≤ 4 + k := by positivity
  have h4 : 0 ≤ (4 * B + |Real.log C|) * f + ((4 + k) * (fubiniStudy z * f) +
      |Real.log ‖MvPolynomial.eval z P‖ * f|) := by
    have := abs_nonneg (φ z - fubiniStudy z)
    have := (this.trans (hB z hz))
    positivity
  rcases hf0.eq_or_lt with hf | hf
  · rw [← hf] at h4 ⊢
    rw [mul_zero, abs_zero]
    positivity
  have hP0 : 0 < ‖MvPolynomial.eval z P‖ := norm_pos_iff.2 hz
  have hρ := pow_pos (normSqOne_pos z) k
  have hC0 : 0 < C := by
    by_contra h0
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) hρ.le, mul_pos hP0 hf, hC z]
  have h5 := Real.log_le_log (mul_pos hP0 hf) (hC z)
  rw [Real.log_mul hP0.ne' hf.ne', Real.log_mul hC0.ne' hρ.ne', Real.log_pow] at h5
  have h6 : Real.log (normSqOne z) = fubiniStudy z := rfl
  rw [h6] at h5
  refine abs_le.2 ⟨?_, ?_⟩
  · have h7 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-(4 * φ z))) hf)
    rw [Real.log_div (Real.exp_pos _).ne' hf.ne', Real.log_exp, le_sub_iff_add_le,
      le_div_iff₀ hf] at h7
    have h8 : Real.exp (-(4 * φ z)) ≤ Real.exp (4 * B) * Real.exp (-(4 * fubiniStudy z)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    nlinarith
  · have h7 : 4 * φ z + Real.log f ≤ 4 * B + |Real.log C| + (4 + k) * fubiniStudy z +
        |Real.log ‖MvPolynomial.eval z P‖| := by
      linarith [le_abs_self (Real.log C), neg_abs_le (Real.log ‖MvPolynomial.eval z P‖)]
    have h8 := mul_le_mul_of_nonneg_right h7 hf0
    rw [abs_mul, abs_of_pos hf]
    have h9 : 0 ≤ Real.exp (4 * B) * Real.exp (-(4 * fubiniStudy z)) := by positivity
    linarith

end FurtherNotions.MongeAmpere

end
