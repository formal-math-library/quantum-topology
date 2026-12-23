/-
The one-form of a family of loops along the orbits of the conjugations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.LoopPrimitive
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.WordOrbit
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Families of loops and conjugations

The integrals of the logarithmic derivatives along the loops of a family change with the parameter
of the family by the integral of a commutator.  Hence the one-form of a family of loops, along a
vector that comes from a conjugation, is the pairing of the conjugating element with the right
logarithmic derivative of the loop at the end of the family.

## Main results

* `FurtherTheory.Faithful.integral_logForm_sub`, `FurtherTheory.Faithful.integral_fderiv_mul_sub`:
  the change of the integrals.
* `FurtherTheory.Faithful.integral_fderiv_mul_eq`: elements that commute with the loops.
* `FurtherTheory.Faithful.loopPrimitive_of_coboundary`: the one-form along a conjugation.
-/

open Filter MeasureTheory Set FlatConnection
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {𝔸 P F : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [HasSummableGeomSeries 𝔸]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

/-- The logarithmic derivative of the inverses of a family. -/
theorem logForm_ringInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → 𝔸} {x : E}
    (hG : DifferentiableAt ℝ G x) (hu : IsUnit (G x)) (v : E) :
    logForm (fun y => Ring.inverse (G y)) x v = -(fderiv ℝ G x v * Ring.inverse (G x)) := by
  obtain ⟨a, ha⟩ := hu
  have h : Ring.inverse (Ring.inverse (G x)) = G x := by
    rw [← ha, Ring.inverse_unit, Ring.inverse_unit, inv_inv]
  rw [logForm, fderiv_ringInverse hG ⟨a, ha⟩, h, logForm, mul_neg, ← mul_assoc, ← mul_assoc,
    Ring.mul_inverse_cancel _ ⟨a, ha⟩, one_mul]

/-- The change of the integral of the logarithmic derivative along a family of loops. -/
theorem integral_logForm_sub {G : (P × ℝ) × ℝ → 𝔸} {p : P}
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ G ((p, s), t) ∧ IsUnit (G ((p, s), t)))
    (hper : ∀ s, G ((p, s), 1) = G ((p, s), 0)) (ν : 𝔸 →L[ℝ] F) :
    (∫ t in (0 : ℝ)..1, ν (logForm G ((p, 1), t) (0, 1))) -
        ∫ t in (0 : ℝ)..1, ν (logForm G ((p, 0), t) (0, 1)) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ν (logForm G ((p, s), t) (0, 1) *
        logForm G ((p, s), t) ((0, 1), 0) - logForm G ((p, s), t) ((0, 1), 0) *
          logForm G ((p, s), t) (0, 1)) := by
  have hA := fun a s hs t ht => contDiffAt_logForm (hG s hs t ht).1 (hG s hs t ht).2 a
  refine integral_sub_integral (X := fun z => ν (logForm G z (0, 1)))
    (Z := fun z => ν (logForm G z ((0, 1), 0)))
    (W := fun z => ν (logForm G z (0, 1) * logForm G z ((0, 1), 0) -
      logForm G z ((0, 1), 0) * logForm G z (0, 1)))
    (fun s hs t ht => ν.contDiff.contDiffAt.comp _ (hA _ s hs t ht))
    (fun s hs t ht => ν.contDiff.contDiffAt.comp _ (hA _ s hs t ht)) (fun s hs => ?_)
    fun s hs t ht => ?_
  · have h : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ G ((p, s), t) ((0, 1), 0) =
        deriv (fun s => G ((p, s), t)) s := fun t ht =>
      (((hG s hs t ht).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (f := fun s => ((p, s), t)) s (((hasDerivAt_const s p).prodMk
          (hasDerivAt_id s)).prodMk (hasDerivAt_const s t))).deriv.symm
    rw [logForm, logForm, h 1 (by simp), h 0 (by simp), hper, funext hper]
  · have hd : ∀ a b, fderiv ℝ (fun z => ν (logForm G z a)) ((p, s), t) b =
        ν (fderiv ℝ (fun z => logForm G z a) ((p, s), t) b) := fun a b =>
      congrArg (fun L => L b) (ν.hasFDerivAt.comp ((p, s), t)
        ((hA a s hs t ht).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hd, hd, ← map_sub, fderiv_logForm_sub (hG s hs t ht).1 (hG s hs t ht).2]

/-- The change of the integral of the right logarithmic derivative along a family of loops. -/
theorem integral_fderiv_mul_sub {G : (P × ℝ) × ℝ → 𝔸} {p : P}
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ G ((p, s), t) ∧ IsUnit (G ((p, s), t)))
    (hper : ∀ s, G ((p, s), 1) = G ((p, s), 0)) (ν : 𝔸 →L[ℝ] F) :
    (∫ t in (0 : ℝ)..1, ν (fderiv ℝ G ((p, 1), t) (0, 1) * Ring.inverse (G ((p, 1), t)))) -
        ∫ t in (0 : ℝ)..1, ν (fderiv ℝ G ((p, 0), t) (0, 1) * Ring.inverse (G ((p, 0), t))) =
      -∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ν (G ((p, s), t) * (logForm G ((p, s), t) (0, 1) *
        logForm G ((p, s), t) ((0, 1), 0) - logForm G ((p, s), t) ((0, 1), 0) *
          logForm G ((p, s), t) (0, 1)) * Ring.inverse (G ((p, s), t))) := by
  have hG' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun z => Ring.inverse (G z)) ((p, s), t) ∧
        IsUnit (Ring.inverse (G ((p, s), t))) := fun s hs t ht =>
    ⟨ContDiffAt.ringInverse' (hG s hs t ht).1 (hG s hs t ht).2, (hG s hs t ht).2.ringInverse⟩
  have h := integral_logForm_sub hG' (fun s => by rw [hper]) ν
  have e : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a,
      logForm (fun z => Ring.inverse (G z)) ((p, s), t) a =
        -(fderiv ℝ G ((p, s), t) a * Ring.inverse (G ((p, s), t))) := fun s hs t ht a =>
    logForm_ringInverse ((hG s hs t ht).1.differentiableAt (by simp)) (hG s hs t ht).2 a
  have e1 : ∀ s ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..1,
      ν (logForm (fun z => Ring.inverse (G z)) ((p, s), t) (0, 1)) = -∫ t in (0 : ℝ)..1,
        ν (fderiv ℝ G ((p, s), t) (0, 1) * Ring.inverse (G ((p, s), t))) := fun s hs => by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [e s hs t ht, map_neg]
  rw [e1 1 (by simp), e1 0 (by simp), neg_sub_neg] at h
  rw [← neg_sub, h]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at hs ht
  have hi := Ring.mul_inverse_cancel _ (hG s hs t ht).2
  simp only [e s hs t ht, neg_mul_neg]
  simp only [logForm, mul_sub, sub_mul, ← mul_assoc, hi, one_mul]

omit [HasSummableGeomSeries 𝔸] in
/-- An element that commutes with the values of a function along a line commutes with its
derivative. -/
theorem commute_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → 𝔸} {z a : E}
    {T : 𝔸} (hG : DifferentiableAt ℝ G z) (h : ∀ r : ℝ, Commute T (G (z + r • a))) :
    Commute T (fderiv ℝ G z a) := by
  have h1 : HasDerivAt (fun r : ℝ => G (z + r • a)) (fderiv ℝ G z a) 0 := by
    have h2 : HasDerivAt (fun r : ℝ => z + r • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add z
    exact HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => z + r • a) 0
      (by simpa using hG.hasFDerivAt) h2
  have h3 := h1.mul_const T
  rw [← funext fun r => (h r).eq] at h3
  exact (h1.const_mul T).unique h3

/-- The integral of the right logarithmic derivative along a loop against an element that commutes
with the family does not change along a family of loops. -/
theorem integral_fderiv_mul_eq {G : (P × ℝ) × ℝ → 𝔸} {p : P}
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ G ((p, s), t) ∧ IsUnit (G ((p, s), t)))
    (hper : ∀ s, G ((p, s), 1) = G ((p, s), 0)) {μ : 𝔸 →L[ℝ] F} (hμ : ∀ a b, μ (a * b) = μ (b * a))
    {T : 𝔸} (hT : ∀ s t, Commute T (G ((p, s), t))) :
    ∫ t in (0 : ℝ)..1, μ (T * (fderiv ℝ G ((p, 1), t) (0, 1) * Ring.inverse (G ((p, 1), t)))) =
      ∫ t in (0 : ℝ)..1,
        μ (T * (fderiv ℝ G ((p, 0), t) (0, 1) * Ring.inverse (G ((p, 0), t)))) := by
  have h := integral_fderiv_mul_sub hG hper (μ.comp (ContinuousLinearMap.mul ℝ 𝔸 T))
  refine sub_eq_zero.1 (h.trans (neg_eq_zero.2 ?_))
  have key : ∀ s ∈ uIcc (0 : ℝ) 1, ∀ t ∈ uIcc (0 : ℝ) 1,
      μ.comp (ContinuousLinearMap.mul ℝ 𝔸 T) (G ((p, s), t) * (logForm G ((p, s), t) (0, 1) *
        logForm G ((p, s), t) ((0, 1), 0) - logForm G ((p, s), t) ((0, 1), 0) *
          logForm G ((p, s), t) (0, 1)) * Ring.inverse (G ((p, s), t))) = 0 := by
    intro s hs t ht
    rw [uIcc_of_le zero_le_one] at hs ht
    have hi : Commute T (Ring.inverse (G ((p, s), t))) := by
      obtain ⟨u, hu⟩ := (hG s hs t ht).2
      rw [← hu, Ring.inverse_unit]
      exact (hu ▸ hT s t : Commute T u).units_inv_right
    have hb : Commute T (logForm G ((p, s), t) (0, 1)) := hi.mul_right (commute_fderiv
      ((hG s hs t ht).1.differentiableAt (by simp)) fun r => by simpa using hT s (t + r))
    change μ (T * _) = 0
    generalize logForm G ((p, s), t) (0, 1) = b, logForm G ((p, s), t) ((0, 1), 0) = c at hb
    have e1 : T * (G ((p, s), t) * (b * c - c * b) * Ring.inverse (G ((p, s), t))) =
        G ((p, s), t) * (T * (b * c - c * b) * Ring.inverse (G ((p, s), t))) := by
      simp only [← mul_assoc, (hT s t).eq]
    have e2 : T * (b * c - c * b) = b * (T * c) - T * c * b := by
      rw [mul_sub, ← mul_assoc, hb.eq, mul_assoc, mul_assoc]
    rw [e1, hμ, mul_assoc, Ring.inverse_mul_cancel _ (hG s hs t ht).2, mul_one, e2, map_sub, hμ b,
      sub_self]
  rw [intervalIntegral.integral_congr fun s hs =>
    (intervalIntegral.integral_congr fun t ht => key s hs t ht).trans
      intervalIntegral.integral_zero, intervalIntegral.integral_zero]

/-- **The one-form of a family of loops along a conjugation.** -/
theorem loopPrimitive_of_coboundary {g : ℕ} {τ : 𝔸 →L[ℝ] ℝ} (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {ρ : P × ℝ → FreeGroup (Fin g × Fin 2) →* 𝔸} {G : (P × ℝ) × ℝ → 𝔸} {x v : P} {T : 𝔸}
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ G ((x, s), t) ∧ IsUnit (G ((x, s), t)))
    (hper : ∀ s, G ((x, s), 1) = G ((x, s), 0))
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ContDiffAt ℝ ∞ (fun z => ρ z w) (x, t))
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      fderiv ℝ G ((x, s), t) ((v, 0), 0) = T * G ((x, s), t) - G ((x, s), t) * T)
    (hv' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w,
      fderiv ℝ (fun z => ρ z w) (x, t) (v, 0) = T * ρ (x, t) w - ρ (x, t) w * T)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, τ (T * (fderiv ℝ G ((x, 0), t) (0, 1) *
      Ring.inverse (G ((x, 0), t)))) + τ (T * logForm G ((x, 0), t) (0, 1)) =
        -logPair τ ρ T (x, t) (0, 1) (FreeGroup.mk (surfaceWord g))) :
    loopPrimitive τ ρ G x v = -2 * ∫ t in (0 : ℝ)..1,
      τ (T * (fderiv ℝ G ((x, 1), t) (0, 1) * Ring.inverse (G ((x, 1), t)))) := by
  let ν : 𝔸 →L[ℝ] ℝ := τ.comp (ContinuousLinearMap.mul ℝ 𝔸 T)
  have h1 := integral_logForm_sub hG hper ν
  have h2 := integral_fderiv_mul_sub hG hper ν
  have hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, logForm G ((x, s), t) ((v, 0), 0) =
      Ring.inverse (G ((x, s), t)) * T * G ((x, s), t) - T := fun s hs t ht => by
    rw [logForm, hv s hs t ht, mul_sub, ← mul_assoc, ← mul_assoc,
      Ring.inverse_mul_cancel _ (hG s hs t ht).2, one_mul]
  let C : (P × ℝ) × ℝ → 𝔸 := fun z => logForm G z (0, 1) * logForm G z ((0, 1), 0) -
    logForm G z ((0, 1), 0) * logForm G z (0, 1)
  have hC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ C ((x, s), t) :=
    fun s hs t ht => by
      have h := contDiffAt_logForm (hG s hs t ht).1 (hG s hs t ht).2
      exact ((h _).mul (h _)).sub ((h _).mul (h _))
  have hC' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun z => ν (C z)) ((x, s), t) := fun s hs t ht =>
    ν.contDiff.contDiffAt.comp _ (hC s hs t ht)
  have hD' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun z => ν (G z * C z * Ring.inverse (G z))) ((x, s), t) := fun s hs t ht =>
    ν.contDiff.contDiffAt.comp _ (((hG s hs t ht).1.mul (hC s hs t ht)).mul
      (ContDiffAt.ringInverse' (hG s hs t ht).1 (hG s hs t ht).2))
  have hA : ∀ s ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun t => ν (logForm G ((x, s), t) (0, 1))) volume 0 1 := fun s hs =>
    intervalIntegrable_of_contDiffAt fun t ht => ν.contDiff.contDiffAt.comp _
      (contDiffAt_logForm (hG s hs t ht).1 (hG s hs t ht).2 _)
  have hB : ∀ s ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun t =>
      ν (fderiv ℝ G ((x, s), t) (0, 1) * Ring.inverse (G ((x, s), t)))) volume 0 1 := fun s hs =>
    intervalIntegrable_of_contDiffAt (f := fun z => ν (fderiv ℝ G z (0, 1) * Ring.inverse (G z)))
      fun t ht => ν.contDiff.contDiffAt.comp _ ((contDiffAt_fderiv_apply (hG s hs t ht).1 _).mul
        (ContDiffAt.ringInverse' (hG s hs t ht).1 (hG s hs t ht).2))
  have e1 : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      logCubic τ G ((x, s), t) ((v, 0), 0) (0, 1) ((0, 1), 0) =
        (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          ν (G ((x, s), t) * C ((x, s), t) * Ring.inverse (G ((x, s), t)))) -
        ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ν (C ((x, s), t)) := by
    rw [← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le zero_le_one] at hs
      rw [← intervalIntegral.integral_sub (intervalIntegrable_of_contDiffAt (hD' s hs))
        (intervalIntegrable_of_contDiffAt (hC' s hs))]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      change _ = τ (T * (G ((x, s), t) * C ((x, s), t) * Ring.inverse (G ((x, s), t)))) -
        τ (T * C ((x, s), t))
      rw [logCubic, hl s hs t ht, cubicForm]
      simp only [C]
      generalize Ring.inverse (G ((x, s), t)) = K'
      generalize G ((x, s), t) = K, logForm G ((x, s), t) (0, 1) = b,
        logForm G ((x, s), t) ((0, 1), 0) = c
      have f1 : τ (K' * T * K * b * c) = τ (T * (K * (b * c) * K')) := by
        rw [mul_assoc, mul_assoc, mul_assoc, hτ]
        simp only [mul_assoc]
      have f2 : τ (b * (K' * T * K) * c) = τ (T * (K * (c * b) * K')) := by
        have h : b * (K' * T * K) * c = b * K' * (T * K * c) := by simp only [mul_assoc]
        rw [h, hτ]
        simp only [mul_assoc]
      have f3 : τ (b * T * c) = τ (T * (c * b)) := by
        rw [mul_assoc, hτ, mul_assoc]
      simp only [sub_mul, mul_sub, map_sub, f1, f2, f3]
      simp only [mul_assoc, sub_sub_eq_add_sub]
      ring
    · exact intervalIntegrable_of_contDiffAt (f := fun z : P × ℝ => ∫ t in (0 : ℝ)..1,
        ν (G (z, t) * C (z, t) * Ring.inverse (G (z, t)))) fun s hs =>
          contDiffAt_integral (hD' s hs)
    · exact intervalIntegrable_of_contDiffAt (f := fun z : P × ℝ => ∫ t in (0 : ℝ)..1,
        ν (C (z, t))) fun s hs => contDiffAt_integral (hC' s hs)
  have e2 : ∫ t in (0 : ℝ)..1, wordForm τ ρ (surfaceWord g) (x, t) (v, 0) (0, 1) =
      -((∫ t in (0 : ℝ)..1, ν (fderiv ℝ G ((x, 0), t) (0, 1) * Ring.inverse (G ((x, 0), t)))) +
        ∫ t in (0 : ℝ)..1, ν (logForm G ((x, 0), t) (0, 1))) := by
    rw [← intervalIntegral.integral_add, ← intervalIntegral.integral_neg]
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      have h := wordForm_surfaceWord_of_coboundary hτ
        (fun w => (hρ t ht w).differentiableAt (by simp)) (v := (v, 0)) (T := T) (fun w => by
          rw [variation, hv' t ht, sub_mul, mul_assoc, map_mul_map_inv, mul_one]) (0, 1)
      rw [h, ← neg_neg (logPair _ _ _ _ _ _), ← h0 t ht]
      rfl
    · exact hB 0 (by simp)
    · exact hA 0 (by simp)
  have e3 : ∫ t in (0 : ℝ)..1,
      τ (logForm (endLoop G) (x, t) (0, 1) * logForm (endLoop G) (x, t) (v, 0)) =
      (∫ t in (0 : ℝ)..1, ν (fderiv ℝ G ((x, 1), t) (0, 1) * Ring.inverse (G ((x, 1), t)))) -
        ∫ t in (0 : ℝ)..1, ν (logForm G ((x, 1), t) (0, 1)) := by
    rw [← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      have h := logForm_endLoop ((hG 1 (by simp) t ht).1.differentiableAt (by simp))
      rw [h, h, hl 1 (by simp) t ht]
      change τ (logForm G ((x, 1), t) (0, 1) * _) = τ (T * _) - τ (T * logForm G ((x, 1), t) (0, 1))
      have e : logForm G ((x, 1), t) (0, 1) * (Ring.inverse (G ((x, 1), t)) * T * G ((x, 1), t)) =
          Ring.inverse (G ((x, 1), t)) * (fderiv ℝ G ((x, 1), t) (0, 1) *
            Ring.inverse (G ((x, 1), t)) * T * G ((x, 1), t)) := by
        simp only [logForm, mul_assoc]
      rw [mul_sub, map_sub, hτ _ T, e, hτ, mul_assoc _ (G ((x, 1), t)),
        Ring.mul_inverse_cancel _ (hG 1 (by simp) t ht).2, mul_one, hτ _ T]
    · exact hB 1 (by simp)
    · exact hA 1 (by simp)
  have e4 : ∫ t in (0 : ℝ)..1, τ (T * (fderiv ℝ G ((x, 1), t) (0, 1) *
      Ring.inverse (G ((x, 1), t)))) =
      ∫ t in (0 : ℝ)..1, ν (fderiv ℝ G ((x, 1), t) (0, 1) * Ring.inverse (G ((x, 1), t))) := rfl
  rw [loopPrimitive, e1, e2, e3, e4]
  linarith

end FurtherTheory.Faithful
