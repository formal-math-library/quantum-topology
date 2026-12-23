/-
The logarithmic derivative of a family of invertible elements of a Banach algebra.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.ParametricIntegral
import Canon.Lemmas.FurtherTheory.Faithful.Locus.WordForm

/-!
# Logarithmic derivatives of families of loops

The logarithmic derivative `G⁻¹ dG` of a family of invertible elements of a Banach algebra satisfies
the Maurer-Cartan equation, and its cubic form for a trace is closed.  For a family of loops with a
further parameter the integral of the cubic form has as exterior derivative the difference of the
integrals at the ends.

## Main definitions and results

* `FurtherTheory.Faithful.logForm`: the logarithmic derivative.
* `FurtherTheory.Faithful.cyclic_fderiv_logCubic`: the cubic form is closed.
* `FurtherTheory.Faithful.fderiv_logCubic_sub`: transgression.
* `FurtherTheory.Faithful.fderiv_logForm_mul_sub`: the pairing of the logarithmic derivatives with
  those along the loops.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- An isomorphism of rings commutes with the inverse. -/
theorem map_ringInverse {F A B : Type*} [Ring A] [Ring B] [EquivLike F A B] [RingEquivClass F A B]
    (φ : F) (a : A) : φ (Ring.inverse a) = Ring.inverse (φ a) := by
  by_cases ha : IsUnit a
  · have h' : φ a * φ (Ring.inverse a) = 1 := by
      rw [← map_mul, Ring.mul_inverse_cancel _ ha, map_one]
    exact (left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (ha.map φ)) h').symm
  · rw [Ring.inverse_non_unit _ ha, map_zero, Ring.inverse_non_unit]
    exact fun h => ha ((isUnit_map_iff φ a).1 h)

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [HasSummableGeomSeries 𝔸]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The logarithmic derivative `G⁻¹ ∂ᵥ G` of a family `G` of elements of an algebra. -/
def logForm (G : E → 𝔸) (x v : E) : 𝔸 := Ring.inverse (G x) * fderiv ℝ G x v

variable {G : E → 𝔸} {x : E}

/-- The derivative of the inverses. -/
theorem fderiv_ringInverse (hG : DifferentiableAt ℝ G x) (hu : IsUnit (G x)) (v : E) :
    fderiv ℝ (fun y => Ring.inverse (G y)) x v = -(logForm G x v * Ring.inverse (G x)) := by
  obtain ⟨a, ha⟩ := hu
  have h := (ha ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) a : HasFDerivAt _ _ (G x)).comp x hG.hasFDerivAt
  have h' : fderiv ℝ (fun y => Ring.inverse (G y)) x = _ := h.fderiv
  rw [h', logForm, ← ha, Ring.inverse_unit]
  simp

/-- The inverses are smooth. -/
theorem ContDiffAt.ringInverse' {n : WithTop ℕ∞} (hG : ContDiffAt ℝ n G x) (hu : IsUnit (G x)) :
    ContDiffAt ℝ n (fun y => Ring.inverse (G y)) x := by
  obtain ⟨a, ha⟩ := hu
  exact (ha ▸ contDiffAt_ringInverse ℝ a : ContDiffAt ℝ n Ring.inverse (G x)).comp x hG

/-- The logarithmic derivative is smooth. -/
theorem contDiffAt_logForm (hG : ContDiffAt ℝ ∞ G x) (hu : IsUnit (G x)) (v : E) :
    ContDiffAt ℝ ∞ (fun y => logForm G y v) x :=
  (ContDiffAt.ringInverse' hG hu).mul ((hG.fderiv_right (by simp)).clm_apply contDiffAt_const)

/-- The Maurer-Cartan equation of the logarithmic derivative. -/
theorem fderiv_logForm_sub (hG : ContDiffAt ℝ ∞ G x) (hu : IsUnit (G x)) (u v : E) :
    fderiv ℝ (fun y => logForm G y v) x u - fderiv ℝ (fun y => logForm G y u) x v =
      logForm G x v * logForm G x u - logForm G x u * logForm G x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hi := (ContDiffAt.ringInverse' hG hu).differentiableAt (by simp)
  have key : ∀ u v, fderiv ℝ (fun y => logForm G y v) x u =
      Ring.inverse (G x) * fderiv ℝ (fderiv ℝ G) x u v - logForm G x u * logForm G x v := by
    intro u v
    have h : fderiv ℝ (fun y => logForm G y v) x u =
        Ring.inverse (G x) * fderiv ℝ (fun y => fderiv ℝ G y v) x u +
          fderiv ℝ (fun y => Ring.inverse (G y)) x u * fderiv ℝ G x v := by
      simp only [logForm]
      rw [fderiv_fun_mul' hi (hd.clm_apply (differentiableAt_const v))]
      simp
    rw [h, fderiv_ringInverse (hG.differentiableAt (by simp)) hu,
      fderiv_clm_apply hd (differentiableAt_const v)]
    simp [logForm, mul_assoc, sub_eq_add_neg]
  rw [key, key, (hG.isSymmSndFDerivAt
    (minSmoothness_of_isRCLikeNormedField.trans_le (WithTop.coe_le_coe.2 le_top))).eq u v]
  abel

section CubicForm

variable {τ : 𝔸 →L[ℝ] ℝ} (hτ : ∀ a b, τ (a * b) = τ (b * a))

/-- The cubic form of the logarithmic derivatives of a family along three vectors. -/
def logCubic (τ : 𝔸 →L[ℝ] ℝ) (G : E → 𝔸) (x a b c : E) : ℝ :=
  cubicForm τ (logForm G x a) (logForm G x b) (logForm G x c)

theorem contDiffAt_logCubic (hG : ContDiffAt ℝ ∞ G x) (hu : IsUnit (G x)) (a b c : E) :
    ContDiffAt ℝ ∞ (fun y => logCubic τ G y a b c) x := by
  have h := contDiffAt_logForm hG hu
  exact (τ.contDiff.contDiffAt.comp x (((h a).mul (h b)).mul (h c))).sub
    (τ.contDiff.contDiffAt.comp x (((h b).mul (h a)).mul (h c)))

theorem fderiv_logCubic (hG : ContDiffAt ℝ ∞ G x) (hu : IsUnit (G x)) (a b c d : E) :
    fderiv ℝ (fun y => logCubic τ G y b c d) x a =
      cubicForm τ (fderiv ℝ (fun y => logForm G y b) x a) (logForm G x c) (logForm G x d) +
      cubicForm τ (logForm G x b) (fderiv ℝ (fun y => logForm G y c) x a) (logForm G x d) +
      cubicForm τ (logForm G x b) (logForm G x c) (fderiv ℝ (fun y => logForm G y d) x a) := by
  have h := fun a => ((contDiffAt_logForm hG hu a).differentiableAt (by simp)).hasFDerivAt
  have h1 := fun b c => τ.hasFDerivAt.comp x (((h b).mul' (h c)).mul' (h d))
  refine (congrArg (fun L : E →L[ℝ] ℝ => L a) ((h1 b c).sub (h1 c b)).fderiv).trans ?_
  simp [cubicForm, mul_assoc]
  ring

include hτ in
/-- The cubic form of the logarithmic derivative is closed. -/
theorem cyclic_fderiv_logCubic (hG : ContDiffAt ℝ ∞ G x) (hu : IsUnit (G x)) (a b c d : E) :
    fderiv ℝ (fun y => logCubic τ G y b c d) x a - fderiv ℝ (fun y => logCubic τ G y a c d) x b +
      fderiv ℝ (fun y => logCubic τ G y a b d) x c -
        fderiv ℝ (fun y => logCubic τ G y a b c) x d = 0 := by
  have hm := fun u v => eq_add_of_sub_eq (fderiv_logForm_sub hG hu u v)
  simp only [fderiv_logCubic hG hu]
  have h3 : ∀ p q r, τ (p * q * r) = τ (r * p * q) := fun p q r => by rw [hτ, mul_assoc]
  rw [hm a b, hm a c, hm a d, hm b c, hm b d, hm c d]
  generalize logForm G x a = A, logForm G x b = B, logForm G x c = C, logForm G x d = D
  generalize fderiv ℝ (fun y => logForm G y a) x d = F, fderiv ℝ (fun y => logForm G y b) x d = F'
  have h4 : ∀ p q r, τ (p * q * D * r) = τ (r * p * q * D) := fun p q r => by
    rw [hτ, mul_assoc, mul_assoc, mul_assoc]
  simp only [cubicForm, add_mul, mul_add, sub_mul, mul_sub, map_add, map_sub, ← mul_assoc]
  simp only [h4]
  linear_combination h3 B C F - h3 C B F - h3 A C F' + h3 C A F' + h3 F' C A - h3 F C B

end CubicForm

section Transgression

variable {𝔸 P : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [HasSummableGeomSeries 𝔸]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {τ : 𝔸 →L[ℝ] ℝ} (hτ : ∀ a b, τ (a * b) = τ (b * a))

omit [HasSummableGeomSeries 𝔸] in
/-- The logarithmic derivative of a family along the first factor of the parameters. -/
theorem logForm_left {G : P × ℝ → 𝔸} {p : P} {t : ℝ} (hG : DifferentiableAt ℝ G (p, t)) (v : P) :
    logForm G (p, t) (v, 0) = logForm (fun q => G (q, t)) p v := by
  rw [logForm, logForm, fderiv_left hG]

omit [HasSummableGeomSeries 𝔸] in
/-- The logarithmic derivatives of a periodic family are periodic. -/
theorem logForm_periodic {G : P × ℝ → 𝔸} {p : P} (h1 : DifferentiableAt ℝ G (p, 1))
    (h0 : DifferentiableAt ℝ G (p, 0)) (h : ∀ᶠ q in 𝓝 p, G (q, 1) = G (q, 0)) (v : P) :
    logForm G (p, 1) (v, 0) = logForm G (p, 0) (v, 0) := by
  rw [logForm_left h1, logForm_left h0, logForm, logForm, h.self_of_nhds,
    Filter.EventuallyEq.fderiv_eq h]

include hτ in
/-- **Transgression**: the exterior derivative of the integral over a square of the cubic form of a
family of loops with a parameter. -/
theorem fderiv_logCubic_sub {G : (P × ℝ) × ℝ → 𝔸} {p : P}
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ G ((p, s), t) ∧ IsUnit (G ((p, s), t)))
    (hper : ∀ᶠ q in 𝓝 p, ∀ s, G ((q, s), 1) = G ((q, s), 0)) (v w : P) :
    fderiv ℝ (fun p => ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        logCubic τ G ((p, s), t) ((w, 0), 0) (0, 1) ((0, 1), 0)) p v -
      fderiv ℝ (fun p => ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        logCubic τ G ((p, s), t) ((v, 0), 0) (0, 1) ((0, 1), 0)) p w =
      (∫ t in (0 : ℝ)..1, logCubic τ G ((p, 1), t) ((v, 0), 0) ((w, 0), 0) (0, 1)) -
        ∫ t in (0 : ℝ)..1, logCubic τ G ((p, 0), t) ((v, 0), 0) ((w, 0), 0) (0, 1) := by
  have hc := fun a b c s hs t ht =>
    contDiffAt_logCubic (τ := τ) (hG s hs t ht).1 (hG s hs t ht).2 a b c
  refine fderiv_integral_integral_sub (hc _ _ _) (hc _ _ _) (hc _ _ _)
    (hc ((v, 0), 0) ((w, 0), 0) ((0, 1), 0)) (fun s hs => ?_) fun s hs t ht => ?_
  · have hd := fun t ht => (hG s hs t ht).1.differentiableAt (by simp)
    have h : ∀ᶠ z : P × ℝ in 𝓝 (p, s), G (z, 1) = G (z, 0) :=
      (continuous_fst.tendsto (p, s)).eventually (hper.mono fun q hq => hq)
        |>.mono fun z hz => hz z.2
    have e := logForm_periodic (hd 1 (by simp)) (hd 0 (by simp)) h
    simp only [logCubic, e]
  · have := cyclic_fderiv_logCubic hτ (hG s hs t ht).1 (hG s hs t ht).2 ((v, 0), 0) ((w, 0), 0)
      (0, 1) ((0, 1), 0)
    linarith

include hτ in
/-- The exterior derivative of the pairing of the logarithmic derivatives of a family of loops with
those along the loops. -/
theorem fderiv_logForm_mul_sub {G : P × ℝ → 𝔸} {p : P}
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ G (p, t) ∧ IsUnit (G (p, t)))
    (hper : ∀ᶠ q in 𝓝 p, G (q, 1) = G (q, 0)) (v w : P) :
    fderiv ℝ (fun p => ∫ t in (0 : ℝ)..1,
        τ (logForm G (p, t) (0, 1) * logForm G (p, t) (w, 0))) p v -
      fderiv ℝ (fun p => ∫ t in (0 : ℝ)..1,
        τ (logForm G (p, t) (0, 1) * logForm G (p, t) (v, 0))) p w =
      (∫ t in (0 : ℝ)..1, logCubic τ G (p, t) (v, 0) (w, 0) (0, 1)) -
        2 * ∫ t in (0 : ℝ)..1, τ (logForm G (p, t) (v, 0) *
          fderiv ℝ (fun z => logForm G z (w, 0)) (p, t) (0, 1)) := by
  have hA := fun a t ht => contDiffAt_logForm (hG t ht).1 (hG t ht).2 a
  have hm : ∀ a b, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞
      (fun z => τ (logForm G z a * logForm G z b)) (p, t) := fun a b t ht =>
    τ.contDiff.contDiffAt.comp (p, t) ((hA a t ht).mul (hA b t ht))
  have hd := fun a t ht => (hA a t ht).differentiableAt (by simp)
  have h1 : ∀ v w : P, fderiv ℝ (fun p => ∫ t in (0 : ℝ)..1,
      τ (logForm G (p, t) (0, 1) * logForm G (p, t) (w, 0))) p v = ∫ t in (0 : ℝ)..1,
        fderiv ℝ (fun z => τ (logForm G z (0, 1) * logForm G z (w, 0))) (p, t) (v, 0) := fun v w =>
    fderiv_integral (fun t ht => (hm _ _ t ht).of_le (by simp)) v
  have h2 := integral_fderiv_snd (f := fun z => τ (logForm G z (v, 0) * logForm G z (w, 0)))
    (p := p) fun t ht => (hm _ _ t ht).of_le (by simp)
  have hp := logForm_periodic ((hG 1 (by simp)).1.differentiableAt (by simp))
    ((hG 0 (by simp)).1.differentiableAt (by simp)) hper
  rw [hp, hp, sub_self] at h2
  have hf : ∀ (a b c : P × ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      fderiv ℝ (fun z => τ (logForm G z a * logForm G z b)) (p, t) c =
        τ (fderiv ℝ (fun z => logForm G z a) (p, t) c * logForm G (p, t) b) +
          τ (logForm G (p, t) a * fderiv ℝ (fun z => logForm G z b) (p, t) c) := by
    intro a b c t ht
    refine (congrArg (fun L : P × ℝ →L[ℝ] ℝ => L c) (τ.hasFDerivAt.comp (p, t)
      ((hd a t ht).hasFDerivAt.mul' (hd b t ht).hasFDerivAt)).fderiv).trans ?_
    simp [add_comm]
  have hI := fun a b c => intervalIntegrable_of_contDiffAt fun t ht =>
    contDiffAt_fderiv_apply (hm a b t ht) c
  have hX := intervalIntegrable_of_contDiffAt fun t ht =>
    contDiffAt_logCubic (τ := τ) (hG t ht).1 (hG t ht).2 (v, 0) (w, 0) (0, 1)
  have hS : IntervalIntegrable (fun t => τ (logForm G (p, t) (v, 0) *
      fderiv ℝ (fun z => logForm G z (w, 0)) (p, t) (0, 1))) volume 0 1 :=
    intervalIntegrable_of_contDiffAt fun t ht => τ.contDiff.contDiffAt.comp (p, t)
      ((hA (v, 0) t ht).mul (contDiffAt_fderiv_apply (hA (w, 0) t ht) (0, 1)))
  have h3 : ∀ p q r, τ (p * q * r) = τ (r * p * q) := fun p q r => by rw [hτ, mul_assoc]
  have key : ∫ t in (0 : ℝ)..1, (fderiv ℝ (fun z => τ (logForm G z (0, 1) * logForm G z (w, 0)))
        (p, t) (v, 0) - fderiv ℝ (fun z => τ (logForm G z (0, 1) * logForm G z (v, 0))) (p, t)
          (w, 0)) =
      ∫ t in (0 : ℝ)..1, (logCubic τ G (p, t) (v, 0) (w, 0) (0, 1) +
        fderiv ℝ (fun z => τ (logForm G z (v, 0) * logForm G z (w, 0))) (p, t) (0, 1) -
          2 * τ (logForm G (p, t) (v, 0) *
            fderiv ℝ (fun z => logForm G z (w, 0)) (p, t) (0, 1))) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hM := fun u v => eq_add_of_sub_eq (fderiv_logForm_sub (hG t ht).1 (hG t ht).2 u v)
    simp only [hf _ _ _ t ht, hM (v, 0) (0, 1), hM (w, 0) (0, 1), hM (v, 0) (w, 0), logCubic,
      cubicForm, mul_add, add_mul, sub_mul, mul_sub, map_add, map_sub, ← mul_assoc]
    generalize logForm G (p, t) (v, 0) = A, logForm G (p, t) (w, 0) = B, logForm G (p, t) (0, 1) = C
    linear_combination h3 B C A - h3 A C B -
      hτ (fderiv ℝ (fun z => logForm G z (w, 0)) (p, t) (0, 1)) A
  rw [intervalIntegral.integral_sub (hI _ _ _) (hI _ _ _), intervalIntegral.integral_sub
    (hX.add (hI _ _ _)) (hS.const_mul _), intervalIntegral.integral_add hX (hI _ _ _), h2, add_zero,
    intervalIntegral.integral_const_mul, ← h1, ← h1] at key
  exact key

end Transgression

end FurtherTheory.Faithful
