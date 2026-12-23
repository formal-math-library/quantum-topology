/-
Potentials of elliptic flows deform to complex linear ones.
-/
import Canon.FloerApplications.TaubesIsomorphism.EndOperator
import Canon.Lemmas.EmbeddedContact.Flat.NormalForm
import Canon.Lemmas.FloerApplications.Taubes.LinearMonodromy
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Elliptic flows deform to complex linear ones

Let the linear flow `Φ` of period one on the plane keep the area, and let `Φ 1` have no real
eigenvectors.  Then `Φ t = V t ∘ exp (i θ t) ∘ (V 0)⁻¹` for a loop `V` of linear maps of determinant
one.  Such a loop deforms to a loop of rotations, and the flow deforms with it to a complex linear
one.

## Main result

* `FarFloer.Taubes.exists_isEllipticDeformation`
-/

open Complex Set
open scoped ContDiff RealInnerProductSpace ComplexConjugate

noncomputable section

namespace FarFloer.Taubes

/-- The potential of the flow `V t ∘ exp (i θ t) ∘ (V 0)⁻¹` for the linear maps
`V t z = a t z + b t z̄`, by the values and the derivatives of `a` and `b`. -/
private def loopPotential (θ : ℝ) (a b a' b' : ℂ) : ℂ →L[ℝ] ℂ :=
  (θ * (a * conj a + b * conj b) - I * (a' * conj a - b' * conj b)) • .id ℝ ℂ +
    (-2 * θ * a * b - I * (b' * a - a' * b)) • (conjCLE : ℂ →L[ℝ] ℂ)

variable {θ : ℝ} {a b a' b' : ℂ}

private theorem loopPotential_apply (w : ℂ) : loopPotential θ a b a' b' w =
    (θ * (a * conj a + b * conj b) - I * (a' * conj a - b' * conj b)) * w +
      (-2 * θ * a * b - I * (b' * a - a' * b)) * conj w := rfl

private theorem loopPotential_eq (h : a * conj a - b * conj b = 1) (z : ℂ) :
    loopPotential θ a b a' b' (a * z + b * conj z) =
      θ * (a * z - b * conj z) - I * (a' * z + b' * conj z) := by
  rw [loopPotential_apply, map_add, map_mul, map_mul, conj_conj]
  linear_combination (θ * (a * z - b * conj z) - I * (a' * z + b' * conj z)) * h

private theorem inner_loopPotential (h : (a' * conj a - b' * conj b).re = 0) (v w : ℂ) :
    ⟪loopPotential θ a b a' b' v, w⟫ = ⟪v, loopPotential θ a b a' b' w⟫ := by
  rw [loopPotential_apply, loopPotential_apply]
  generalize -2 * θ * a * b - I * (b' * a - a' * b) = q
  have h1 : (θ * (a * conj a + b * conj b) - I * (a' * conj a - b' * conj b)).im = 0 := by
    rw [sub_im, I_mul_im, h, mul_conj, mul_conj, ← ofReal_add, ← ofReal_mul, ofReal_im, sub_zero]
  obtain ⟨p, hp⟩ := conj_eq_iff_real.1 (conj_eq_iff_im.2 h1)
  rw [hp]
  simp [Complex.inner]
  ring

section Loop

variable {a b a' b' : ℝ → ℂ} (ha : ∀ t, HasDerivAt a (a' t) t) (hb : ∀ t, HasDerivAt b (b' t) t)
  (h : ∀ t, a t * conj (a t) - b t * conj (b t) = 1)
include ha hb h

/-- The maps keep the area, so their velocities have trace zero. -/
private theorem velocity_eq (t : ℝ) : a' t * conj (a t) + a t * conj (a' t) -
    (b' t * conj (b t) + b t * conj (b' t)) = 0 := by
  have h1 := ((ha t).mul (ha t).star).sub ((hb t).mul (hb t).star)
  exact h1.unique ((hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq (.of_forall h))

private theorem isNondegeneratePotential (hap : Function.Periodic a 1) (hbp : Function.Periodic b 1)
    (hθ : exp (θ * I) ≠ 1) :
    IsNondegeneratePotential fun t => loopPotential θ (a t) (b t) (a' t) (b' t) := by
  intro ξ hξ hp hξ'
  set η : ℝ → ℂ := fun t => conj (a t) * ξ t - b t * conj (ξ t)
  have h1 (t : ℝ) : ξ t = a t * η t + b t * conj (η t) := by
    simp only [η, map_sub, map_mul, conj_conj]
    linear_combination -ξ t * h t
  have h2 (t : ℝ) : HasDerivAt η (θ * I * η t) t := by
    refine (((ha t).star.mul (hξ t).hasDerivAt).sub
      ((hb t).mul (hξ t).hasDerivAt.star)).congr_deriv ?_
    have h2 := hξ' t
    rw [h1 t, loopPotential_eq (h t)] at h2
    have h3 : deriv ξ t = θ * I * (a t * η t - b t * conj (η t)) +
        (a' t * η t + b' t * conj (η t)) := by
      linear_combination -I * h2 + (deriv ξ t - a' t * η t - b' t * conj (η t)) * I_sq
    have h4 := velocity_eq ha hb h t
    show conj (a' t) * ξ t + conj (a t) * deriv ξ t -
      (b' t * conj (ξ t) + b t * conj (deriv ξ t)) = _
    rw [h3, h1 t]
    simp only [map_sub, map_add, map_mul, conj_conj, conj_ofReal, conj_I]
    linear_combination θ * I * η t * h t + η t * h4
  -- the solutions turn with constant speed
  have h3 (t : ℝ) : HasDerivAt (fun t : ℝ => exp (-(θ * I) * t) * η t) 0 t := by
    have h3 := (((hasDerivAt_id t).ofReal_comp.const_mul (-(θ * I))).cexp).mul (h2 t)
    refine h3.congr_deriv ?_
    simp
    ring
  have h4 (t : ℝ) : exp (-(θ * I) * t) * η t = η 0 := by
    have h4 := is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt) (fun t => (h3 t).deriv)
      t 0
    simpa using h4
  have h5 : η 1 = η 0 := by
    have h5 := hap 0
    have h6 := hbp 0
    have h7 := hp 0
    rw [zero_add] at h5 h6 h7
    simp only [η, h5, h6, h7]
  have h6 : η 0 = 0 := by
    have h6 := h4 1
    rw [ofReal_one, mul_one, h5] at h6
    by_contra h7
    have h8 : exp (-(θ * I)) = 1 := mul_right_cancel₀ h7 (h6.trans (one_mul _).symm)
    exact hθ (by rw [← inv_inj, ← exp_neg, h8, inv_one])
  funext t
  have h7 : η t = 0 := by
    have h7 := h4 t
    rwa [h6, mul_eq_zero, or_iff_right (exp_ne_zero _)] at h7
  rw [h1, h7]
  simp

end Loop

private theorem contDiff_loopPotential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b a' b' : E → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (ha' : ContDiff ℝ ∞ a')
    (hb' : ContDiff ℝ ∞ b') :
    ContDiff ℝ ∞ fun q => loopPotential θ (a q) (b q) (a' q) (b' q) := by
  have hca : ContDiff ℝ ∞ fun q => conj (a q) := conjCLE.contDiff.comp ha
  have hcb : ContDiff ℝ ∞ fun q => conj (b q) := conjCLE.contDiff.comp hb
  unfold loopPotential
  fun_prop

/-- **Loops of linear maps deform to loops of rotations**, and so do the potentials. -/
private theorem exists_isEllipticDeformation_loop {a b : ℝ → ℂ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hap : Function.Periodic a 1) (hbp : Function.Periodic b 1)
    (h : ∀ t, a t * conj (a t) - b t * conj (b t) = 1) (hθ : exp (θ * I) ≠ 1) :
    ∃ P, IsEllipticDeformation P
      fun t => loopPotential θ (a t) (b t) (deriv a t) (deriv b t) := by
  have h1 (t : ℝ) : ‖a t‖ ^ 2 - ‖b t‖ ^ 2 = 1 := by
    have h1 := h t
    rw [mul_conj', mul_conj'] at h1
    exact_mod_cast h1
  have h2 (t : ℝ) : 0 < ‖a t‖ ^ 2 := by nlinarith [h1 t, sq_nonneg ‖b t‖]
  set s : ℝ × ℝ → ℝ := fun q => (1 + (1 - q.1) ^ 2 * ‖b q.2‖ ^ 2) / ‖a q.2‖ ^ 2
  have hs (q : ℝ × ℝ) : 0 < s q := div_pos (by positivity) (h2 _)
  have hs' : ContDiff ℝ ∞ s := (contDiff_const.add (((contDiff_const.sub contDiff_fst).pow 2).mul
    ((hb.comp contDiff_snd).norm_sq ℝ))).div ((ha.comp contDiff_snd).norm_sq ℝ) fun q => (h2 _).ne'
  set A : ℝ × ℝ → ℂ := fun q => √(s q) * a q.2
  set B : ℝ × ℝ → ℂ := fun q => (1 - q.1 : ℝ) * b q.2
  have hA : ContDiff ℝ ∞ A := (ofRealCLM.contDiff.comp (hs'.sqrt fun q => (hs q).ne')).mul
    (ha.comp contDiff_snd)
  have hB : ContDiff ℝ ∞ B := (ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).mul
    (hb.comp contDiff_snd)
  have hd {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (r t : ℝ) :
      HasDerivAt (fun t => f (r, t)) (fderiv ℝ f (r, t) (0, 1)) t :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t r).prodMk (hasDerivAt_id t))
  have hp {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (r t : ℝ) (h : ∀ t, f (r, t + 1) = f (r, t)) :
      fderiv ℝ f (r, t + 1) (0, 1) = fderiv ℝ f (r, t) (0, 1) :=
    ((hd hf r (t + 1)).comp_add_const t 1).unique
      ((hd hf r t).congr_of_eventuallyEq (.of_forall h))
  have hAp (r t : ℝ) : A (r, t + 1) = A (r, t) := by simp only [A, s, hap t, hbp t]
  have hBp (r t : ℝ) : B (r, t + 1) = B (r, t) := by simp only [B, hbp t]
  have hAB (r t : ℝ) : A (r, t) * conj (A (r, t)) - B (r, t) * conj (B (r, t)) = 1 := by
    have h3 : √(s (r, t)) ^ 2 * ‖a t‖ ^ 2 - (1 - r) ^ 2 * ‖b t‖ ^ 2 = 1 := by
      rw [Real.sq_sqrt (hs _).le, div_mul_cancel₀ _ (h2 t).ne']
      ring
    have h4 := congrArg ofReal h3
    push_cast at h4
    rw [← mul_conj', ← mul_conj'] at h4
    simp only [A, B, map_mul, conj_ofReal]
    push_cast
    linear_combination h4
  have hP := contDiff_loopPotential (θ := θ) hA hB
    ((hA.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := ((0, 1) : ℝ × ℝ))))
    ((hB.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := ((0, 1) : ℝ × ℝ))))
  refine ⟨fun r t => loopPotential θ (A (r, t)) (B (r, t)) (fderiv ℝ A (r, t) (0, 1))
    (fderiv ℝ B (r, t) (0, 1)), funext fun t => ?_, hP.continuous, fun r _ =>
      ⟨hP.comp (contDiff_prodMk_right r), fun t => ?_, fun t => inner_loopPotential ?_,
        isNondegeneratePotential (hd hA r) (hd hB r) (hAB r) (hAp r) (hBp r) hθ⟩, fun t v => ?_⟩
  · have h3 : (fun t => A (0, t)) = a := funext fun t => by
      have h3 : s (0, t) = 1 := by
        rw [div_eq_one_iff_eq (h2 t).ne']
        linarith [h1 t]
      simp [A, h3]
    have h4 : (fun t => B (0, t)) = b := funext fun t => by simp [B]
    show loopPotential θ (A (0, t)) (B (0, t)) _ _ = _
    rw [← (hd hA 0 t).deriv, ← (hd hB 0 t).deriv, h3, h4, congrFun h3 t, congrFun h4 t]
  · simp only [hAp, hBp, hp hA r t (hAp r), hp hB r t (hBp r)]
  · have h3 := congrArg re (velocity_eq (hd hA r) (hd hB r) (hAB r) t)
    simp only [sub_re, add_re, mul_re, conj_re, conj_im, zero_re] at h3 ⊢
    linarith
  · have h3 (t : ℝ) : B (1, t) = 0 := by simp [B]
    have h4 : fderiv ℝ B (1, t) (0, 1) = 0 :=
      (hd hB 1 t).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq (.of_forall h3))
    simp only [loopPotential_apply, h3, h4]
    ring

theorem det_eq_planeDet (L : ℂ →L[ℝ] ℂ) : L.det = planeDet L := by
  rw [EmbeddedContact.Flat.det_eq_inner]
  simp [Complex.inner, planeDet]
  ring

/-- An area-preserving map without real eigenvectors has a trace between `-2` and `2`. -/
theorem abs_trace_lt_two {L : ℂ →L[ℝ] ℂ} (hd : L.det = 1)
    (h : ∀ (v : ℂ) (r : ℝ), v ≠ 0 → L v ≠ r • v) : |(L 1).re + (L I).im| < 2 := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (L 1).re + (L I).im := ⟨_, rfl⟩
  rw [← hτ]
  by_contra! h2
  have h3 : √(τ ^ 2 - 4) ^ 2 = τ ^ 2 - 4 := Real.sq_sqrt (by
    rw [← sq_abs]
    nlinarith)
  have h4 : ((τ + √(τ ^ 2 - 4)) / 2) ^ 2 - τ * ((τ + √(τ ^ 2 - 4)) / 2) + 1 = 0 := by
    linear_combination h3 / 4
  obtain ⟨v, hv, h5⟩ := EmbeddedContact.Flat.exists_eigenvector hd (hτ ▸ h4)
  exact h v _ hv (h5.trans real_smul.symm)

/-- **Elliptic flows deform to complex linear ones**: the potential of a periodic linear flow which
keeps the area deforms through nondegenerate potentials to a complex linear one, if the flow has no
real eigenvectors after one period. -/
theorem exists_isEllipticDeformation {Φ : ℝ → ℂ →L[ℝ] ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (h1 : ∀ t, Φ (t + 1) = (Φ t).comp (Φ 1)) (hdet : ∀ t, planeDet (Φ t) = 1)
    (hell : ∀ (v : ℂ) (r : ℝ), v ≠ 0 → Φ 1 v ≠ r • v) :
    ∃ P, IsEllipticDeformation P fun t => -(mulI.comp ((deriv Φ t).comp (Φ t).inverse)) := by
  have hΦd (t : ℝ) : (Φ t).det = 1 := (det_eq_planeDet _).trans (hdet t)
  obtain ⟨A, hA, θ, hθ⟩ :=
    EmbeddedContact.Flat.exists_rotation (hΦd 1) (abs_trace_lt_two (hΦd 1) hell)
  set e : ℝ → ℂ := fun t => exp (-(θ * I) * t)
  set V : ℝ → ℂ →L[ℝ] ℂ := fun t => (Φ t).comp (A.comp (e t • .id ℝ ℂ))
  set a : ℝ → ℂ := fun t => (V t 1 - I * V t I) / 2
  set b : ℝ → ℂ := fun t => (V t 1 + I * V t I) / 2
  have he : ContDiff ℝ ∞ e := (contDiff_const.mul ofRealCLM.contDiff).cexp
  have he1 (t : ℝ) : exp (θ * I) * e (t + 1) = e t := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  have hV (t : ℝ) (z : ℂ) : V t z = a t * z + b t * conj z := by
    rw [apply_eq_re_im]
    apply Complex.ext <;> simp [a, b] <;> ring
  have hVs : ContDiff ℝ ∞ V := hΦ.clm_comp (contDiff_const.clm_comp (he.smul contDiff_const))
  have hVp (t : ℝ) : V (t + 1) = V t := ContinuousLinearMap.ext fun z => by
    show Φ (t + 1) (A (e (t + 1) * z)) = Φ t (A (e t * z))
    rw [h1, ContinuousLinearMap.comp_apply, hθ, ← mul_assoc, he1]
  have hVd (t : ℝ) : planeDet (V t) = 1 := by
    have h3 (L L' : ℂ →L[ℝ] ℂ) : (L.comp L').det = L.det * L'.det := LinearMap.det_comp _ _
    have h4 : ‖e t‖ = 1 := by
      rw [norm_exp]
      simp
    rw [← det_eq_planeDet, h3, h3, hΦd, hA, one_mul, one_mul, EmbeddedContact.Flat.det_eq_inner]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    rw [mul_comm I, real_inner_self_eq_norm_sq, norm_mul, h4, norm_I, one_mul, one_pow]
  have hab (t : ℝ) : a t * conj (a t) - b t * conj (b t) = 1 := by
    have h3 := hVd t
    rw [planeDet] at h3
    rw [mul_conj, mul_conj, ← ofReal_sub, ← ofReal_one, ofReal_inj, normSq_apply, normSq_apply]
    simp [a, b]
    linarith
  have hc (c : ℂ) : ContDiff ℝ ∞ fun t => V t c := hVs.clm_apply contDiff_const
  have ha : ContDiff ℝ ∞ a := ((hc 1).sub (contDiff_const.mul (hc I))).div_const 2
  have hb : ContDiff ℝ ∞ b := ((hc 1).add (contDiff_const.mul (hc I))).div_const 2
  obtain ⟨P, hP⟩ := exists_isEllipticDeformation_loop ha hb (fun t => by simp only [a, hVp])
    (fun t => by simp only [b, hVp]) hab fun h3 => by
      have h4 := hθ 1
      rw [h3, one_mul] at h4
      refine hell _ 1 (fun h5 => ?_) (h4.trans (one_smul ℝ _).symm)
      rw [EmbeddedContact.Flat.det_eq_inner, h5] at hA
      simp at hA
  refine ⟨P, (congrArg (IsEllipticDeformation P) (funext fun t =>
    ContinuousLinearMap.ext fun w => ?_)).mp hP⟩
  obtain ⟨z, rfl⟩ : ∃ z, w = a t * z + b t * conj z := by
    refine ⟨conj (a t) * w - b t * conj w, ?_⟩
    rw [map_sub, map_mul, map_mul, conj_conj, conj_conj]
    linear_combination -w * hab t
  rw [loopPotential_eq (hab t)]
  -- the velocity of the flow
  have h3 : (Φ t).inverse (a t * z + b t * conj z) = A (e t * z) := by
    rw [← hV]
    exact (ContinuousLinearMap.IsInvertible.inverse_apply_eq
      ⟨(Φ t).toContinuousLinearEquivOfDetNeZero (by simp [hΦd]), by simp⟩).2 rfl
  have h4 : deriv Φ t (A (e t * z)) = deriv a t * z + deriv b t * conj z +
      θ * I * (a t * z - b t * conj z) := by
    have h4 := (((ha.differentiable (by simp) t).hasDerivAt.mul_const z).add
      ((hb.differentiable (by simp) t).hasDerivAt.mul_const (conj z)))
    have h5 : HasDerivAt e (-(θ * I) * e t) t :=
      (((hasDerivAt_id t).ofReal_comp.const_mul (-(θ * I))).cexp).congr_deriv (by simp [e]; ring)
    have h6 := (hΦ.differentiable (by simp) t).hasDerivAt.clm_apply
      (A.hasFDerivAt.comp_hasDerivAt t (h5.mul_const z))
    have h7 : deriv a t * z + deriv b t * conj z =
        deriv Φ t (A (e t * z)) + Φ t (A (-(θ * I) * e t * z)) :=
      h4.unique (h6.congr_of_eventuallyEq (.of_forall fun t => (hV t z).symm))
    have h8 : Φ t (A (-(θ * I) * e t * z)) = -V t (θ * I * z) := by
      show _ = -Φ t (A (e t * (θ * I * z)))
      rw [← map_neg, ← map_neg]
      congr 2
      ring
    rw [hV, show conj (θ * I * z) = -(θ * I * conj z) by simp] at h8
    linear_combination -h7 - h8
  show _ = -(I * deriv Φ t ((Φ t).inverse (a t * z + b t * conj z)))
  rw [h3, h4]
  linear_combination θ * (a t * z - b t * conj z) * I_sq

end FarFloer.Taubes
