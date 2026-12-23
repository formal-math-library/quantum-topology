/-
Changes of frame that depend on the angle alone carry one end to another.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Invertible
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.MultiplierEquiv
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.TameEnds

/-!
# Ends and changes of frame

A change of frame `H θ` that depends on the angle alone, and is real at the two ends of the interval
of angles, carries the translation invariant operator with the term `T` to that with the term
`H⁻¹ (i H' + T H)`.

## Main definitions

* `ScaledHalfPlane.conjTerm H T`: the second term.

## Main results

* `ScaledHalfPlane.IsInvertibleEnd.conj`: the end with the second term is invertible.
* `ScaledHalfPlane.endIndex_conjTerm`: its index is the same if `H` is real everywhere.
-/

open MeasureTheory Set
open scoped ContDiff
open KnotContact (upperHalf)
open FloerAnalysis (CR.realSubspace GLUA.IsBoundedField)

noncomputable section

namespace ScaledHalfPlane

/-- The angle of a point of the half plane, as a function that is smooth off the origin. -/
def angle (z : ℂ) : ℝ :=
  Real.pi / 2 + (Complex.log (-Complex.I * z)).im

theorem angle_eq {z : ℂ} (hz : z ∈ upperHalf \ {0}) : angle z = z.arg := by
  have h := arg_stripPoint (stripInv_mem hz.1)
  rw [stripPoint_stripInv hz.2] at h
  rw [h, angle, stripInv]
  field_simp
  ring

theorem hasFDerivAt_angle {z : ℂ} (hz : z ∈ upperHalf \ {0}) :
    HasFDerivAt angle (Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ z⁻¹)) z := by
  have h1 : -Complex.I * z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    rcases (show 0 ≤ z.im from hz.1).eq_or_lt with h | h
    · exact .inr (by simpa using fun h' => hz.2 (Complex.ext h' h.symm))
    · exact .inl (by simpa using h)
  have h2 := ((hasDerivAt_id z).const_mul (-Complex.I)).clog h1
  refine ((Complex.imCLM.hasFDerivAt.comp z (h2.hasFDerivAt.restrictScalars ℝ)).const_add
    (Real.pi / 2)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have h3 : -Complex.I * 1 / (-Complex.I * z) = z⁻¹ := by
    rw [mul_one, div_mul_cancel_left₀ (neg_ne_zero.2 Complex.I_ne_zero)]
  change (v * (-Complex.I * 1 / (-Complex.I * z))).im = (z⁻¹ * v).im
  rw [h3, mul_comm]

theorem contDiffAt_angle {z : ℂ} (hz : z ∈ upperHalf \ {0}) : ContDiffAt ℝ ∞ angle z := by
  have h : angle = fun z => Real.pi * (1 - (stripInv z).1) := funext fun z => by
    rw [angle, stripInv]
    field_simp
    ring
  rw [h]
  exact contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_stripInv hz).fst)

variable {d : ℕ} {T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {A : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

/-- The derivative of a family of linear maps that depends on the angle alone. -/
theorem fderivWithin_comp_angle (hA : ContDiff ℝ ∞ A) {z : ℂ} (hz : z ∈ upperHalf \ {0}) (v : ℂ) :
    fderivWithin ℝ (fun z => A (angle z)) upperHalf z v = (z⁻¹ * v).im • deriv A z.arg := by
  have h := ((hA.differentiable (by simp) (angle z)).hasFDerivAt.comp z
    (hasFDerivAt_angle hz)).hasFDerivWithinAt (s := upperHalf)
  rw [angle_eq hz] at h
  rw [show fderivWithin ℝ (fun z => A (angle z)) upperHalf z = _ from
    h.fderivWithin (uniqueDiffOn_upperHalf z hz.1)]
  exact fderiv_eq_smul_deriv _

/-- A family of linear maps that depends on the angle alone is a multiplier. -/
theorem exists_isMultiplier_angle (hA : ContDiff ℝ ∞ A)
    (h0 : ∀ a ∈ CR.realSubspace d, A 0 a ∈ CR.realSubspace d)
    (hπ : ∀ a ∈ CR.realSubspace d, A Real.pi a ∈ CR.realSubspace d) :
    ∃ c, IsMultiplier {0} (fun _ => 1) (realBoundary d) {0} (fun _ => 1) (realBoundary d) c
      fun z => A (angle z) := by
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi)
    hA.continuous.continuousOn
  obtain ⟨b', hb'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi)
    (hA.continuous_deriv (by simp)).continuousOn
  have hs {z : ℂ} (hz : z ∈ upperHalf \ (({0} ∪ {0} : Finset ℂ) : Set ℂ)) :
      z ∈ upperHalf \ {0} := by simpa using hz
  have hX {z : ℂ} (hz : z ∈ upperHalf \ (({0} : Finset ℂ) : Set ℂ)) : z ∈ upperHalf \ {0} := by
    simpa using hz
  have hm : ContDiffOn ℝ ∞ (fun z => A (angle z)) (upperHalf \ (({0} : Finset ℂ) : Set ℂ)) :=
    fun z hz => (hA.contDiffAt.comp z (contDiffAt_angle (hX hz))).contDiffWithinAt
  have hn {z : ℂ} (hz : z ∈ upperHalf \ (({0} ∪ {0} : Finset ℂ) : Set ℂ)) :
      z ∈ upperHalf \ {0} := by simpa using hz
  refine ⟨max 1 (max b b'), le_max_left _ _, hm, fun s hs a ha => ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz => .inr ⟨le_mul_of_one_le_left (scale_nonneg _ _) (le_max_left _ _),
      le_mul_of_one_le_left (scale_nonneg _ _) (le_max_left _ _)⟩⟩
  · have hs0 : s ≠ 0 := by simpa using hs
    rw [angle_eq (z := s) ⟨by simp [upperHalf], by simpa using hs⟩]
    rcases hs0.lt_or_gt with h | h
    · rw [Complex.arg_ofReal_of_neg h]
      exact hπ a ha
    · rw [Complex.arg_ofReal_of_nonneg h.le]
      exact h0 a ha
  · rw [one_mul, mul_one, angle_eq (hn hz)]
    exact (hb _ (arg_mem_Icc hz.1)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h0 := norm_pos_iff.2 (hn hz).2
    have h1 := hb' z.arg (arg_mem_Icc hz.1)
    rw [one_mul, mul_one, scale_singleton, sub_zero, ← le_div_iff₀' h0]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [fderivWithin_comp_angle hA (hn hz), norm_smul]
    calc ‖(z⁻¹ * v).im‖ * ‖deriv A z.arg‖ ≤ ‖z⁻¹ * v‖ * max 1 (max b b') :=
          mul_le_mul (Complex.abs_im_le_norm _)
            (h1.trans ((le_max_right _ _).trans (le_max_right _ _))) (norm_nonneg _) (norm_nonneg _)
      _ = max 1 (max b b') / ‖z‖ * ‖v‖ := by
          rw [norm_mul, norm_inv]
          ring

section Frame

variable {H : ℝ → (Fin d → ℂ) →L[ℂ] Fin d → ℂ}

/-- The term of an end in another frame. -/
def conjTerm (H : ℝ → (Fin d → ℂ) →L[ℂ] Fin d → ℂ) (T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (θ : ℝ) :
    (Fin d → ℂ) →L[ℝ] Fin d → ℂ :=
  ((H θ).inverse.restrictScalars ℝ).comp
    (Complex.I • (deriv H θ).restrictScalars ℝ + (T θ).comp ((H θ).restrictScalars ℝ))

theorem contDiff_restrictScalars (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ fun θ => (H θ).restrictScalars ℝ :=
  (ContinuousLinearMap.restrictScalarsL ℂ (Fin d → ℂ) (Fin d → ℂ) ℝ ℝ).contDiff.comp hH

theorem contDiff_inverse (hH : ContDiff ℝ ∞ H) (hb : ∀ θ, Function.Bijective (H θ)) :
    ContDiff ℝ ∞ fun θ => (H θ).inverse := by
  refine contDiff_iff_contDiffAt.2 fun θ => ContDiffAt.comp (g := ContinuousLinearMap.inverse) θ ?_
    hH.contDiffAt
  exact (KnotContact.isInvertible_of_bijective (hb θ)).contDiffAt_map_inverse.restrict_scalars ℝ

/-- A vector that a real complex linear injection carries to a real vector has no imaginary part. -/
private theorem real_of_apply {A : (Fin d → ℂ) →L[ℂ] Fin d → ℂ} (hA : Function.Injective A)
    (h : ∀ a ∈ CR.realSubspace d, A a ∈ CR.realSubspace d) {b : Fin d → ℂ}
    (hb : A b ∈ CR.realSubspace d) : b ∈ CR.realSubspace d := by
  let b₁ : Fin d → ℂ := fun k => (b k).re
  let b₂ : Fin d → ℂ := fun k => (b k).im
  have h1 : b = b₁ + Complex.I • b₂ := funext fun k => by
    simp [b₁, b₂, mul_comm Complex.I]
  have h2 := h b₁ fun k => Complex.ofReal_im _
  have h3 := h b₂ fun k => Complex.ofReal_im _
  rw [h1, map_add, map_smul] at hb
  have h4 : A b₂ = 0 := funext fun k => Complex.ext (by
    have h5 : (A b₁ k + Complex.I * A b₂ k).im = 0 := hb k
    rwa [Complex.add_im, Complex.I_mul_im, show (A b₁ k).im = 0 from h2 k, zero_add] at h5) (h3 k)
  have h5 := congrFun (hA (h4.trans (map_zero A).symm))
  exact fun k => Complex.ofReal_eq_zero.1 (h5 k)

/-- **Changes of frame of ends.** -/
theorem IsInvertibleEnd.conj (hT : IsInvertibleEnd T)
    (hH : ContDiff ℝ ∞ H) (hb : ∀ θ, Function.Bijective (H θ))
    (h0 : ∀ a ∈ CR.realSubspace d, H 0 a ∈ CR.realSubspace d)
    (hπ : ∀ a ∈ CR.realSubspace d, H Real.pi a ∈ CR.realSubspace d) :
    IsInvertibleEnd (conjTerm H T) := by
  have hi θ := KnotContact.isInvertible_of_bijective (hb θ)
  have hH' := contDiff_inverse hH hb
  have hA := contDiff_restrictScalars hH
  have hA' := contDiff_restrictScalars hH'
  have hd θ : deriv (fun θ => (H θ).restrictScalars ℝ) θ = (deriv H θ).restrictScalars ℝ :=
    (HasFDerivAt.comp_hasDerivAt θ
      (ContinuousLinearMap.restrictScalarsL ℂ (Fin d → ℂ) (Fin d → ℂ) ℝ ℝ).hasFDerivAt
      (hH.differentiable (by simp) θ).hasDerivAt).deriv
  have hreal {θ : ℝ} (h : ∀ a ∈ CR.realSubspace d, H θ a ∈ CR.realSubspace d) :
      ∀ a ∈ CR.realSubspace d, (H θ).inverse a ∈ CR.realSubspace d := fun a ha =>
    real_of_apply (hb θ).injective h (by rwa [(hi θ).self_apply_inverse])
  have hX : IsMarking {(0 : ℂ)} := isMarking_singleton le_rfl
  obtain ⟨c, hm⟩ := exists_isMultiplier_angle hA h0 hπ
  obtain ⟨c', hm'⟩ := exists_isMultiplier_angle hA' (hreal h0) (hreal hπ)
  obtain ⟨M, N, -, -, h⟩ := exists_multiplierEquiv hX isWeight_one hm hm' fun z hz =>
    ⟨ContinuousLinearMap.ext fun v => (hi _).inverse_apply_self v,
      ContinuousLinearMap.ext fun v => (hi _).self_apply_inverse v⟩
  have hd' : Continuous fun θ => (deriv H θ).restrictScalars ℝ :=
    funext hd ▸ hA.continuous_deriv (by simp)
  have hc : ContinuousOn (conjTerm H T) (Icc 0 Real.pi) :=
    hA'.continuous.continuousOn.clm_comp ((hd'.continuousOn.const_smul Complex.I).add
      (hT.1.clm_comp hA.continuous.continuousOn))
  have hbd {S : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} (hS : ContinuousOn S (Icc 0 Real.pi)) :
      GLUA.IsBoundedField (area {0} fun _ => 1) (symbol {0} (endTerm S)) := by
    have h1 := (hasLimits_endTerm (a := 0) hS le_rfl).isTerm hX
    simp only [sub_zero] at h1
    exact h1.isBoundedField _
  have key := h _ _ (hbd hc) (hbd hT.1) fun z hz v => ⟨map_smul (H (angle z)) _ _, ?_⟩
  · refine ⟨hc, ?_⟩
    have h1 : N ∘ operator {0} (fun _ => 1) (realBoundary d) (endTerm (conjTerm H T)) =
        operator {0} (fun _ => 1) (realBoundary d) (endTerm T) ∘ M := funext fun ξ => (key ξ).symm
    exact N.bijective.of_comp_iff' _ |>.1 (h1 ▸ hT.2.comp M.bijective)
  · have hz' : z ∈ upperHalf \ {0} := by simpa using hz
    have h1 : ((starRingEnd ℂ) z)⁻¹ * Complex.I =
        ((z⁻¹ * 1).im : ℂ) + Complex.I * ((z⁻¹ * Complex.I).im : ℂ) := by
      have h2 := (Complex.normSq_pos.2 hz'.2).ne'
      refine Complex.ext ?_ ?_ <;> simp [Complex.inv_re, Complex.inv_im, neg_div]
    rw [fderivWithin_comp_angle hA hz', fderivWithin_comp_angle hA hz', angle_eq hz', hd]
    change (z⁻¹ * 1).im • deriv H z.arg v + Complex.I • (z⁻¹ * Complex.I).im • deriv H z.arg v +
      ((starRingEnd ℂ) z)⁻¹ • T z.arg (H z.arg v) = H z.arg (((starRingEnd ℂ) z)⁻¹ •
        (H z.arg).inverse (Complex.I • deriv H z.arg v + T z.arg (H z.arg v)))
    rw [map_smul, (hi _).self_apply_inverse, smul_add, smul_smul, h1, add_smul, mul_smul]
    rfl

/-- A change of frame that is real everywhere keeps the index of the end. -/
theorem endIndex_conjTerm (hT : IsInvertibleEnd T) (hH : ContDiff ℝ ∞ H)
    (hb : ∀ θ, Function.Bijective (H θ))
    (hr : ∀ θ, ∀ a ∈ CR.realSubspace d, H θ a ∈ CR.realSubspace d) :
    endIndex (conjTerm H T) = endIndex T := by
  let H' (s θ : ℝ) : (Fin d → ℂ) →L[ℂ] Fin d → ℂ := H (s * θ)
  have hH' s : ContDiff ℝ ∞ (H' s) := hH.comp (contDiff_const.mul contDiff_id)
  have hd s θ : deriv (H' s) θ = s • deriv H (s * θ) := deriv_comp_mul_left s H θ
  have h1 := endIndex_eq_of_homotopy (T := fun s => conjTerm (H' s) T) ?_ fun s _ =>
    hT.conj (hH' s) (fun _ => hb _) (hr _) (hr _)
  · have h2 : endIndex (conjTerm (H' 0) T) = endIndex T := by
      have h3 : conjTerm (H' 0) T = fun θ => ((H 0).inverse.restrictScalars ℝ).comp
          ((T θ).comp ((H 0).restrictScalars ℝ)) := funext fun θ => by
        simp only [conjTerm, H', zero_mul, deriv_const]
        refine ContinuousLinearMap.ext fun v => ?_
        simp
      have hi := KnotContact.isInvertible_of_bijective (hb 0)
      rw [h3]
      exact (isInvertibleEnd_conj hi.inverse_apply_self hi.self_apply_inverse
        (fun a ha => real_of_apply (hb 0).injective (hr 0) (by rwa [hi.self_apply_inverse])) (hr 0)
        hT).2
    rw [← h2, h1]
    simp [H']
  · have h3 : Continuous fun x : ℝ × ℝ => x.1 * x.2 := continuous_fst.mul continuous_snd
    have h4 : Continuous fun θ => (deriv H θ).restrictScalars ℝ :=
      (ContinuousLinearMap.restrictScalarsL ℂ (Fin d → ℂ) (Fin d → ℂ) ℝ ℝ).continuous.comp
        (hH.continuous_deriv (by simp))
    refine ContinuousOn.congr (f := fun x : ℝ × ℝ =>
      ((H (x.1 * x.2)).inverse.restrictScalars ℝ).comp (Complex.I • x.1 •
        (deriv H (x.1 * x.2)).restrictScalars ℝ + (T x.2).comp ((H (x.1 * x.2)).restrictScalars ℝ)))
      ?_ fun x _ => by
        simp only [conjTerm, hd]
        rfl
    exact ((contDiff_restrictScalars (contDiff_inverse hH hb)).continuous.comp
      h3).continuousOn.clm_comp (((continuous_fst.smul (h4.comp h3)).const_smul
        Complex.I).continuousOn.add ((hT.1.comp continuousOn_snd fun x hx => hx.2).clm_comp
          ((contDiff_restrictScalars hH).continuous.comp h3).continuousOn))

end Frame

end ScaledHalfPlane

end
