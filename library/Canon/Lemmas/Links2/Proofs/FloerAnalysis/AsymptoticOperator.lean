import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Setting
import Canon.Published2.AsymptoticOperator

/-!
# Generic diagonal terms

At the ends of the strip the operators of the proofs have the form
`ξ ↦ ∂ξ/∂s + i ∂ξ/∂t + i diag a ξ`, with real boundary values.  The proofs call the real vector `a`
generic when no component is a multiple of `π`.  This means that the asymptotic operator is
nondegenerate.

## Main results

* `Published2.Links.AsymptoticOperator.forall_asymptoticOperator_eq_zero_iff`: the kernel of the
  asymptotic operator.
* `Published2.Links.AsymptoticOperator.isGeneric_iff`: generic vectors are those with a
  nondegenerate asymptotic operator.
-/

open Set Complex FloerAnalysis FloerAnalysis.Orientation Published2.AsymptoticOperator

noncomputable section

namespace Published2.Links.AsymptoticOperator

variable {d : ℕ} {a : Fin d → ℝ}

/-- The asymptotic operator with the term `i diag a` vanishes on a differentiable path exactly when
every component of the path turns with the constant speed `-a k`. -/
theorem forall_asymptoticOperator_eq_zero_iff {ξ : ℝ → Fin d → ℂ}
    (hξ : DifferentiableOn ℝ ξ (Icc 0 1)) :
    (∀ s ∈ Icc (0 : ℝ) 1,
      asymptoticOperator (fun _ => Gauge.mulI d) (fun _ => diagI a) ξ s = 0) ↔
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, ξ s k = exp (-(a k * I) * s) * ξ 0 k := by
  have hexp (c : ℂ) (s : ℝ) : HasDerivWithinAt (fun s : ℝ => exp (c * s)) (exp (c * s) * c)
      (Icc 0 1) s := by
    simpa using ((hasDerivAt_id (s : ℂ)).const_mul c).cexp.comp_ofReal.hasDerivWithinAt
  have huniq := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, HasDerivWithinAt (fun s => ξ s k)
      (derivWithin ξ (Icc 0 1) s k) (Icc 0 1) s := fun s hs =>
    hasDerivWithinAt_pi.1 (hξ s hs).hasDerivWithinAt
  have hop : ∀ s, asymptoticOperator (fun _ => Gauge.mulI d) (fun _ => diagI a) ξ s = 0 ↔
      ∀ k, derivWithin ξ (Icc 0 1) s k = -(a k * I) * ξ s k := fun s => by
    rw [asymptoticOperator, Gauge.mulI_apply, smul_eq_zero_iff_right I_ne_zero, funext_iff]
    exact forall_congr' fun k => by
      rw [neg_mul, ← add_eq_zero_iff_eq_neg]
      rfl
  simp only [hop]
  constructor
  · intro h s hs k
    have hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => exp (a k * I * s) * ξ s k) 0
        (Icc 0 1) s := fun s hs =>
      ((hexp _ s).mul (hd s hs k)).congr_deriv (by rw [h s hs k]; ring)
    have hc := constant_of_derivWithin_zero (fun s hs => (hg s hs).differentiableWithinAt)
      (fun s hs => (hg s (Ico_subset_Icc_self hs)).derivWithin
        (huniq s (Ico_subset_Icc_self hs))) s hs
    simp only [ofReal_zero, mul_zero, exp_zero, one_mul] at hc
    rw [← hc, ← mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, one_mul]
  · intro h s hs k
    have h1 : HasDerivWithinAt (fun s => ξ s k) (exp (-(a k * I) * s) * -(a k * I) * ξ 0 k)
        (Icc 0 1) s := ((hexp _ s).mul_const _).congr (fun s hs => h s hs k) (h s hs k)
    rw [(huniq s hs).eq_deriv _ (hd s hs k) h1, h s hs k]
    ring

/-- **Generic vectors**: no component of `a` is a multiple of `π` exactly when the asymptotic
operator with the term `i diag a` and real boundary values is nondegenerate. -/
theorem isGeneric_iff : IsGeneric a ↔ IsNondegenerate (fun _ => Gauge.mulI d) (fun _ => diagI a)
    (CR.realSubspace d) (CR.realSubspace d) := by
  constructor
  · intro h ξ hξ h0 h1 hA s hs
    rw [forall_asymptoticOperator_eq_zero_iff (hξ.differentiableOn one_ne_zero)] at hA
    ext k
    have h2 := congrArg im (hA 1 (right_mem_Icc.2 zero_le_one) k)
    rw [h1 k, mul_im, h0 k, mul_zero, zero_add, eq_comm, mul_eq_zero] at h2
    have h3 : (exp (-(a k * I) * (1 : ℝ))).im ≠ 0 := by
      rw [ofReal_one, mul_one, ← neg_mul, ← ofReal_neg, exp_ofReal_mul_I_im, Real.sin_neg,
        neg_ne_zero, Ne, Real.sin_eq_zero_iff]
      rintro ⟨n, hn⟩
      exact h k n hn.symm
    have h4 : ξ 0 k = 0 := Complex.ext (h2.resolve_left h3) (h0 k)
    rw [hA s hs k, h4, mul_zero]
    rfl
  · intro h k n hk
    let ξ : ℝ → Fin d → ℂ := fun s => Pi.single k (exp (-(a k * I) * s))
    have hξ : ContDiff ℝ 1 ξ := (ContinuousLinearMap.single ℝ (fun _ => ℂ) k).contDiff.comp
      (contDiff_const.mul ofRealCLM.contDiff).cexp
    have h1 := h ξ hξ.contDiffOn ?_ ?_ ((forall_asymptoticOperator_eq_zero_iff
      (hξ.differentiable one_ne_zero).differentiableOn).2 fun s _ j => ?_) 0
      (left_mem_Icc.2 zero_le_one)
    · simpa [ξ] using congrFun h1 k
    · exact fun j => by rcases eq_or_ne j k with rfl | hj <;> simp [ξ, *]
    · exact fun j => by rcases eq_or_ne j k with rfl | hj <;> simp [ξ, exp_im, *]
    · rcases eq_or_ne j k with rfl | hj <;> simp [ξ, *]

end Published2.Links.AsymptoticOperator

end
