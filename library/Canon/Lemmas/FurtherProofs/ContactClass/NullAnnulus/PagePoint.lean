/-
The page of an open book with two more binding circles.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.RoundCoordinates

/-!
# The new page in the coordinates about the binding

Over each point of the half plane off the zeros of the pair function lies one point of the page.

## Main definitions

* `FurtherProofs.ContactClass.pagePoint T j t₀ σ ζ`: the point of the page over `ζ`.

## Main results

* `FurtherProofs.ContactClass.IsTurnedBook.roundMap_mem_openPage_iff`: the points of the old page.
* `FurtherProofs.ContactClass.IsPairBook.roundMap_mem_openPage_iff`: the points of the new page.
* `FurtherProofs.ContactClass.IsPairBook.image_pagePoint`: the page over a set.
-/

open Set Function FarFloer.Contact
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-- The pair function is continuous. -/
theorem continuous_pairFunction : Continuous pairFunction := by
  have h : Continuous fun ζ : ℂ => (((‖ζ‖ ^ 2 - 1 : ℝ) : ℂ) +
      ((2 * Real.smoothTransition (5 - ‖ζ‖ ^ 2 / 4) * ζ.re : ℝ) : ℂ) * Complex.I) := by
    have := Real.smoothTransition.continuous
    fun_prop
  exact h.congr fun ζ => (Complex.mk_eq_add_mul_I _ _).symm

/-- The angle of the page over `ζ`. -/
theorem exp_mul_pairFunction (ζ : ℂ) : Complex.exp ((π - (pairFunction ζ).arg : ℝ) * Complex.I) *
    pairFunction ζ = -(‖pairFunction ζ‖ : ℂ) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (pairFunction ζ)]
  rw [mul_left_comm, ← Complex.exp_add]
  simp only [Complex.norm_mul_exp_arg_mul_I]
  rw [show ((π - (pairFunction ζ).arg : ℝ) : ℂ) * Complex.I + (pairFunction ζ).arg * Complex.I =
    π * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n n' : ℕ}
  {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'} {T : Knot.Tube L} {T' : Knot.Tube L'}
  {j : Fin n} {t₀ σ : ℝ} {ζ : ℂ} {θ : ℝ}

/-- The point of the page over `ζ`. -/
def pagePoint (T : Knot.Tube L) (j : Fin n) (t₀ σ : ℝ) (ζ : ℂ) : M :=
  T j (t₀ + σ * ζ.re, -((σ * (40 + ζ.im) / ‖pairFunction ζ‖ : ℝ) : ℂ) * conj (pairFunction ζ))

/-- The point of the page is the one with the angle of the page. -/
theorem roundMap_eq_pagePoint (h : pairFunction ζ ≠ 0)
    (hθ : Complex.exp (θ * Complex.I) * pairFunction ζ = -(‖pairFunction ζ‖ : ℂ)) :
    roundMap T j t₀ σ ζ θ = pagePoint T j t₀ σ ζ := by
  have h0 : (‖pairFunction ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
  rw [roundMap, pagePoint]
  congr 2
  refine mul_right_cancel₀ h ?_
  rw [mul_assoc, hθ, mul_assoc, Complex.conj_mul']
  push_cast
  field_simp

/-- The point of the page in the coordinates about the binding. -/
theorem pagePoint_eq (h : pairFunction ζ ≠ 0) :
    pagePoint T j t₀ σ ζ = roundMap T j t₀ σ ζ (π - (pairFunction ζ).arg) :=
  (roundMap_eq_pagePoint h (exp_mul_pairFunction ζ)).symm

/-- Far from the new circles the angle is `π`. -/
theorem pagePoint_of_le (h : 9 / 2 ≤ ‖ζ‖) : pagePoint T j t₀ σ ζ = roundMap T j t₀ σ ζ π := by
  have h1 : 0 < ‖ζ‖ ^ 2 - 1 := by nlinarith
  have h2 := pairFunction_of_le h
  refine (roundMap_eq_pagePoint (h2.trans_ne (Complex.ofReal_ne_zero.2 h1.ne')) ?_).symm
  rw [h2, Complex.exp_pi_mul_I, neg_one_mul, Complex.norm_of_nonneg h1.le]

/-- The point of the page depends continuously on `ζ`. -/
theorem continuousOn_pagePoint : ContinuousOn (pagePoint T j t₀ σ) {ζ | pairFunction ζ ≠ 0} := by
  refine (T.continuous j).comp_continuousOn (ContinuousOn.prodMk (by fun_prop) ?_)
  refine ContinuousOn.mul (ContinuousOn.neg ?_)
    (Complex.continuous_conj.comp continuous_pairFunction).continuousOn
  exact Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div (by fun_prop)
    continuous_pairFunction.norm.continuousOn fun ζ hζ => norm_ne_zero_iff.2 hζ)

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {ρ ρ' : M → ℂ}
  {H H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {e : Fin n → Fin n'} {a b : Fin n'}

/-- The points of the old page. -/
theorem IsTurnedBook.roundMap_mem_openPage_iff (hT : IsTurnedBook o T ρ H) (hσ : 0 < σ)
    (hi : -40 < ζ.im) :
    roundMap T j t₀ σ ζ θ ∈ openPage L ρ ↔ Complex.exp (θ * Complex.I) = -1 := by
  rw [openPage, Set.mem_sdiff, mem_ofPred_eq, hT.angle_roundMap hσ hi, mem_iUnion, not_exists,
    and_iff_left fun i => roundMap_notMem hσ hi.ne' θ i]

namespace IsPairBook

variable (h : IsPairBook o T ρ H j t₀ σ T' ρ' H' e a b) (hT : IsTurnedBook o T ρ H) (hσ : 0 < σ)
  (hσ1 : 76 * σ ≤ 1)

include h hT hσ hσ1

/-- The points of the new page. -/
theorem roundMap_mem_openPage_iff (hr : |ζ.re| ≤ 36) (hi : -40 < ζ.im) (h0 : pairFunction ζ ≠ 0) :
    roundMap T j t₀ σ ζ θ ∈ openPage L' ρ' ↔
      Complex.exp (θ * Complex.I) * pairFunction ζ = -(‖pairFunction ζ‖ : ℂ) := by
  have h1 : (‖pairFunction ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
  have h2 : ρ' (roundMap T j t₀ σ ζ θ) =
      Complex.exp (θ * Complex.I) * pairFunction ζ / (‖pairFunction ζ‖ : ℂ) := by
    rcases lt_or_ge ‖ζ‖ 36 with h3 | h3
    · exact h.angle_ring ζ θ h3 h0
    have h4 : pairFunction ζ = (‖pairFunction ζ‖ : ℂ) := by
      conv_rhs => rw [pairFunction_of_le (by linarith), Complex.norm_of_nonneg (by nlinarith)]
      exact pairFunction_of_le (by linarith)
    rw [mul_div_assoc, show pairFunction ζ / (‖pairFunction ζ‖ : ℂ) = 1 from
      (div_eq_one_iff_eq h1).2 h4, mul_one, ← hT.angle_roundMap (j := j) (t₀ := t₀) hσ hi]
    refine h.angle_eq _ fun ζ' θ' h6 h7 => ?_
    rw [(eq_of_roundMap_eq hσ hσ1 h7 ((Complex.abs_re_le_norm ζ').trans (by linarith))
      (by linarith [(abs_le.1 (Complex.abs_im_le_norm ζ')).1]) hr hi.le).1] at h6
    linarith
  rw [openPage, Set.mem_sdiff, and_iff_left (h.roundMap_notMem hσ hσ1 hr hi
    (fun he => h0 (pairFunction_eq_zero_iff.2 (Or.inr he)))
    (fun he => h0 (pairFunction_eq_zero_iff.2 (Or.inl he))) θ), mem_ofPred_eq, h2, div_eq_iff h1,
    neg_one_mul]

/-- The point of the page lies in the page. -/
theorem pagePoint_mem (hr : |ζ.re| ≤ 36) (hi : -40 < ζ.im) (h0 : pairFunction ζ ≠ 0) :
    pagePoint T j t₀ σ ζ ∈ openPage L' ρ' := by
  rw [pagePoint_eq h0, h.roundMap_mem_openPage_iff hT hσ hσ1 hr hi h0]
  exact exp_mul_pairFunction ζ

/-- The part of the new page over a set. -/
theorem image_pagePoint {O : Set ℂ}
    (hO : ∀ ζ ∈ O, |ζ.re| ≤ 36 ∧ -40 < ζ.im ∧ pairFunction ζ ≠ 0) :
    pagePoint T j t₀ σ '' O = roundImage T j t₀ σ O ∩ openPage L' ρ' := by
  ext x
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hO ζ hζ
    exact ⟨⟨ζ, hζ, _, (pagePoint_eq h3).symm⟩, h.pagePoint_mem hT hσ hσ1 h1 h2 h3⟩
  · rintro ⟨⟨ζ, hζ, θ, rfl⟩, hp⟩
    obtain ⟨h1, h2, h3⟩ := hO ζ hζ
    exact ⟨ζ, hζ, (roundMap_eq_pagePoint h3
      ((h.roundMap_mem_openPage_iff hT hσ hσ1 h1 h2 h3).1 hp)).symm⟩

end IsPairBook

end FurtherProofs.ContactClass
