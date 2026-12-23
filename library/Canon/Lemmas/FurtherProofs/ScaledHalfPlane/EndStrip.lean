/-
The translation invariant operators of the ends, in the coordinate of the strip.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TurnedSections
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Limits
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Strip

/-!
# Ends in the coordinate of the strip

In the coordinate of the strip the translation invariant operator with the term `T` is the
Cauchy-Riemann operator with the term `π i T (π (1 - s))`.

## Main results

* `ScaledHalfPlane.isInvertibleEnd_iff`: invertible ends in terms of the strip.
* `ScaledHalfPlane.exists_turnEquiv`: the half plane turned about.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff
open KnotContact (upperHalf)
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

theorem arg_stripPoint {x : ℝ × ℝ} (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    (stripPoint x).arg = Real.pi * (1 - x.1) := by
  have h : (Real.pi * (x.2 + (1 - x.1) * Complex.I) : ℂ).im = Real.pi * (1 - x.1) := by simp
  have hπ := Real.pi_pos
  rw [stripPoint, ← Complex.log_im, Complex.log_exp, h] <;> rw [h] <;>
    nlinarith [hx.1.1, hx.1.2]

variable {d : ℕ} {T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

/-- The term of the strip for the term `z̄⁻¹ S` of the half plane. -/
def stripTerm (S : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (x : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ :=
  (Real.pi * Complex.I : ℂ) • S (stripPoint x)

variable {S : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

theorem continuousOn_stripTerm (hS : ContinuousOn S (upperHalf \ {0})) :
    ContinuousOn (stripTerm S) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
  (hS.comp contDiff_stripPoint.continuous.continuousOn fun _ hx =>
    stripPoint_mem hx).const_smul (Real.pi * Complex.I : ℂ)

theorem norm_stripTerm_le {C : ℝ} (hS : ∀ z ∈ upperHalf \ {0}, ‖S z‖ ≤ C) :
    ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖stripTerm S x‖ ≤ Real.pi * C := fun x hx => by
  rw [stripTerm, norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  exact mul_le_mul_of_nonneg_left (hS _ (stripPoint_mem hx)) Real.pi_pos.le

/-- The Cauchy-Riemann operator depends on its term on the strip only. -/
theorem crOperator_congr {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
    {A A' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (h : EqOn A A' (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :
    CR.crOperator (F₀ := F₀) (F₁ := F₁) (p := 4) A = CR.crOperator A' := by
  have h' : (fun x => CR.crJet (A x)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun x => CR.crJet (A' x) := CR.ae_mem_strip.mono fun x hx => congrArg CR.crJet (h hx)
  unfold CR.crOperator CR.coeffMap
  by_cases hm : MemLp (fun x => CR.crJet (A x)) ⊤
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
  · rw [dif_pos hm, dif_pos (hm.ae_eq h'), MemLp.toLp_congr hm (hm.ae_eq h') h']
  · rw [dif_neg hm, dif_neg fun hm' => hm (hm'.ae_eq h'.symm)]

/-- The operator of the strip for the term `z̄⁻¹ S` of the half plane. -/
abbrev stripOperator (S : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) :
    stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) 4 →L[ℝ]
      Lp (Fin d → ℂ) 4 (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
  CR.crOperator (stripTerm S)

/-- **The strip**, for terms of the form `z̄⁻¹ S`. -/
theorem exists_equiv (d : ℕ) :
    ∃ (M : sections {0} (fun _ => 1) (realBoundary d) ≃L[ℝ]
          stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) 4)
      (N : Lp (Fin d → ℂ) 4 (area {0} fun _ => 1) ≃L[ℝ]
          Lp (Fin d → ℂ) 4 (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))),
      ∀ (S : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (C : ℝ), ContinuousOn S (upperHalf \ {0}) →
        (∀ z ∈ upperHalf \ {0}, ‖S z‖ ≤ C) → ∀ ξ,
        N (operator {0} (fun _ => 1) (realBoundary d) (fun z => ((starRingEnd ℂ) z)⁻¹ • S z) ξ) =
          stripOperator S (M ξ) := by
  obtain ⟨M, N, -, h⟩ := exists_stripEquiv d
  refine ⟨M, N, fun S C hS hC ξ => (h _ ?_ ⟨C, fun z hz => ?_⟩ ξ).trans
    (DFunLike.congr_fun (crOperator_congr fun x hx => ?_) _)⟩
  · exact ((Complex.continuous_conj.continuousOn).inv₀ fun _ hz => by simpa using hz.2).smul hS
  · rw [norm_smul, norm_inv, RCLike.norm_conj, mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hz.2)]
    exact hC z hz
  · have h0 : (starRingEnd ℂ) (stripPoint x) ≠ 0 := by simpa using (stripPoint_mem hx).2
    exact (smul_smul _ _ _).trans (congrArg (· • _) (mul_inv_cancel_right₀ h0 _))

theorem continuousOn_comp_arg (hT : ContinuousOn T (Icc 0 Real.pi)) :
    ContinuousOn (fun z => T z.arg) (upperHalf \ {0}) :=
  hT.comp continuousOn_arg fun _ hz => arg_mem_Icc hz.1

/-- **Invertible ends**, in the coordinate of the strip. -/
theorem isInvertibleEnd_iff : IsInvertibleEnd T ↔
    ContinuousOn T (Icc 0 Real.pi) ∧ Function.Bijective (stripOperator fun z => T z.arg) := by
  refine and_congr_right fun hT => ?_
  obtain ⟨M, N, h⟩ := exists_equiv d
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hT
  have hop : N ∘ operator {0} (fun _ => 1) (realBoundary d) (endTerm T) =
      (stripOperator fun z => T z.arg) ∘ M :=
    funext (h _ C (continuousOn_comp_arg hT) fun z hz => hC _ (arg_mem_Icc hz.1))
  rw [← N.bijective.of_comp_iff', hop, M.bijective.of_comp_iff]

theorem neg_inv_mem {z : ℂ} (hz : z ∈ upperHalf \ {0}) : -z⁻¹ ∈ upperHalf \ {0} := by
  refine ⟨?_, neg_ne_zero.2 (inv_ne_zero hz.2)⟩
  change 0 ≤ (-z⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_nonneg hz.1 (Complex.normSq_nonneg z)

theorem stripPoint_turn (x : ℝ × ℝ) : stripPoint (StripTurn.turn x) = -(stripPoint x)⁻¹ := by
  have h : (Real.pi * ((StripTurn.turn x).2 + (1 - (StripTurn.turn x).1) * Complex.I) : ℂ) =
      Real.pi * Complex.I + -(Real.pi * (x.2 + (1 - x.1) * Complex.I)) := by
    rw [StripTurn.turn_apply]
    push_cast
    ring
  rw [stripPoint, h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_neg, neg_one_mul,
    stripPoint]

theorem arg_neg_inv {z : ℂ} (hz : z ∈ upperHalf \ {0}) : (-z⁻¹).arg = Real.pi - z.arg := by
  have h := stripInv_mem hz.1
  rw [← stripPoint_stripInv hz.2, ← stripPoint_turn, arg_stripPoint h,
    arg_stripPoint (StripTurn.turn_mem_strip_iff.2 h), StripTurn.turn_apply]
  ring

/-- **The half plane turned about.** -/
theorem exists_turnEquiv (d : ℕ) :
    ∃ (M : sections {0} (fun _ => 1) (realBoundary d) ≃L[ℝ]
          sections {0} (fun _ => 1) (realBoundary d))
      (N : Lp (Fin d → ℂ) 4 (area {0} fun _ => 1) ≃L[ℝ] Lp (Fin d → ℂ) 4 (area {0} fun _ => 1)),
      ∀ (S : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (C : ℝ), ContinuousOn S (upperHalf \ {0}) →
        (∀ z ∈ upperHalf \ {0}, ‖S z‖ ≤ C) → ∀ ξ,
        operator {0} (fun _ => 1) (realBoundary d)
            (fun z => ((starRingEnd ℂ) z)⁻¹ • -S (-z⁻¹)) (M ξ) =
          N (operator {0} (fun _ => 1) (realBoundary d)
            (fun z => ((starRingEnd ℂ) z)⁻¹ • S z) ξ) := by
  obtain ⟨M, N, h⟩ := exists_equiv d
  let R : Lp (Fin d → ℂ) 4 (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ≃L[ℝ]
      Lp (Fin d → ℂ) 4 (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    .equivOfInverse (StripTurn.negTurnValue d 4) (StripTurn.negTurnValue d 4)
      StripTurn.negTurnValue_negTurnValue StripTurn.negTurnValue_negTurnValue
  refine ⟨(M.trans (StripTurn.turnEquiv d 4)).trans M.symm, (N.trans R).trans N.symm,
    fun S C hS hC ξ => N.injective ?_⟩
  have hS' : ContinuousOn (fun z => -S (-z⁻¹)) (upperHalf \ {0}) :=
    (hS.comp (continuousOn_id.inv₀ fun _ hz => hz.2).neg fun _ hz => neg_inv_mem hz).neg
  have hC' : ∀ z ∈ upperHalf \ {0}, ‖-S (-z⁻¹)‖ ≤ C := fun z hz => by
    rw [norm_neg]
    exact hC _ (neg_inv_mem hz)
  have hA := CR.isCauchyRiemannOperator_crOperator (F₀ := fun _ => CR.realSubspace d)
    (F₁ := fun _ => CR.realSubspace d) (p := 4) (continuousOn_stripTerm hS)
    ⟨_, norm_stripTerm_le hC⟩ (M ξ)
  have hA' := CR.isCauchyRiemannOperator_crOperator (F₀ := fun _ => CR.realSubspace d)
    (F₁ := fun _ => CR.realSubspace d) (p := 4) (continuousOn_stripTerm hS')
    ⟨_, norm_stripTerm_le hC'⟩ (StripTurn.turnSection d 4 (M ξ))
  have key : stripOperator (fun z => -S (-z⁻¹)) (StripTurn.turnSection d 4 (M ξ)) =
      StripTurn.negTurnValue d 4 (stripOperator S (M ξ)) := by
    refine Lp.ext (hA'.trans ?_)
    filter_upwards [StripTurn.jet_turnSection_ae_eq (M ξ),
      StripTurn.negTurnValue_ae_eq (stripOperator S (M ξ)),
      StripTurn.measurePreserving_turn.quasiMeasurePreserving.ae_eq_comp hA] with x h₁ h₂ h₃
    have hx : stripTerm (fun z => -S (-z⁻¹)) x = -stripTerm S (StripTurn.turn x) := by
      simp only [stripTerm, stripPoint_turn]
      exact smul_neg _ _
    rw [h₁, hx]
    refine Eq.trans ?_ (h₂.trans (congrArg Neg.neg h₃)).symm
    simp only [StripTurn.turnJet_apply, Function.comp_apply, smul_neg, neg_apply]
    abel
  refine (h _ C hS' hC' _).trans (Eq.trans ?_ (N.apply_symm_apply _).symm)
  refine (congrArg (stripOperator fun z => -S (-z⁻¹)) (M.apply_symm_apply _)).trans
    (key.trans (congrArg (StripTurn.negTurnValue d 4) (h S C hS hC ξ).symm))

end ScaledHalfPlane

end
