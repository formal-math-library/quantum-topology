/-
Elements of the kernel of the linearised equation which satisfy the equation without perturbation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Count
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TurnedAdjoint
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.DoubleGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedTest

/-!
# Kernels without the perturbation

If the linearised equation bounds the derivative of the perturbation, then its kernel lies in that
of the deformation operator.  Double-valued gauge transformations carry these kernels along.

## Main results

* `FurtherProofs.PropertyP.IsLinearization.deformationOperator_eq_zero_of_le`
* `FurtherProofs.PropertyP.IsDoubleGauge.eq_zero_of_deformationOperator`
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]} {A B : Fin 4 → M → ℍ[ℝ]}
  (ht : IsTwist e q) {hA : IsConnection I q A} {hB : IsConnection I q B}
  {hm : MemLp (deformationPotential he A) ∞ (frameVolume e)}
  {hm' : MemLp (deformationPotential he B) ∞ (frameVolume e)}
  {J : TwistedJets (twistForm q) imaginaryForms he}

/-- **The kernel of the linearised equation**, if the equation bounds the derivative of the
perturbation on forms of compact support. -/
theorem IsLinearization.deformationOperator_eq_zero_of_le {τ : M → ℝ} (hτ : IsExhaustion e τ)
    {P : Perturbation (I := I) e q} {T : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} (hT : IsLinearization he P A T)
    {C : ℝ} (hC : 0 ≤ C) (hPC : ∀ w, IsConnection I q w → (∀ i, HasCompactSupport (w i)) →
      ∫ x, ∑ k, ‖P.deriv A w k x‖ ^ 2 ∂frameVolume e ≤ C * ∫ x, ∑ k, ‖selfDual (fun k l =>
        covExtDeriv he A w k l x) k + P.deriv A w k x‖ ^ 2 ∂frameVolume e) (hJ : T J = 0) :
    deformationOperator ht hA hm J = 0 := by
  set V := T - deformationOperator ht hA hm with hVdef
  have hV : ∀ K w, IsSmoothJet K w →
      (V K).1 =ᵐ[frameVolume e] selfDualForm (P.deriv A (components w)) := fun K w hw => by
    filter_upwards [hT K w hw, coeFn_deformationOperator ht hA hm K, hw.ae_eq,
      Lp.coeFn_sub (T K).1 (deformationOperator ht hA hm K).1] with x h1 h2 h3 h4
    refine h4.trans ?_
    rw [Pi.sub_apply, h1, h2, h3, add_sub_cancel_left]
  have hn : ∀ v : FormSpace, ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := fun v => PiLp.norm_sq_eq_of_L2 _ v
  have key : ∀ K : ↥(twistedJets (twistForm q) imaginaryForms he), ‖V K‖ ^ 2 ≤ C * ‖T K‖ ^ 2 := by
    refine induction_on_twisted ht ht.isIsometricAction_twistForm.isTwistedProjection hτ
      (isClosed_le (V.continuous.norm.pow 2) (continuous_const.mul (T.continuous.norm.pow 2)))
        fun K w hw hwc hwr hK => ?_
    have hw' : IsSmoothJet K w := ⟨hw, hwr, hK⟩
    have h1 : ‖V K‖ ^ 2 = ∫ x, ∑ i, ‖P.deriv A (components w) i x‖ ^ 2 ∂frameVolume e := by
      refine (norm_sq_eq_integral (hV K w hw')).trans ?_
      simp [hn, Fin.sum_univ_succ (n := 3), selfDualForm]
    have h2 : ‖T K‖ ^ 2 = ∫ x, ‖(T K).1 x‖ ^ 2 ∂frameVolume e :=
      norm_sq_eq_integral (f := (T K).1) (ae_eq_refl _)
    rw [h1, h2]
    refine (hPC _ hw'.isConnection fun i => hwc.comp_left (g := fun v : FormSpace => v i)
      rfl).trans (mul_le_mul_of_nonneg_left ?_ hC)
    refine integral_mono_of_nonneg (.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
      ((Lp.memLp (T K).1).integrable_norm_pow two_ne_zero) ?_
    filter_upwards [hT K w hw'] with x hx
    have h3 := deformationAt_eq (he := he) (A := A) (hw.mdifferentiableAt (x := x) (by simp))
    rw [deformationAt] at h3
    rw [hx, h3, hn, Fin.sum_univ_succ (n := 3)]
    refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun i _ => le_of_eq ?_)
    simp [deformation, selfDualForm]
  have h1 : V J = 0 := by
    have h2 := key J
    rw [hJ, norm_zero, zero_pow two_ne_zero, mul_zero] at h2
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h2.antisymm (sq_nonneg _)))
  have h3 : V J = T J - deformationOperator ht hA hm J := rfl
  rwa [h1, hJ, zero_sub, eq_comm, neg_eq_zero] at h3

/-- **Double-valued gauge transformations** carry the kernels of the deformation operators to each
other. -/
theorem IsDoubleGauge.eq_zero_of_deformationOperator {w : M → ℍ[ℝ]} (h : IsDoubleGauge e q w A B)
    (hA' : ∃ C, ∀ i x, ‖A i x‖ ≤ C) (hB' : ∃ C, ∀ i x, ‖B i x‖ ≤ C)
    (h0 : ∀ J, deformationOperator ht hB hm' J = 0 → J = 0)
    (hJ : deformationOperator ht hA hm J = 0) : J = 0 := by
  have hb := h.inv.isBoundedField hB' hA'
  have hq := h.inv.isTwistedField ht.ne_zero
  have hV := isInvertible_twistedJetMul he ht hb hq (h.isBoundedField hA' hB')
    (h.isTwistedField ht.ne_zero) (twistForm_inv_twistForm h.ne_zero)
      (twistForm_twistForm_inv h.ne_zero)
  refine (injective_iff_map_eq_zero _).1 hV.injective _ (h0 _ (Subtype.ext (Lp.ext ?_)))
  filter_upwards [coeFn_deformationOperator ht hB hm' (twistedJetMul he ht hb hq J),
    coeFn_twistedJetMul he ht hb hq J, coeFn_deformationOperator ht hA hm J,
    Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x h1 h2 h3 h4
  rw [hJ] at h3
  rw [h1, h2, h.inv.deformation_twistForm he, ← h3]
  exact (congrArg _ h4).trans ((map_zero _).trans h4.symm)

end FurtherProofs.PropertyP
