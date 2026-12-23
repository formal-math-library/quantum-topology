/-
The kernel of the linearised equation at the trivial connection with a small slice term.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Translations
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Count
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.ClosedKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.SmallTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedTest

/-!
# The kernel at the trivial connection

The equation of anti-self-duality on a manifold with a product end is perturbed by a slice term of
the end whose function is not negative and has the value `0` at the trivial connection, where its
second variation is bounded by a small multiple of the exterior derivative.  Then the elements of
the kernel of the linearised equation at the trivial connection are closed and coclosed forms, on
which the slice term vanishes: a solution of class `L²_1` is approximated by smooth forms of compact
support.

## Main results

* `FurtherProofs.PropertyP.Perturbation.IsEndTerm.deformationOperator_eq_zero`: the slice term
  vanishes on the kernel.
* `FurtherProofs.PropertyP.Perturbation.IsEndTerm.exists_isSmoothJet_of_isLinearization`: the
  elements of the kernel are closed and coclosed.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] [Fintype G] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {hf : IsLocalFrameOn J E' ∞ f univ} {he : IsLocalFrameOn I E ∞ e univ} {S : SliceTerm hf q}
  {P : Perturbation (I := I) e q} {ρ : ℝ → ℝ} {C : ℝ}
  {T : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}

omit [SigmaCompactSpace M] [T2Space M] [Fintype G] in
/-- The equation is a part of the linearised equation. -/
theorem IsLinearization.sum_norm_sq_le (hT : IsLinearization he P 0 T)
    {K : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace} (hw : IsSmoothJet K w) :
    ∀ᵐ x ∂frameVolume e, ∑ i, ‖selfDual (fun k l => extDeriv he (components w) k l x) i +
      P.deriv 0 (components w) i x‖ ^ 2 ≤ ‖(T K).1 x‖ ^ 2 := by
  filter_upwards [hT K w hw] with x hx
  have h1 := deformationAt_eq (he := he) (A := 0)
    (hw.contMDiff.mdifferentiableAt (x := x) (by simp))
  rw [deformationAt] at h1
  rw [hx, h1, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ (n := 3)]
  refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun i _ => le_of_eq ?_)
  simp [deformation, selfDualForm, covExtDeriv, Ring.lie_def]

namespace Perturbation.IsEndTerm

variable (hP : P.IsEndTerm S τ R j ρ) (h : IsProductEnd G f e τ R j) (hτ : IsExhaustion e τ)
  (hP0 : P.support ⊆ {x | 0 < τ x}) (hρ : ContDiff ℝ 1 ρ) (hρm : Monotone ρ) {t₁ : ℝ} (ht₁ : 0 < t₁)
  (hρ0 : ∀ t < t₁, ρ t = 0) (hρ1 : ∀ t, 1 ≤ t → ρ t = 1) (ht : IsTwist e q) (ht' : IsTwist f q)
  (hS : S.HasGradientBound C) (hC : 0 ≤ C) {c : ℝ≥0} (hc : S.HasVariationBound he τ R j c)
  (hCc : c * (128 + 32 * C) ≤ 1) (hT : IsLinearization he P 0 T)
  {K : TwistedJets (twistForm q) imaginaryForms he} (hK : T K = 0)
include hP h hτ hP0 hρ hρm ht₁ hρ0 hρ1 ht' hS hC hc hCc hT hK

/-- **The slice term vanishes on the kernel** of the linearised equation. -/
theorem deformationOperator_eq_zero (hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)) :
    deformationOperator ht (isConnection_zero _) hm K = 0 := by
  set V := T - deformationOperator ht (isConnection_zero _) hm with hVdef
  -- the part with the perturbation
  have hV : ∀ K w, IsSmoothJet K w →
      (V K).1 =ᵐ[frameVolume e] selfDualForm (P.deriv 0 (components w)) := fun K w hw => by
    filter_upwards [hT K w hw, coeFn_deformationOperator ht (isConnection_zero _) hm K, hw.ae_eq,
      Lp.coeFn_sub (T K).1 (deformationOperator ht (isConnection_zero _) hm K).1] with x h1 h2 h3 h4
    refine h4.trans ?_
    rw [Pi.sub_apply, h1, h2, h3, add_sub_cancel_left]
  have key : ∀ r l : ℝ, 1 ≤ r → 0 < l → ∀ K : ↥(twistedJets (twistForm q) imaginaryForms he),
      ‖LpToLpRestrictCLM M FormSpace ℝ (frameVolume e) 2 {x | τ x ≤ r} (V K).1‖ ^ 2 ≤
        C / 2 * (r * (l * (C ^ 2 / 4 * ‖jetValue he FormSpace K.1‖ ^ 2) +
          l⁻¹ * (9 * ‖T K‖ ^ 2))) := fun r l hr hl => by
    refine induction_on_twisted ht ht.isIsometricAction_twistForm.isTwistedProjection hτ
      (isClosed_le ?_ ?_) fun K w hw hwc hwr hK => ?_
    · exact ((LpToLpRestrictCLM M FormSpace ℝ (frameVolume e) 2 {x | τ x ≤ r}).continuous.comp
        (continuous_subtype_val.comp V.continuous)).norm.pow 2
    · exact continuous_const.mul (continuous_const.mul ((continuous_const.mul (continuous_const.mul
        (((jetValue he FormSpace).continuous.comp continuous_subtype_val).norm.pow 2))).add
          (continuous_const.mul (continuous_const.mul (T.continuous.norm.pow 2)))))
    have hw' : IsSmoothJet K w := ⟨hw, hwr, hK⟩
    have hn : ∀ v : FormSpace, ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := fun v => PiLp.norm_sq_eq_of_L2 _ v
    have hTi : Integrable (fun x => ‖(T K).1 x‖ ^ 2) (frameVolume e) :=
      (Lp.memLp (T K).1).integrable_norm_pow two_ne_zero
    have e1 : ‖T K‖ ^ 2 = ∫ x, ‖(T K).1 x‖ ^ 2 ∂frameVolume e :=
      norm_sq_eq_integral (f := (T K).1) (ae_eq_refl _)
    have e2 : ‖jetValue he FormSpace K.1‖ ^ 2 =
        ∫ x, ∑ i, ‖components w i x‖ ^ 2 ∂frameVolume e := by
      rw [norm_sq_eq_integral (f' := w) ((coeFn_jetValue he K.1).trans
        (hK.mono fun x hx => congrArg Prod.fst hx))]
      simp only [hn]
      rfl
    have e3 : ‖LpToLpRestrictCLM M FormSpace ℝ (frameVolume e) 2 {x | τ x ≤ r} (V K).1‖ ^ 2 =
        ∫ x in {x | τ x ≤ r}, ∑ i, ‖P.deriv 0 (components w) i x‖ ^ 2 ∂frameVolume e := by
      rw [norm_sq_eq_integral ((LpToLpRestrictCLM_coeFn ℝ {x | τ x ≤ r} (V K).1).trans
        (ae_restrict_of_ae (hV K w hw')))]
      simp [hn, Fin.sum_univ_succ (n := 3), selfDualForm]
    rw [e2, e3]
    refine hP.setIntegral_sum_norm_deriv_le h hτ.contMDiff.continuous hτ.isCompact_le hP0 hρ hρm ht₁
      hρ0 hρ1 ht ht' hS hC hc hCc hw'.isConnection (fun i => ?_) (fun r => ?_)
      hr hl
    · exact hwc.comp_left (g := fun v : FormSpace => v i) rfl
    · rw [e1]
      refine (integral_mono_of_nonneg (.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
        hTi.integrableOn (ae_restrict_of_ae (hT.sum_norm_sq_le hw'))).trans
          (setIntegral_le_integral hTi (.of_forall fun x => sq_nonneg _))
  -- the element of the kernel
  have h0 : ∀ r, 1 ≤ r →
      LpToLpRestrictCLM M FormSpace ℝ (frameVolume e) 2 {x | τ x ≤ r} (V K).1 = 0 := fun r hr => by
    have h1 : Tendsto (fun l => C / 2 * (r * (l * (C ^ 2 / 4 * ‖jetValue he FormSpace K.1‖ ^ 2))))
        (𝓝[>] 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp) |>.mono_left
      nhdsWithin_le_nhds
    have h2 := ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun l hl => by
      simpa [hK] using key r l hr hl K)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h2.antisymm (sq_nonneg _)))
  have h1 : V K = 0 := Subtype.ext (Lp.ext (by
    have h2 : ∀ n : ℕ, ∀ᵐ x ∂frameVolume e, τ x ≤ n + 1 → (V K).1 x = 0 := fun n => by
      have h3 := h0 (n + 1) (by simp)
      refine (ae_restrict_iff' (hτ.isCompact_le _).measurableSet).1 ?_
      filter_upwards [LpToLpRestrictCLM_coeFn ℝ {x | τ x ≤ n + 1} (V K).1,
        Lp.coeFn_zero FormSpace 2 ((frameVolume e).restrict {x | τ x ≤ n + 1})] with x h4 h5
      rw [← h4, h3, h5]
      rfl
    filter_upwards [ae_all_iff.2 h2, Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x h3 h4
    obtain ⟨n, hn⟩ := exists_nat_ge (τ x)
    exact (h3 n (by linarith)).trans h4.symm))
  have h2 : V K = T K - deformationOperator ht (isConnection_zero _) hm K := rfl
  rw [h1, hK, zero_sub] at h2
  exact neg_eq_zero.1 h2.symm

include ht in
/-- **The kernel of the linearised equation** at the trivial connection consists of closed and
coclosed forms. -/
theorem exists_isSmoothJet_of_isLinearization :
    ∃ w, IsSmoothJet K w ∧ (∀ i k x, extDeriv he (components w) i k x = 0) ∧
      ∀ x, covDivergence he 0 (components w) x = 0 := by
  obtain ⟨B, hB⟩ := h.hasTranslations.exists_structureFunction_le he (hτ.isCompact_le 1)
  have hm := memLp_top_deformationPotential (he := he) (A := 0) (fun _ => continuous_const) hB
    (K := 0) fun _ _ => norm_zero.le
  exact exists_isSmoothJet_of_deformationOperator_eq_zero hτ hB ht hm
    (hP.deformationOperator_eq_zero h hτ hP0 hρ hρm ht₁ hρ0 hρ1 ht ht' hS hC hc hCc hT hK hm)

end Perturbation.IsEndTerm

end FurtherProofs.PropertyP
