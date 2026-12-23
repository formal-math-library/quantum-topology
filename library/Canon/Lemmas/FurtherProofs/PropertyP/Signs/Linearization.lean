/-
The linearised equation of anti-self-duality is almost complex linear.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.CompactBound
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Deformation

/-!
# The linearised equation

The terms of the linearised perturbed equation of anti-self-duality besides the deformation operator
have order zero and small values far out, so they are limits of operators of finite rank.  Hence the
linearised equation is almost complex linear, for every perturbation and every form.

## Main results

* `FurtherProofs.PropertyP.bracketMap_mem_approximable`: the bracket with a form.
* `FurtherProofs.PropertyP.perturbationDeriv_mem_approximable`: the derivative of a perturbation.
* `FurtherProofs.PropertyP.isAlmostComplex_sliceDeriv`: the linearised equation.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]} {C : ℝ≥0} {τ : M → ℝ}

/-- The bracket with a form of class `L²_1` is a limit of operators of finite rank. -/
theorem bracketMap_mem_approximable (hτ : IsExhaustion e τ) (ht : IsTwist e q)
    (hC : IsEmbedded he q C) (J : TwistedJets (twistForm q) imaginaryForms he) :
    bracketMap hC ht J ∈ approximable (TwistedJets (twistForm q) imaginaryForms he)
        (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) ∧
      (bracketMap hC ht).flip J ∈ approximable (TwistedJets (twistForm q) imaginaryForms he)
        (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) := by
  refine induction_on_twisted ht ht.isIsometricAction_twistForm.isTwistedProjection hτ
    (Q := fun J => bracketMap hC ht J ∈ approximable _ _ ∧ (bracketMap hC ht).flip J ∈
      approximable _ _) ?_ (fun J w hw hwc hwr hJ => ?_) J
  · exact (isClosed_closure.preimage (bracketMap hC ht).continuous).inter
      (isClosed_closure.preimage (bracketMap hC ht).flip.continuous)
  · have hJ' : ∀ᵐ x ∂frameVolume e, (J.1.1 x).1 = w x := hJ.mono fun x hx => by rw [hx]
    constructor
    · refine mem_approximable_of_hasCompactSupport (κ := fun x => formBracket (w x)) ?_ ?_
        fun K => ?_
      · exact formBracket.continuous.comp hw.continuous
      · exact hwc.comp_left (map_zero _)
      · filter_upwards [coeFn_bracketMap hC ht J K, hJ'] with x h1 h2
        rw [h1, h2]
    · refine mem_approximable_of_hasCompactSupport (κ := fun x => formBracket.flip (w x)) ?_ ?_
        fun K => ?_
      · exact formBracket.flip.continuous.comp hw.continuous
      · exact hwc.comp_left (map_zero _)
      · filter_upwards [coeFn_bracketMap hC ht K J, hJ'] with x h1 h2
        exact h1.trans (by rw [h2]; rfl)

section Perturbation

variable {P : Perturbation (I := I) e q} (hA : IsConnection I q A) (ht : IsTwist e q)
  (hC : IsEmbedded he q C) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

omit [SigmaCompactSpace M] [Fintype G] in
/-- The derivative of a perturbation only depends on the values on a compact set. -/
theorem norm_perturbationDeriv_apply_le_jetSmul {θ : M → ℝ} (hθ : IsBoundedCutoff e θ) {L : Set M}
    (hθL : ∀ x ∈ L, θ x = 1) (hL : ∀ f h : M → ℝ≥0∞, EqOn f h L →
      P.majorant.toFun f = P.majorant.toFun h)
    (J K : TwistedJets (twistForm q) imaginaryForms he) :
    ‖perturbationDeriv P hA hC ht hd J K‖ ≤
      4 * P.majorant.bound * ‖SeibergWitten.jetValue he FormSpace (jetSmul he hθ K.1)‖ := by
  refine hd.induction_on₂ (p := fun J K : TwistedJets (twistForm q) imaginaryForms he =>
    ‖perturbationDeriv P hA hC ht hd J K‖ ≤
      4 * P.majorant.bound * ‖SeibergWitten.jetValue he FormSpace (jetSmul he hθ K.1)‖)
    (isClosed_le ?_ ?_) (fun w v => ?_) J K
  · have hc : Continuous (perturbationDeriv P hA hC ht hd) :=
      (LipschitzWith.of_dist_le_mul (K := perturbationBound P C) fun J J' => by
        simpa only [dist_eq_norm] using norm_perturbationDeriv_sub_le hA hC ht hd J J').continuous
    exact ((hc.comp continuous_fst).clm_apply continuous_snd).norm
  · exact (((SeibergWitten.jetValue he FormSpace ∘L jetSmul he hθ).continuous.comp
      (continuous_subtype_val.comp continuous_snd)).norm).const_mul _
  · have hw := isSmoothJet_smoothJet w
    have hv := isSmoothJet_smoothJet v
    set J := smoothJet (twistForm q) imaginaryForms he w
    set K := smoothJet (twistForm q) imaginaryForms he v
    have h1 : formSize (components fun x => θ x • v.1 x) = fun x => ‖θ x‖ₑ *
        formSize (components v.1) x := funext fun x => by
      simp [formSize, components, Finset.mul_sum, enorm_smul]
    have h2 : eLpNorm (variationDeriv P A w.1 v.1) 2 (frameVolume e) ≤
        4 * P.majorant.bound * eLpNorm (fun x => θ x • v.1 x) 2 (frameVolume e) := by
      refine (eLpNorm_mono_enorm (g := P.majorant.toFun (formSize (components fun x => θ x • v.1 x)))
        fun x => ?_).trans ?_
      · refine (enorm_variationDeriv_le hA hw.isConnection hv.isConnection x).trans_eq ?_
        rw [enorm_eq_self]
        refine congrFun (hL _ _ fun y hy => ?_) x
        rw [h1]
        simp [hθL y hy]
      · refine (P.majorant.eLpNorm_le ?_ one_le_two).trans
          ((mul_le_mul_right (eLpNorm_formSize_le _ 2 _) _).trans_eq (by ring))
        exact Finset.measurable_fun_sum _ fun i _ => ((PiLp.continuous_apply 2 _ i).comp
          (hθ.contMDiff.continuous.smul hv.contMDiff.continuous)).enorm.measurable
    have h3 : (fun x => θ x • v.1 x) =ᵐ[frameVolume e]
        SeibergWitten.jetValue he FormSpace (jetSmul he hθ K.1) := by
      filter_upwards [SeibergWitten.coeFn_jetValue he (jetSmul he hθ K.1),
        coeFn_jetSmul he hθ K.1, hv.ae_eq] with x h3 h4 h5
      rw [h3, h4, h5]
    rw [eLpNorm_congr_ae h3, ← eLpNorm_congr_ae (coeFn_perturbationDeriv hA hC ht hd hw hv)] at h2
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) (Lp.eLpNorm_ne_top _)) h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.coe_toReal,
      ← Lp.norm_def, ← Lp.norm_def] at h4

omit [Fintype G] in
/-- **The derivative of a perturbation** is a limit of operators of finite rank. -/
theorem perturbationDeriv_mem_approximable (hP : P.HasCompactDomain)
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    perturbationDeriv P hA hC ht hd J ∈
      approximable (TwistedJets (twistForm q) imaginaryForms he)
        (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) := by
  obtain ⟨L, hLc, hL⟩ := hP
  obtain ⟨θ, hθ, hθc, hθL⟩ := exists_isBoundedCutoff he hLc
  have hS : IsCompactOperator (SeibergWitten.jetValue he FormSpace ∘L jetSmul he hθ ∘L
      (twistedJets (twistForm q) imaginaryForms he).subtypeL) :=
    (isCompactOperator_jetValue_jetSmul (V := FormSpace) (he := he) hθ hθc).comp_clm _
  exact mem_approximable_of_isCompactOperator (isCompactOperator_of_norm_le hS
    (norm_perturbationDeriv_apply_le_jetSmul hA ht hC hd hθ hθL hL J))

/-- **The linearised equation is almost complex linear.** -/
theorem isAlmostComplex_sliceDeriv (hP : P.HasCompactDomain) (hτ : IsExhaustion e τ)
    {s : M → ℍ[ℝ]} (hs : IsComplexField he G s)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    IsAlmostComplex (leftJets ht hs) (leftLp q hs) (sliceDeriv P ht hA hm hC hd J) := by
  refine (isAlmostComplex_deformation ht hs (fun i => (hA i).1.continuous)
    (coeFn_deformationOperator ht hA hm)).of_sub_mem ?_
  have h := bracketMap_mem_approximable hτ ht hC J
  rw [sliceDeriv, add_assoc, add_sub_cancel_left]
  exact add_mem (Submodule.smul_mem _ _ (add_mem h.1 h.2))
    (perturbationDeriv_mem_approximable hA ht hC hd hP J)

end Perturbation

end FurtherProofs.PropertyP
