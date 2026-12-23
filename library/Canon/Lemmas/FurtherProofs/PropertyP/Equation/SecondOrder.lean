/-
The equation of anti-self-duality on forms of class `L²_1` is of class `C²`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SecondDifference
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.TripleProduct

/-!
# The equation is of class `C²`

The second differences of the derivative of a perturbation are products of three averages.  The
averages of forms of class `L²_1` lie in `L⁶`, so a perturbation is a map of class `C²` from forms
of class `L²_1` to `L²`, and so is the equation of anti-self-duality.

## Main results

* `FurtherProofs.PropertyP.contDiff_two_perturbationMap`,
  `FurtherProofs.PropertyP.contDiff_two_sliceMap`.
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
  {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]} {w b c v : M → FormSpace}

/-- The second differences of the derivative of the variation. -/
theorem enorm_variationDeriv_secondDifference_le (hA : IsConnection I q A)
    (hw : IsConnection I q (components w)) (hb : IsConnection I q (components b))
    (hc : IsConnection I q (components c)) (hv : IsConnection I q (components v)) (x : M) :
    ‖(variationDeriv P A (w + b + c) v - variationDeriv P A (w + b) v -
        variationDeriv P A (w + c) v + variationDeriv P A w v) x‖ₑ ≤
      P.majorant.toFun (formSize (components b)) x * P.majorant.toFun (formSize (components c)) x *
        P.majorant.toFun (formSize (components v)) x := by
  have h : (variationDeriv P A (w + b + c) v - variationDeriv P A (w + b) v -
        variationDeriv P A (w + c) v + variationDeriv P A w v) x =
      selfDualForm (P.deriv (A + components w + components b + components c) (components v) -
        P.deriv (A + components w + components b) (components v) -
        P.deriv (A + components w + components c) (components v) +
        P.deriv (A + components w) (components v)) x := by
    simp only [variationDeriv, Pi.sub_apply, Pi.add_apply, selfDualForm_sub, selfDualForm_add,
      components_add, add_assoc]
  rw [h]
  exact (enorm_selfDualForm_le _ _).trans
    (P.formSize_secondDifference_le x (hA.add hw) hv hb hc)

variable [BoundarylessManifold I M] {he : IsLocalFrameOn I E ∞ e univ} {C : ℝ≥0}
  {J B B' K : TwistedJets (twistForm q) imaginaryForms he}

/-- The size of the jet of a form. -/
theorem IsSmoothJet.eLpNorm_jetSize_le (h : IsSmoothJet J w) :
    eLpNorm (jetSize e (components w)) 2 (frameVolume e) ≤ 20 * ‖J‖ₑ := by
  have h1 : ∀ᵐ x ∂frameVolume e, jetSize e (components w) x ≤ 20 * ‖J.1.1 x‖ₑ := by
    filter_upwards [h.ae_eq] with x hx
    have h2 : ∀ k, formSize (fun j => frameDeriv e k (components w j)) x ≤
        4 * ‖frameDeriv e k w x‖ₑ := fun k => by
      refine le_trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
        (formSize_components_le (frameDeriv e k w) x)
      exact congrArg _ (frameDeriv_clm_apply e k (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) j)
        (h.contMDiff.mdifferentiableAt (by simp)))
    have h3 : ‖w x‖ₑ ≤ ‖J.1.1 x‖ₑ := by
      rw [hx, ← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_fst_le (w x, fun i => frameDeriv e i w x))
    have h4 : ∀ k, ‖frameDeriv e k w x‖ₑ ≤ ‖J.1.1 x‖ₑ := fun k => by
      rw [hx, ← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_le_pi_norm (fun i => frameDeriv e i w x) k).trans
        (norm_snd_le (w x, fun i => frameDeriv e i w x)))
    calc jetSize e (components w) x ≤ 4 * ‖J.1.1 x‖ₑ + ∑ _ : Fin 4, 4 * ‖J.1.1 x‖ₑ :=
          add_le_add ((formSize_components_le w x).trans (mul_le_mul_right h3 _))
            (Finset.sum_le_sum fun k _ => (h2 k).trans (mul_le_mul_right (h4 k) _))
      _ = 20 * ‖J.1.1 x‖ₑ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := 20) (g := J.1.1) ?_ 2).trans ?_
  · filter_upwards [h1] with x hx
    simpa using hx
  · rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_ofNat]
    exact mul_le_mul_right (Lp.enorm_def J.1.1).ge _

/-- The averages of a form of class `L²_1` lie in `L⁶`. -/
theorem IsSmoothJet.eLpNorm_majorant_six_le (h : IsSmoothJet J w) :
    eLpNorm (P.majorant.toFun (formSize (components w))) 6 (frameVolume e) ≤
      (20 * P.bound : ℝ≥0) * ‖J‖ₑ := by
  refine (P.eLpNorm_six_le h.isConnection).trans
    ((mul_le_mul_right h.eLpNorm_jetSize_le _).trans_eq ?_)
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
  ring

variable (hA : IsConnection I q A) (hC : IsEmbedded he q C) (ht : IsTwist e q)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

private theorem norm_secondDifference_apply_le (hJ : IsSmoothJet J w) (hB : IsSmoothJet B b)
    (hB' : IsSmoothJet B' c) (hK : IsSmoothJet K v) :
    ‖(perturbationDeriv P hA hC ht hd (J + B + B') - perturbationDeriv P hA hC ht hd (J + B) -
      perturbationDeriv P hA hC ht hd (J + B') + perturbationDeriv P hA hC ht hd J) K‖ ≤
        ((20 * P.bound) ^ 3 : ℝ≥0) * ‖B‖ * ‖B'‖ * ‖K‖ := by
  set D := fun J => perturbationDeriv P hA hC ht hd J K with hD
  have hv : ∀ {J w}, IsSmoothJet J w → (D J).1 =ᵐ[frameVolume e] variationDeriv P A w v :=
    fun h => coeFn_perturbationDeriv hA hC ht hd h hK
  have h1 : (D (J + B + B') - D (J + B) - D (J + B') + D J).1 =ᵐ[frameVolume e]
      variationDeriv P A (w + b + c) v - variationDeriv P A (w + b) v -
        variationDeriv P A (w + c) v + variationDeriv P A w v := by
    filter_upwards [hv ((hJ.add hB).add hB'), hv (hJ.add hB), hv (hJ.add hB'), hv hJ,
      Lp.coeFn_add ((D (J + B + B')).1 - (D (J + B)).1 - (D (J + B')).1) (D J).1,
      Lp.coeFn_sub ((D (J + B + B')).1 - (D (J + B)).1) (D (J + B')).1,
      Lp.coeFn_sub (D (J + B + B')).1 (D (J + B)).1] with x h1 h2 h3 h4 h5 h6 h7
    refine h5.trans ?_
    simp only [Pi.add_apply, Pi.sub_apply, h6, h7, h1, h2, h3, h4]
  have hm : ∀ {J : TwistedJets (twistForm q) imaginaryForms he} {w}, IsSmoothJet J w →
      AEMeasurable (P.majorant.toFun (formSize (components w))) (frameVolume e) := fun h => by
    refine (P.majorant.measurable ?_).aemeasurable
    exact Finset.measurable_fun_sum _ fun i _ => (h.isConnection i).1.continuous.enorm.measurable
  have h2 : eLpNorm (D (J + B + B') - D (J + B) - D (J + B') + D J).1 2 (frameVolume e) ≤
      ((20 * P.bound) ^ 3 : ℝ≥0) * ‖B‖ₑ * ‖B'‖ₑ * ‖K‖ₑ := by
    rw [eLpNorm_congr_ae h1]
    refine (eLpNorm_mono_enorm (g := fun x => P.majorant.toFun (formSize (components b)) x *
      P.majorant.toFun (formSize (components c)) x * P.majorant.toFun (formSize (components v)) x)
        fun x => enorm_variationDeriv_secondDifference_le hA hJ.isConnection hB.isConnection
          hB'.isConnection hK.isConnection x).trans ?_
    refine (eLpNorm_mul_mul_le_two (hm hB) (hm hB') (hm hK)).trans ((mul_le_mul' (mul_le_mul'
      hB.eLpNorm_majorant_six_le hB'.eLpNorm_majorant_six_le)
        hK.eLpNorm_majorant_six_le).trans_eq ?_)
    rw [ENNReal.coe_pow]
    ring
  have h3 := ENNReal.toReal_mono (by finiteness) h2
  rw [← Lp.norm_def, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_enorm,
    toReal_enorm, toReal_enorm, ENNReal.coe_toReal] at h3
  exact h3

/-- The second differences of the derivative of a perturbation. -/
theorem norm_perturbationDeriv_secondDifference_le
    (J B B' : TwistedJets (twistForm q) imaginaryForms he) :
    ‖perturbationDeriv P hA hC ht hd (J + B + B') - perturbationDeriv P hA hC ht hd (J + B) -
      perturbationDeriv P hA hC ht hd (J + B') + perturbationDeriv P hA hC ht hd J‖ ≤
        ((20 * P.bound) ^ 3 : ℝ≥0) * ‖B‖ * ‖B'‖ := by
  have hc : Continuous (perturbationDeriv P hA hC ht hd) :=
    (LipschitzWith.of_dist_le_mul (K := perturbationBound P C) fun J J' => by
      simpa only [dist_eq_norm] using norm_perturbationDeriv_sub_le hA hC ht hd J J').continuous
  refine hd.induction_on₃ (p := fun J B B' => ‖perturbationDeriv P hA hC ht hd (J + B + B') -
    perturbationDeriv P hA hC ht hd (J + B) - perturbationDeriv P hA hC ht hd (J + B') +
      perturbationDeriv P hA hC ht hd J‖ ≤ ((20 * P.bound) ^ 3 : ℝ≥0) * ‖B‖ * ‖B'‖)
    (isClosed_le (by fun_prop) (by fun_prop)) (fun w b c => ?_) J B B'
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun K => ?_
  refine hd.induction_on K (isClosed_le (by fun_prop) (by fun_prop)) fun v => ?_
  exact norm_secondDifference_apply_le hA hC ht hd (isSmoothJet_smoothJet w)
    (isSmoothJet_smoothJet b) (isSmoothJet_smoothJet c) (isSmoothJet_smoothJet v)

/-- **Perturbations are of class `C²`** on forms of class `L²_1`. -/
theorem contDiff_two_perturbationMap : ContDiff ℝ 2 (perturbationMap P hA hC ht hd) := by
  have hc : Continuous (perturbationDeriv P hA hC ht hd) :=
    (LipschitzWith.of_dist_le_mul (K := perturbationBound P C) fun J J' => by
      simpa only [dist_eq_norm] using norm_perturbationDeriv_sub_le hA hC ht hd J J').continuous
  obtain ⟨D, hD, hDlip⟩ := exists_hasFDerivAt_of_secondDifference hc (NNReal.coe_nonneg _)
    (norm_perturbationDeriv_secondDifference_le (P := P) hA hC ht hd)
  have hDc : Continuous D := (LipschitzWith.of_dist_le_mul (K := (20 * P.bound) ^ 3)
    fun J J' => by simpa only [dist_eq_norm] using hDlip J J').continuous
  have h1 : ContDiff ℝ 1 (perturbationDeriv P hA hC ht hd) :=
    contDiff_one_iff_hasFDerivAt.2 ⟨D, hDc, hD⟩
  exact contDiff_succ_iff_hasFDerivAt.2 ⟨_, h1, hasFDerivAt_perturbationMap hA hC ht hd⟩

/-- **The equation is of class `C²`** on forms of class `L²_1`. -/
theorem contDiff_two_sliceMap [SigmaCompactSpace M] [T2Space M] [Fintype G]
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) :
    ContDiff ℝ 2 (sliceMap P ht hA hm hC hd) :=
  ((deformationOperator ht hA hm).contDiff.add (((bracketMap hC ht).contDiff.clm_apply
    contDiff_id).const_smul (1 / 2 : ℝ))).add (contDiff_two_perturbationMap hA hC ht hd)

end FurtherProofs.PropertyP
