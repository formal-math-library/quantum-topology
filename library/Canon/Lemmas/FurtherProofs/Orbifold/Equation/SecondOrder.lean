/-
The equation of anti-self-duality is of class `C²` on one-forms of class `L²_1`, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SecondDifference
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.TripleProduct

/-!
# The equation over orbifolds is of class `C²`

The second differences of the derivative of a perturbation are products of three averages.  The
averages of forms of class `L²_1` lie in `L⁶`, so a perturbation is a map of class `C²` from forms
of class `L²_1` to `L²`, and so is the equation of anti-self-duality.

## Main results

* `FurtherProofs.Orbifold.Perturbation.contDiff_two_jetMap`,
  `FurtherProofs.Orbifold.Perturbation.contDiff_two_sliceMap`.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold
open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryBracket toForm)
open FurtherProofs.PropertyP (FormSpace)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.Orbifold.Perturbation

private theorem norm_le_mul_mul {X V N : Type*} [NormedAddCommGroup X] [NormedAddCommGroup V]
    [MeasurableSpace N] {μ : Measure N} {f : Lp V 2 μ} {x y z : X} {b : ℝ≥0}
    (h : eLpNorm f 2 μ ≤ b * ‖x‖ₑ * ‖y‖ₑ * ‖z‖ₑ) : ‖f‖ ≤ b * ‖x‖ * ‖y‖ * ‖z‖ := by
  have h1 := ENNReal.toReal_mono (by finiteness) h
  rwa [← Lp.norm_def, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_enorm,
    toReal_enorm, toReal_enorm, ENNReal.coe_toReal] at h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace}
  {w b c v : M → ImaginaryForm 4} {J B B' K : F.imaginaryForms.jets}

/-- The averages of a form of class `L²_1` lie in `L⁶`. -/
private theorem eLpNorm_majorant_six_le [I.Boundaryless] (h : F.imaginaryForms.IsJet J.1 w) :
    eLpNorm (P.majorant.toFun fun y => ‖toForm (w y)‖ₑ) 6 T.volume ≤
      (2 * P.bound : ℝ≥0) * ‖J‖ₑ := by
  have h1 (x : M) : F.forms.orderSize 1 (fun y => toForm (w y)) x ≤
      ‖w x‖ₑ + ‖F.imaginaryForms.gradient w x‖ₑ :=
    (QuaternionBundle.isParallel_toForm (F := F)).orderSize_le (fun a => (toForm.norm_map a).le) 1
      h.isSmooth x
  have h2 : eLpNorm w 2 T.volume ≤ ‖J‖ₑ := by
    rw [← eLpNorm_congr_ae h.fst_ae_eq, ← Lp.enorm_def]
    exact WithLp.enorm_fst_le _ J.1
  have h3 : eLpNorm (F.imaginaryForms.gradient w) 2 T.volume ≤ ‖J‖ₑ := by
    rw [← eLpNorm_congr_ae h.snd_ae_eq, ← Lp.enorm_def]
    exact WithLp.enorm_snd_le _ J.1
  have h4 : eLpNorm (fun x => ‖w x‖ₑ + ‖F.imaginaryForms.gradient w x‖ₑ) 2 T.volume ≤
      ‖J‖ₑ + ‖J‖ₑ := by
    refine (eLpNorm_add_le h.isSmooth.stronglyMeasurable.enorm.aestronglyMeasurable
      h.isSmooth.stronglyMeasurable_gradient.enorm.aestronglyMeasurable one_le_two).trans ?_
    rw [eLpNorm_enorm, eLpNorm_enorm]
    exact add_le_add h2 h3
  refine (P.eLpNorm_six_le (QuaternionBundle.isConnection_toForm h.isSmooth)).trans
    ((mul_le_mul_right ((eLpNorm_mono_enorm h1).trans h4) _).trans_eq ?_)
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
  ring

variable {C : ℝ≥0} (hA : F.IsConnection A) (hC : F.imaginaryForms.IsEmbedded C)

private theorem norm_secondDifference_apply_le [I.Boundaryless] (hJ : F.imaginaryForms.IsJet J.1 w)
    (hB : F.imaginaryForms.IsJet B.1 b) (hB' : F.imaginaryForms.IsJet B'.1 c)
    (hK : F.imaginaryForms.IsJet K.1 v) :
    ‖(P.jetDeriv hA hC (J + B + B') - P.jetDeriv hA hC (J + B) - P.jetDeriv hA hC (J + B') +
      P.jetDeriv hA hC J) K‖ ≤ ((2 * P.bound) ^ 3 : ℝ≥0) * ‖B‖ * ‖B'‖ * ‖K‖ := by
  set D := fun J => P.jetDeriv hA hC J K with hD
  let f : (M → ImaginaryForm 4) → M → FormSpace := fun w y => toForm (w y)
  have hcon {J w} (h : F.imaginaryForms.IsJet J w) : F.IsConnection (f w) :=
    QuaternionBundle.isConnection_toForm h.isSmooth
  have hadd (a : M → FormSpace) (w b : M → ImaginaryForm 4) :
      (a + fun y => toForm (w y + b y)) = a + f w + f b := by
    funext y
    simp [f, add_assoc]
  have h1 : ∀ᵐ x ∂T.volume, ‖(D (J + B + B') - D (J + B) - D (J + B') + D J) x‖ₑ ≤
      P.majorant.toFun (fun y => ‖f b y‖ₑ) x * P.majorant.toFun (fun y => ‖f c y‖ₑ) x *
        P.majorant.toFun (fun y => ‖f v y‖ₑ) x := by
    filter_upwards [toForm_jetDeriv (P := P) hA hC (J := J + B + B') ((hJ.add hB).add hB') hK,
      toForm_jetDeriv (P := P) hA hC (J := J + B) (hJ.add hB) hK,
      toForm_jetDeriv (P := P) hA hC (J := J + B') (hJ.add hB') hK,
      toForm_jetDeriv (P := P) hA hC hJ hK,
      Lp.coeFn_add (D (J + B + B') - D (J + B) - D (J + B')) (D J),
      Lp.coeFn_sub (D (J + B + B') - D (J + B)) (D (J + B')),
      Lp.coeFn_sub (D (J + B + B')) (D (J + B))] with x h2 h3 h4 h5 h6 h7 h8
    have h9 := P.enorm_secondDifference_le x (hA.add (hcon hJ)) (hcon hK) (hcon hB) (hcon hB')
    rw [h6, Pi.add_apply, h7, Pi.sub_apply, h8, Pi.sub_apply]
    rw [hadd, hadd] at h2
    rw [hadd] at h3 h4
    rw [← toForm.enorm_map, map_add, map_sub, map_sub, h2, h3, h4, h5]
    exact h9
  have hm {J w} (h : F.imaginaryForms.IsJet J w) :
      AEMeasurable (P.majorant.toFun fun y => ‖f w y‖ₑ) T.volume :=
    (P.majorant.measurable (hcon h).1.stronglyMeasurable.enorm).aemeasurable
  refine norm_le_mul_mul (f := D (J + B + B') - D (J + B) - D (J + B') + D J)
    ((eLpNorm_mono_enorm_ae (g := fun x => P.majorant.toFun (fun y => ‖f b y‖ₑ) x *
      P.majorant.toFun (fun y => ‖f c y‖ₑ) x * P.majorant.toFun (fun y => ‖f v y‖ₑ) x) h1).trans ?_)
  refine (PropertyP.eLpNorm_mul_mul_le_two (hm hB) (hm hB') (hm hK)).trans ((mul_le_mul'
    (mul_le_mul' (eLpNorm_majorant_six_le hB) (eLpNorm_majorant_six_le hB'))
      (eLpNorm_majorant_six_le hK)).trans_eq ?_)
  rw [ENNReal.coe_pow]
  ring

private theorem continuous_jetDeriv : Continuous (P.jetDeriv hA hC) :=
  (LipschitzWith.of_dist_le_mul (K := P.jetBound C) fun J J' => by
    simpa only [dist_eq_norm] using norm_jetDeriv_sub_le hA hC J J').continuous

/-- The second differences of the derivative of a perturbation. -/
theorem norm_jetDeriv_secondDifference_le [I.Boundaryless] (J B B' : F.imaginaryForms.jets) :
    ‖P.jetDeriv hA hC (J + B + B') - P.jetDeriv hA hC (J + B) - P.jetDeriv hA hC (J + B') +
      P.jetDeriv hA hC J‖ ≤ ((2 * P.bound) ^ 3 : ℝ≥0) * ‖B‖ * ‖B'‖ := by
  have hc := continuous_jetDeriv (P := P) hA hC
  have hd := F.imaginaryForms.denseRange_smoothJet
  refine hd.induction_on₃ (p := fun J B B' => ‖P.jetDeriv hA hC (J + B + B') -
    P.jetDeriv hA hC (J + B) - P.jetDeriv hA hC (J + B') + P.jetDeriv hA hC J‖ ≤
      ((2 * P.bound) ^ 3 : ℝ≥0) * ‖B‖ * ‖B'‖) (isClosed_le (by fun_prop) (by fun_prop))
    (fun w b c => ?_) J B B'
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun K => ?_
  refine hd.induction_on K (isClosed_le (by fun_prop) (by fun_prop)) fun v => ?_
  exact norm_secondDifference_apply_le hA hC (MetricBundle.isJet_smoothJet w)
    (MetricBundle.isJet_smoothJet b) (MetricBundle.isJet_smoothJet c)
    (MetricBundle.isJet_smoothJet v)

/-- **Perturbations are of class `C²`** on forms of class `L²_1`. -/
theorem contDiff_two_jetMap [I.Boundaryless] : ContDiff ℝ 2 (P.jetMap hA hC) := by
  obtain ⟨D, hD, hDlip⟩ := PropertyP.exists_hasFDerivAt_of_secondDifference
    (continuous_jetDeriv hA hC) (NNReal.coe_nonneg _)
    (norm_jetDeriv_secondDifference_le (P := P) hA hC)
  have hDc : Continuous D := (LipschitzWith.of_dist_le_mul (K := (2 * P.bound) ^ 3)
    fun J J' => by simpa only [dist_eq_norm] using hDlip J J').continuous
  have h1 : ContDiff ℝ 1 (P.jetDeriv hA hC) := contDiff_one_iff_hasFDerivAt.2 ⟨D, hDc, hD⟩
  exact contDiff_succ_iff_hasFDerivAt.2 ⟨_, h1, hasFDerivAt_jetMap hA hC⟩

/-- **The equation is of class `C²`** on forms of class `L²_1`. -/
theorem contDiff_two_sliceMap [I.Boundaryless] (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) :
    ContDiff ℝ 2 (P.sliceMap hA hb hC) :=
  ((F.deformationOperator hA hb).contDiff.add (((MetricBundle.jetProduct hC
    imaginaryBracket).contDiff.clm_apply contDiff_id).const_smul (1 / 2 : ℝ))).add
      (contDiff_two_jetMap hA hC)

end FurtherProofs.Orbifold.Perturbation
