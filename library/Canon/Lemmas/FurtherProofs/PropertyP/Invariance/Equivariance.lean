/-
Gauge transformations acting on the linearised equation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Conjugation
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.FieldAlgebra
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Deformation

/-!
# Gauge transformations and the linearised equation

Conjugation by a gauge transformation with bounded derivatives is an isomorphism of the complex
spaces of twisted forms of class `L²_1` and `L²`.  It carries the deformation operator and the
derivative of a perturbation at a connection to those at the transformed connection.

## Main definitions

* `FurtherProofs.PropertyP.conjugateJets`, `FurtherProofs.PropertyP.conjugateLp`: conjugation.

## Main results

* `FurtherProofs.PropertyP.isComplexIso_conjugateJets`,
  `FurtherProofs.PropertyP.isComplexIso_conjugateLp`: complex isomorphisms.
* `FurtherProofs.PropertyP.deformationOperator_conjugateJets`,
  `FurtherProofs.PropertyP.perturbationDeriv_conjugateJets`: the linearised equation.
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
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q) (hb : ∃ C, ∀ i x, ‖frameDeriv e i u x‖ ≤ C)
  {s : M → ℍ[ℝ]}

/-- Conjugation by a gauge transformation on twisted forms of class `L²`. -/
def conjugateLp : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  twistedField (frameVolume e) _ (isBoundedField_twistForm hu hb).memLp_top
    (isTwistedField_twistForm hu)

theorem coeFn_conjugateLp (F : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) :
    (conjugateLp hu hb F).1 =ᵐ[frameVolume e] fun x => twistForm u x (F.1 x) :=
  coeFn_twistedField _ _ F

/-- **Conjugation is an isomorphism of complex spaces** on forms of class `L²`. -/
theorem isComplexIso_conjugateLp (hs : IsComplexField he G s) :
    IsComplexIso (leftLp q hs) (leftLp q hs) (conjugateLp hu hb) where
  isInvertible := isInvertible_twistedField _ _
    (isBoundedField_twistForm (inv_mem_gaugeGroup hu)
      (exists_norm_frameDeriv_inv_le hu hb)).memLp_top
    (isTwistedField_twistForm (inv_mem_gaugeGroup hu))
    (twistForm_twistForm_inv (ne_zero_of_mem_gaugeGroup hu))
    (twistForm_inv_twistForm (ne_zero_of_mem_gaugeGroup hu))
  comm := twistedField_comm _ _ _ _ fun x v => mapForm_formLeft _ (s x) v

variable {A : Fin 4 → M → ℍ[ℝ]} {P : Perturbation (I := I) e q}

include hu in
/-- Conjugation carries the variation of a perturbation along. -/
theorem variation_twistForm {w : M → FormSpace} (hA : IsConnection I q A)
    (hw : IsConnection I q (components w)) (x : M) :
    variation P (gaugeTransform e (fun y => (u y)⁻¹) A) (fun y => twistForm u y (w y)) x =
      twistForm u x (variation P A w x) := by
  have hi := inv_mem_gaugeGroup hu
  have h1 : gaugeTransform e (fun y => (u y)⁻¹) A + components (fun y => twistForm u y (w y)) =
      gaugeTransform e (fun y => (u y)⁻¹) (A + components w) := by
    funext i y
    simp only [gaugeTransform, Pi.add_apply, components, twistForm_apply, inv_inv, mul_add, add_mul]
    abel
  ext i : 1
  rw [variation, h1]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [variation, selfDualForm]
  · simp only [variation, selfDualForm, Fin.cons_succ, Pi.sub_apply, twistForm_apply,
      P.gaugeTransform i x (hA.add hw) hi, P.gaugeTransform i x hA hi, inv_inv, mul_sub, sub_mul]

variable [BoundarylessManifold I M] [T2Space M] (ht : IsTwist e q)

variable (he) in
/-- Conjugation by a gauge transformation on twisted forms of class `L²_1`. -/
def conjugateJets : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedJets (twistForm q) imaginaryForms he :=
  twistedJetMul he ht (isBoundedField_twistForm hu hb) (isTwistedField_twistForm hu)

theorem coeFn_conjugateJets (J : TwistedJets (twistForm q) imaginaryForms he) :
    (conjugateJets he hu hb ht J).1.1 =ᵐ[frameVolume e] fun x => (twistForm u x (J.1.1 x).1,
      fun i => twistForm u x ((J.1.1 x).2 i) + frameDeriv e i (twistForm u) x (J.1.1 x).1) :=
  coeFn_twistedJetMul he ht _ _ J

/-- **Conjugation is an isomorphism of complex spaces** on forms of class `L²_1`. -/
theorem isComplexIso_conjugateJets (hs : IsComplexField he G s) :
    IsComplexIso (leftJets ht hs) (leftJets ht hs) (conjugateJets he hu hb ht) where
  isInvertible := isInvertible_twistedJetMul he ht _ _
    (isBoundedField_twistForm (inv_mem_gaugeGroup hu) (exists_norm_frameDeriv_inv_le hu hb))
    (isTwistedField_twistForm (inv_mem_gaugeGroup hu))
    (twistForm_twistForm_inv (ne_zero_of_mem_gaugeGroup hu))
    (twistForm_inv_twistForm (ne_zero_of_mem_gaugeGroup hu))
  comm := twistedJetMul_comm he ht _ _ _ _ fun x v => mapForm_formLeft _ (s x) v

/-- Conjugates of smooth forms. -/
theorem IsSmoothJet.conjugate {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace}
    (h : IsSmoothJet J w) :
    IsSmoothJet (conjugateJets he hu hb ht J) fun x => twistForm u x (w x) where
  contMDiff := (contMDiff_twistForm hu).clm_apply h.contMDiff
  isCarried := ⟨fun x => (isTwistedField_twistForm hu).mem x _ (h.isCarried.mem x), fun g x => by
    rw [h.isCarried.smul, (isTwistedField_twistForm hu).smul]⟩
  ae_eq := by
    filter_upwards [coeFn_conjugateJets hu hb ht J, h.ae_eq] with x h1 h2
    rw [h1, h2]
    refine Prod.ext rfl (funext fun i => ?_)
    have h3 := frameDeriv_fun_bilin e i (ContinuousLinearMap.id ℝ (FormSpace →L[ℝ] FormSpace))
      ((contMDiff_twistForm hu).mdifferentiableAt (x := x) (by simp))
      (h.contMDiff.mdifferentiableAt (by simp))
    exact (add_comm _ _).trans h3.symm

variable {C : ℝ≥0}

/-- Conjugation carries perturbations along. -/
theorem perturbationMap_conjugateJets (hA : IsConnection I q A)
    (hA' : IsConnection I q (gaugeTransform e (fun y => (u y)⁻¹) A)) (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    perturbationMap P hA' hC ht hd (conjugateJets he hu hb ht J) =
      conjugateLp hu hb (perturbationMap P hA hC ht hd J) := by
  have hc : ∀ {B} (hB : IsConnection I q B), Continuous (perturbationMap P hB hC ht hd) :=
    fun hB => continuous_iff_continuousAt.2 fun J =>
      (hasFDerivAt_perturbationMap hB hC ht hd J).continuousAt
  refine congrFun (hd.equalizer ((hc hA').comp (conjugateJets he hu hb ht).continuous)
    ((conjugateLp hu hb).continuous.comp (hc hA)) (funext fun w => ?_)) J
  have hw := isSmoothJet_smoothJet w
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_perturbationMap (P := P) hA' hC ht hd (hw.conjugate hu hb ht),
    coeFn_conjugateLp hu hb (perturbationMap P hA hC ht hd (smoothJet _ _ he w)),
    coeFn_perturbationMap (P := P) hA hC ht hd hw] with x h1 h2 h3
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [h3, variation_twistForm hu hA hw.isConnection]

/-- **Conjugation carries the derivative of a perturbation along.** -/
theorem perturbationDeriv_conjugateJets (hA : IsConnection I q A)
    (hA' : IsConnection I q (gaugeTransform e (fun y => (u y)⁻¹) A)) (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    perturbationDeriv P hA' hC ht hd 0 (conjugateJets he hu hb ht J) =
      conjugateLp hu hb (perturbationDeriv P hA hC ht hd 0 J) := by
  set U := conjugateJets he hu hb ht
  have h1 : HasFDerivAt (perturbationMap P hA' hC ht hd ∘ U)
      (perturbationDeriv P hA' hC ht hd 0 ∘L U) 0 := by
    refine HasFDerivAt.comp 0 ?_ U.hasFDerivAt
    rw [map_zero]
    exact hasFDerivAt_perturbationMap hA' hC ht hd 0
  have h2 := (conjugateLp hu hb).hasFDerivAt.comp 0
    (hasFDerivAt_perturbationMap (P := P) hA hC ht hd 0)
  have h3 : perturbationMap P hA' hC ht hd ∘ U =
      conjugateLp hu hb ∘ perturbationMap P hA hC ht hd :=
    funext (perturbationMap_conjugateJets hu hb ht hA hA' hC hd)
  rw [h3] at h1
  exact DFunLike.congr_fun (h1.unique h2) J

variable [SigmaCompactSpace M] [Fintype G]

/-- **Conjugation carries the deformation operator along.** -/
theorem deformationOperator_conjugateJets (hA : IsConnection I q A)
    (hA' : IsConnection I q (gaugeTransform e (fun y => (u y)⁻¹) A))
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hm' : MemLp (deformationPotential he (gaugeTransform e (fun y => (u y)⁻¹) A)) ∞
      (frameVolume e)) (J : TwistedJets (twistForm q) imaginaryForms he) :
    deformationOperator ht hA' hm' (conjugateJets he hu hb ht J) =
      conjugateLp hu hb (deformationOperator ht hA hm J) := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_deformationOperator ht hA' hm' (conjugateJets he hu hb ht J),
    coeFn_conjugateJets hu hb ht J, coeFn_conjugateLp hu hb (deformationOperator ht hA hm J),
    coeFn_deformationOperator ht hA hm J] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  exact deformation_twistForm hu he A x _ _

end FurtherProofs.PropertyP
