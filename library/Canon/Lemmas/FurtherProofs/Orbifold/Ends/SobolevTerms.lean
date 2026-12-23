/-
Terms of the linearised equation over a four-orbifold with ends in Sobolev spaces.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevBound
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevProduct
import Canon.Lemmas.FurtherProofs.SingularSigns.LimitProducts

/-!
# Terms of the linearised equation in Sobolev spaces

Over a four-orbifold with cylindrical ends the deformation operator at a connection with bounded
derivatives loses one derivative, and the derivative of a perturbation loses none.  One-forms with
`k` square integrable derivatives are bounded for `3 ≤ k`, and the brackets with them preserve the
one-forms with fewer derivatives.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.deformationOperator_mem_limitSpace`: the
  deformation operator.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.sliceDeriv_sub_mem_limitSpace`: the perturbation.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.memLp_top_jetValue`: bounds.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.jetProduct_mem_limitSpace`: **brackets.**
-/

open scoped ENNReal NNReal Topology
open MeasureTheory
open FurtherProofs.InstantonKnot
  (imaginaryBracket toForm toForm_imaginaryBracket toForm_imaginaryPart)
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {A : M → FormSpace} {C : ℝ≥0} {K L : F.imaginaryForms.jets}
  {j k m : ℕ}

section Operators

variable (hA : F.IsConnection A) (hK : ∀ m, ∃ K : ℝ≥0, ∀ x, F.forms.orderSize m A x ≤ K)
  (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)

private theorem deformationOperator_formJet (u : W.decayingForms) :
    F.deformationOperator hA hb (W.formJet u) =
      W.valueClass ⟨_, deformation_mem_decayingValues hA hK hb u⟩ := by
  refine Lp.ext ?_
  filter_upwards [toForm_deformationOperator hA hb (isJet_formJet u), toForm_valueClass (W := W)
    ⟨_, deformation_mem_decayingValues hA hK hb u⟩] with x h1 h2
  simp only [toForm_imaginaryPart (u.2.1.2 _)] at h1
  exact toForm.injective (h1.trans h2.symm)

include hK

/-- **The deformation operator loses one derivative.** -/
theorem deformationOperator_mem_limitSpace (h : K ∈ limitSpace W.formJet (W.formSize (m + 1))) :
    F.deformationOperator hA hb K ∈ limitSpace W.valueClass (W.valueSize m) := by
  obtain ⟨C, hC⟩ := hK m
  obtain ⟨D, hD⟩ := exists_orderSize_deformation_le hA hC
  exact (exists_limitSize_map_le injective_valueClass (K := D) (fun u =>
    ⟨_, deformationOperator_formJet hA hK hb u, (ENNReal.toReal_mono (ENNReal.mul_ne_top
      ENNReal.coe_ne_top (eLpNorm_orderSize_ne_top W (m + 1) u.2.2))
        (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (.of_forall fun x => hD _ u.2.1 x)
          2)).trans_eq ENNReal.toReal_mul⟩) ⟨K, h⟩).1

/-- **The derivative of a perturbation loses no derivative.** -/
theorem sliceDeriv_sub_mem_limitSpace (P : Perturbation F) (hC : F.imaginaryForms.IsEmbedded C)
    (h : ∀ u, ∃ v, P.sliceDeriv hA hb hC 0 (W.formJet u) = W.valueClass v)
    (hL : L ∈ limitSpace W.formJet (W.formSize m)) :
    P.sliceDeriv hA hb hC 0 L - F.deformationOperator hA hb L ∈
      limitSpace W.valueClass (W.valueSize m) := by
  obtain ⟨D, hD⟩ := hK m
  obtain ⟨R, hR⟩ := P.exists_eLpNorm_orderSize_deriv_le_of_le hA hD
  refine (exists_limitSize_map_le (T := P.sliceDeriv hA hb hC 0 - F.deformationOperator hA hb)
    injective_valueClass (K := R) (fun u => ?_) ⟨L, hL⟩).1
  obtain ⟨v, hv⟩ := h u
  set v' : W.decayingValues := ⟨_, deformation_mem_decayingValues hA hK hb u⟩
  have h1 := (equation_iff hA hb hC u.2.1 (isJet_formJet u) v).2 hv
  have h2 : (v - v').1 = P.deriv A u.1 := by
    show v.1 - F.deformation A u.1 = _
    rw [← h1]
    exact funext fun x => add_sub_cancel_left _ _
  refine ⟨v - v', ?_, ?_⟩
  · rw [sub_apply, hv, deformationOperator_formJet hA hK hb u, map_sub]
  · refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (eLpNorm_orderSize_ne_top W m u.2.2)) ?_).trans_eq ENNReal.toReal_mul
    rw [h2]
    exact hR _ u.2.1

end Operators

/-- **One-forms with `k` square integrable derivatives are bounded**, for `3 ≤ k`. -/
theorem memLp_top_jetValue (hk : 3 ≤ k) (hK : K ∈ limitSpace W.formJet (W.formSize k)) :
    MemLp (fun x => toForm (F.imaginaryForms.jetValue K x)) ∞ T.volume := by
  obtain ⟨u, hu⟩ := hK
  obtain ⟨c, hc⟩ := hu.exists_tendsto
  obtain ⟨S, hS⟩ := hc.bddAbove_range
  obtain ⟨C, hC⟩ := W.exists_orderSize_le_eLpNorm hk 0
  have h1 (n : ℕ) (x : M) : ‖(u n).1 x‖ ≤ C * S := by
    have h2 := (F.forms.enorm_le_orderSize 0 (u n).1 x).trans
      ((hC _ (u n).2.1.1 x).trans_eq (by rw [zero_add]))
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (eLpNorm_orderSize_ne_top W k (u n).2.2)) h2
    rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.coe_toReal] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (hS ⟨n, rfl⟩) C.coe_nonneg)
  obtain ⟨a, -, ha⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((F.imaginaryForms.jetValue.continuous.tendsto K).comp hu.tendsto)).exists_seq_tendsto_ae
  refine memLp_top_of_bound (toForm.continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable _)) (C * S) ?_
  filter_upwards [ha, ae_all_iff.2 fun n => (isJet_formJet (u (a n))).fst_ae_eq] with x h2 h3
  refine le_of_tendsto ((toForm.continuous.tendsto _).comp h2).norm (.of_forall fun n => ?_)
  refine le_trans (le_of_eq ?_) (h1 (a n) x)
  exact congrArg norm ((congrArg toForm (h3 n)).trans (toForm_imaginaryPart ((u (a n)).2.1.2 x)))

omit [T2Space M] in
/-- The bracket of two one-forms which decay. -/
private theorem formBracket_mem_decayingValues (u v : W.decayingForms) :
    (fun x => formBracket (u.1 x) (v.1 x)) ∈ W.decayingValues := by
  refine ⟨F.isParallelPairing_formBracket.isSmooth u.2.1.1 v.2.1.1, fun x =>
    PropertyP.formBracket_mem_imaginaryForms _ _, ?_⟩
  obtain ⟨δ, hδ, h⟩ := v.2.2
  refine ⟨δ, hδ, fun m => ?_⟩
  obtain ⟨C₀, h0⟩ := W.exists_orderSize_le_eLpNorm le_rfl m
  obtain ⟨C₁, h1⟩ := F.isParallelPairing_formBracket.exists_orderSize_le_mul m
    (C₀ * (eLpNorm (F.forms.orderSize (m + 3) u.1) 2 T.volume).toNNReal)
  obtain ⟨C₂, h2⟩ := h m
  refine ⟨C₁ * C₂, fun x => (h1 u.1 v.1 x u.2.1.1 v.2.1.1 ?_).trans
    ((mul_le_mul' le_rfl (h2 x)).trans_eq (by rw [ENNReal.coe_mul, mul_assoc]))⟩
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (eLpNorm_orderSize_ne_top W (m + 3) u.2.2)]
  exact h0 _ u.2.1.1 x

/-- **Brackets with one-forms with `k` square integrable derivatives**, for `3 ≤ k`, preserve the
one-forms with `j` such derivatives, for `j < k`. -/
theorem jetProduct_mem_limitSpace (hC : F.imaginaryForms.IsEmbedded C) (hk : 3 ≤ k) (hj : j < k)
    (hK : K ∈ limitSpace W.formJet (W.formSize k)) (hL : L ∈ limitSpace W.formJet (W.formSize j)) :
    MetricBundle.jetProduct hC imaginaryBracket K L ∈ limitSpace W.valueClass (W.valueSize j) := by
  obtain ⟨C₀, h0⟩ := W.exists_orderSize_le_eLpNorm hk 0
  obtain ⟨C₁, hC₁⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨R, hR⟩ := F.isParallelPairing_formBracket.exists_eLpNorm_orderSize_le_of_norm_le
    W.isEndSystem.isExhaustion hC₁ j
  refine map₂_mem_limitSpace injective_valueClass (K := R * (C₀ + 1)) (fun u v =>
    ⟨⟨_, formBracket_mem_decayingValues u v⟩, Lp.ext ?_, ?_⟩) hK hL
  · filter_upwards [MetricBundle.coeFn_jetProduct hC imaginaryBracket (W.formJet u) (W.formJet v),
      toForm_valueClass (W := W) ⟨_, formBracket_mem_decayingValues u v⟩,
      (isJet_formJet u).fst_ae_eq, (isJet_formJet v).fst_ae_eq] with x h1 h2 h3 h4
    refine toForm.injective (Eq.trans ?_ h2.symm)
    rw [h1, toForm_imaginaryBracket]
    exact congrArg₂ (fun a b => formBracket a b)
      ((congrArg toForm h3).trans (toForm_imaginaryPart (u.2.1.2 x)))
      ((congrArg toForm h4).trans (toForm_imaginaryPart (v.2.1.2 x)))
  · have hu := eLpNorm_orderSize_ne_top W k u.2.2
    have hv := eLpNorm_orderSize_ne_top W j v.2.2
    set S : ℝ≥0 := C₀ * (eLpNorm (F.forms.orderSize k u.1) 2 T.volume).toNNReal
    have hS : (S : ℝ≥0∞) = C₀ * eLpNorm (F.forms.orderSize k u.1) 2 T.volume := by
      rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hu]
    have h1 := hR S u.1 v.1 u.2.1.1 v.2.1.1 fun x => by
      rw [← ENNReal.coe_le_coe, hS]
      exact (F.forms.enorm_le_orderSize 0 u.1 x).trans ((h0 _ u.2.1.1 x).trans_eq
        (by rw [zero_add]))
    have h2 : eLpNorm (F.forms.orderSize (j + 1) u.1) 2 T.volume ≤
        eLpNorm (F.forms.orderSize k u.1) 2 T.volume :=
      eLpNorm_mono_enorm fun x => MetricBundle.orderSize_le_orderSize hj
    refine (ENNReal.toReal_mono (by finiteness)
      (h1.trans (mul_le_mul' le_rfl (mul_le_mul' (add_le_add hS.le h2) le_rfl)))).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) hu,
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, ← add_one_mul, mul_assoc,
      mul_assoc]
    rfl

end FurtherProofs.Orbifold.QuaternionBundle.Ends
