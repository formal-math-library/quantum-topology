/-
The derivative of the equation with time away from the origin.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SecondOrder
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.BracketComm
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.BasePoint

/-!
# The equation with time near a solution

The equation with time is of class `C²` if the coefficients of the perturbations are.  At a zero its
derivative differs from the linearised equation at the corresponding connection only in the gauge
fixing, that is in the first component.

## Main results

* `FurtherProofs.PropertyP.contDiff_two_pathMap`: the equation is of class `C²`.
* `FurtherProofs.PropertyP.inner_fderiv_pathMap`: its derivative, paired with forms without first
  component.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} [BoundarylessManifold I M]
  {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]} {C : ℝ≥0} (ht : IsTwist e q)
  (hA : IsConnection I q A) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- Forms without first component do not see the order in the bracket. -/
theorem inner_bracketMap_comm {w : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hw : ∀ᵐ x ∂frameVolume e, w.1 x 0 = 0) (J K : TwistedJets (twistForm q) imaginaryForms he) :
    ⟪w, bracketMap hC ht J K⟫ = ⟪w, bracketMap hC ht K J⟫ := by
  have h1 : ∀ F : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e),
      ⟪w, F⟫ = ⟪w.1, F.1⟫ := fun F => rfl
  rw [h1, h1, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hw, coeFn_bracketMap hC ht J K, coeFn_bracketMap hC ht K J] with x h2 h3 h4
  simp only [h3, h4, PiLp.inner_apply, Fin.sum_univ_succ (n := 3), h2, inner_zero_left,
    formBracket_apply_succ_comm]

variable {κ Λ : Type*} [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Λ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
  (hP : IsPerturbationPath P Q c) [SigmaCompactSpace M] [T2Space M] [Fintype G]
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (t : Λ)

/-- **The equation with time is of class `C²`** if the coefficients are. -/
theorem contDiff_two_pathMap (h2 : ∀ m, ContDiff ℝ 2 (c m)) :
    ContDiff ℝ 2 (pathMap hP ht hA hC hd hm t) := by
  have h3 : ∀ m, ContDiff ℝ 2 fun x : Λ × TwistedJets (twistForm q) imaginaryForms he =>
      c m (t + x.1) := fun m => (h2 m).comp (contDiff_const.add contDiff_fst)
  exact ((contDiff_two_sliceMap hA hC ht hd hm).comp contDiff_snd).add (ContDiff.sum fun m _ =>
    ((h3 m).sub contDiff_const).smul
      (((contDiff_two_perturbationMap hA hC ht hd).comp contDiff_snd).add contDiff_const))

/-- The derivative of the equation with time. -/
private theorem hasFDerivAt_pathMap_add
    (x : Λ × TwistedJets (twistForm q) imaginaryForms he) :
    HasFDerivAt (pathMap hP ht hA hC hd hm t) (sliceDeriv (P t) ht hA hm hC hd x.2 ∘L .snd ℝ Λ _ +
      ∑ m, ((c m (t + x.1) - c m t) • (perturbationDeriv (Q m) hA hC ht hd x.2 ∘L .snd ℝ Λ _) +
        (fderiv ℝ (c m) (t + x.1) ∘L .fst ℝ Λ _).smulRight (perturbationMap (Q m) hA hC ht hd x.2 +
          perturbationForm hA (hP.support_ne_top m)))) x := by
  have h1 := (hasFDerivAt_sliceMap (P := P t) ht hA hm hC hd x.2).comp x hasFDerivAt_snd
  refine h1.add (HasFDerivAt.fun_sum fun m _ => ?_)
  have h2 : HasFDerivAt (fun x : Λ × TwistedJets (twistForm q) imaginaryForms he => c m (t + x.1))
      (fderiv ℝ (c m) (t + x.1) ∘L .fst ℝ Λ _) x :=
    ((hP.contDiff m).differentiable one_ne_zero (t + x.1)).hasFDerivAt.comp x
      (hasFDerivAt_fst.const_add t)
  have h3 := (hasFDerivAt_perturbationMap (P := Q m) hA hC ht hd x.2).comp x hasFDerivAt_snd
  exact (h2.sub_const (c m t)).smul (h3.add_const (perturbationForm hA (hP.support_ne_top m)))

/-- **The derivative of the equation with time and the linearised equation** have the same pairing
with forms without first component. -/
theorem inner_fderiv_pathMap {w : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hw : ∀ᵐ x ∂frameVolume e, w.1 x 0 = 0)
    (x v : Λ × TwistedJets (twistForm q) imaginaryForms he) :
    ⟪w, fderiv ℝ (pathMap hP ht hA hC hd hm t) x v⟫ =
      ⟪w, pathDerivNear ht hA hC hd hP hm t x v⟫ := by
  have h1 : fderiv ℝ (pathMap hP ht hA hC hd hm t) x v =
      pathDerivNear ht hA hC hd hP hm t x v +
        (1 / 2 : ℝ) • (bracketMap hC ht v.2 x.2 - bracketMap hC ht x.2 v.2) := by
    rw [(hasFDerivAt_pathMap_add ht hA hC hd hP hm t x).fderiv]
    simp only [sliceDeriv, pathDerivNear, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.flip_apply, Finset.sum_add_distrib, smul_add]
    module
  rw [h1, inner_add_right, inner_smul_right, inner_sub_right, inner_bracketMap_comm ht hC hw,
    sub_self, mul_zero, add_zero]

end FurtherProofs.PropertyP
