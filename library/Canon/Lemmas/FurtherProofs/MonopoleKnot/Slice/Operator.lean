/-
The extended Hessian of the Chern-Simons-Dirac functional as an operator on smooth sections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFields
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Orbits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Symbol
import Canon.Lemmas.SeibergWitten.Generic.Coefficients

/-!
# The extended Hessian as an operator

The extended Hessian at a smooth pair takes smooth triples to smooth ones and is linear, so it is an
operator on the smooth sections of the pairs of spinors.  On a closed manifold it is symmetric if
the perturbation is a gradient.

## Main definition

* `FurtherProofs.MonopoleKnot.sliceOperator`: the operator.

## Main results

* `FurtherProofs.MonopoleKnot.fieldInner_orbitDirection`: the adjoint of the infinitesimal action
  of the gauge group.
* `FurtherProofs.MonopoleKnot.isSymmetric_sliceOperator`: the operator is symmetric.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction spinorSMul)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x : MonopoleFloer.Field Y}

/-- A smooth triple `(ξ, b, ψ)`. -/
def IsSmoothExtended {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    (w : Extended Y) : Prop :=
  ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w.1 ∧ IsSmoothField w.2

section Smooth

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The triple of a smooth section is smooth. -/
theorem isSmoothExtended_symm {v : Y → SpinorPair}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ v) : IsSmoothExtended (extendedSection.symm v) :=
  ⟨(ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ ∘L ContinuousLinearMap.snd ℝ ℍ[ℝ]
      ((Fin 3 → ℝ) × ℝ) ∘L valueTriple).contMDiff.comp hv,
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ ∘L ContinuousLinearMap.snd ℝ ℍ[ℝ]
      ((Fin 3 → ℝ) × ℝ) ∘L valueTriple).contMDiff.comp hv,
    (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hv⟩

/-- The section of a smooth triple is smooth. -/
theorem contMDiff_extendedSection {w : Extended Y} (hw : IsSmoothExtended w) :
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (extendedSection w) := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞
      fun y => ((-2 : ℝ) • w.2.2 y, -w.2.1 y, -4 * w.1 y) :=
    (((-2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hw.2.2).prodMk_space
      (hw.2.1.neg.prodMk_space (contMDiff_const.mul hw.1))
  refine (tripleValue.contMDiff.comp h1).congr fun y => ?_
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · simp only [extendedSection_apply, Function.comp_apply, tripleValue_apply, Quaternion.coe_mul,
      ← neg_one_smul ℝ (w.2.1 y), SeibergWitten.imQ_smul, Quaternion.coe_mul_eq_smul]
    module
  · simp [extendedSection_apply, tripleValue_apply, smul_smul]

end Smooth

section Linear

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : IsSmoothMap q)
  (hx : IsSmoothField x) {w w' : Extended Y} (hw : IsSmoothExtended w)

include hn hq hx hw

/-- The extended Hessian takes smooth triples to smooth ones. -/
theorem isSmoothExtended_pairHessian : IsSmoothExtended (pairHessian he u q x w) := by
  refine ⟨(contMDiff_const.mul (ContMDiff.sum fun i _ => (contMDiff_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he i) (contMDiff_pi_space.1 hw.2.1 i)).add
      ((contMDiff_frameDivergence he i).mul (contMDiff_pi_space.1 hw.2.1 i)))).add
        ((contDiff_inner (𝕜 := ℝ) (E := ℍ[ℝ]) (n := ∞)).contMDiff.comp
          ((contMDiff_spinorSMul hn contMDiff_const hx.2).prodMk_space hw.2.2)), ?_⟩
  have h1 := isSmoothField_fieldDerivative (isSmoothMap_gradient hn hq) hx hw.2
  have h2 := isSmoothField_orbitDirection hw.1 hn hx
  exact ⟨h1.1.add h2.1, h1.2.add h2.2⟩

/-- The extended Hessian is additive. -/
theorem pairHessian_add (hw' : IsSmoothExtended w') :
    pairHessian he u q x (w + w') = pairHessian he u q x w + pairHessian he u q x w' := by
  have hd : ∀ {f g : Y → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
      ∀ k y, frameDeriv e k (fun z => f z + g z) y = frameDeriv e k f y + frameDeriv e k g y :=
    fun hf hg k y => frameDeriv_fun_add e k (hf.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp))
  refine Prod.ext (funext fun y => ?_) ?_
  · simp only [pairHessian, orbitAdjoint, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      hd (contMDiff_pi_space.1 hw.2.1 _) (contMDiff_pi_space.1 hw'.2.1 _), inner_add_right,
      Fin.sum_univ_three]
    ring
  · show fieldDerivative (gradient he u q) ![w.2 + w'.2] x + orbitDirection he u x (w.1 + w'.1) =
      fieldDerivative (gradient he u q) ![w.2] x + orbitDirection he u x w.1 +
        (fieldDerivative (gradient he u q) ![w'.2] x + orbitDirection he u x w'.1)
    have h1 : orbitDirection he u x (w.1 + w'.1) =
        orbitDirection he u x w.1 + orbitDirection he u x w'.1 := by
      refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
      · exact (congrArg _ (hd hw.1 hw'.1 k y)).trans (mul_add _ _ _)
      · exact add_smul _ _ _
    rw [(isSmoothMap_gradient hn hq).fieldDerivative_add hx hw.2 hw'.2, h1]
    abel

/-- The extended Hessian is homogeneous. -/
theorem pairHessian_smul (c : ℝ) :
    pairHessian he u q x (c • w) = c • pairHessian he u q x w := by
  have hd : ∀ {f : Y → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      ∀ k y, frameDeriv e k (fun z => c * f z) y = c * frameDeriv e k f y :=
    fun hf k y => frameDeriv_clm_apply e k (c • ContinuousLinearMap.id ℝ ℝ)
      (hf.mdifferentiableAt (by simp))
  refine Prod.ext (funext fun y => ?_) ?_
  · simp only [pairHessian, orbitAdjoint, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      hd (contMDiff_pi_space.1 hw.2.1 _), real_inner_smul_right, Fin.sum_univ_three]
    ring
  · show fieldDerivative (gradient he u q) ![c • w.2] x + orbitDirection he u x (c • w.1) =
      c • (fieldDerivative (gradient he u q) ![w.2] x + orbitDirection he u x w.1)
    have h1 : orbitDirection he u x (c • w.1) = c • orbitDirection he u x w.1 := by
      refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
      · exact (congrArg _ (hd hw.1 k y)).trans (mul_left_comm _ _ _)
      · exact mul_smul _ _ _
    rw [(isSmoothMap_gradient hn hq).fieldDerivative_smul hx hw.2, h1, smul_add]

end Linear

section Operator

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : IsSmoothMap q)
  (hx : IsSmoothField x)

/-- The extended Hessian at the smooth pair `x` as an operator on the smooth sections. -/
def sliceOperator : Module.End ℝ (FrameFields he SpinorPair) where
  toFun v := .mk he (extendedSection (pairHessian he u q x (extendedSection.symm v)))
    (contMDiff_extendedSection (isSmoothExtended_pairHessian hn hq hx
      (isSmoothExtended_symm v.contMDiff)))
  map_add' v w := FrameFields.ext' (by
    have hv := isSmoothExtended_symm v.contMDiff
    have hw := isSmoothExtended_symm w.contMDiff
    simp only [FrameFields.coe_mk, FrameFields.coe_add, map_add, pairHessian_add hn hq hx hv hw])
  map_smul' c v := FrameFields.ext' (by
    have hv := isSmoothExtended_symm v.contMDiff
    simp only [FrameFields.coe_mk, FrameFields.coe_smul, map_smul, pairHessian_smul hn hq hx hv,
      RingHom.id_apply])

/-- The value of the operator. -/
theorem coe_sliceOperator (v : FrameFields he SpinorPair) : ⇑(sliceOperator hn hq hx v) =
    extendedSection (pairHessian he u q x (extendedSection.symm v)) :=
  rfl

end Operator

/-- The scalar product of two triples as sections. -/
theorem inner_extendedSection {Y : Type*} (w w' : Extended Y) (y : Y) :
    ⟪extendedSection w y, extendedSection w' y⟫ = w.1 y * w'.1 y +
      (⟪w.2.2 y, w'.2.2 y⟫ + 1 / 4 * ∑ k, w.2.1 y k * w'.2.1 y k) := by
  rw [WithLp.prod_inner_apply, Quaternion.inner_def (extendedSection w y).ofLp.1]
  simp [extendedSection_apply, Fin.sum_univ_three, SeibergWitten.imQ_re, SeibergWitten.imQ_imI,
    SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK]
  ring

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

/-- **The adjoint of the infinitesimal action** of the gauge group. -/
theorem fieldInner_orbitDirection (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hx : IsSmoothField x) {h : MonopoleFloer.Field Y} (hh : IsSmoothField h) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    fieldInner e (orbitDirection he u x f) h =
      ∫ y, f y * orbitAdjoint he u x h y ∂frameVolume e := by
  obtain ⟨h1, h2⟩ := integral_sum_frameDeriv_mul_eq_neg he
    (fun i => (contMDiff_pi_space.1 hh.1 i).of_le (by simp)) hf
      (HasCompactSupport.of_compactSpace f)
  have i1 : Integrable (fun y => f y * ⟪spinorSMul (direction he u y) Complex.I (x.2 y), h.2 y⟫)
      (frameVolume e) := integrable_frameVolume he (hf.continuous.mul
    ((contMDiff_spinorSMul hn contMDiff_const hx.2).continuous.inner hh.2.continuous))
  have i2 : Integrable (fun y => f y * ∑ i, (frameDeriv e i (fun z => h.1 z i) y +
      frameDivergence he i y * h.1 y i)) (frameVolume e) :=
    integrable_frameVolume he (hf.continuous.mul (continuous_finsetSum _ fun i _ =>
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i)
        (contMDiff_pi_space.1 hh.1 i)).continuous.add
          ((contMDiff_frameDivergence he i).continuous.mul
            (contMDiff_pi_space.1 hh.1 i).continuous)))
  have e1 := integral_add i1 (h1.const_mul (-(1 / 2)))
  have e2 := integral_add i1 (i2.const_mul (1 / 2))
  rw [integral_const_mul, h2] at e1
  rw [integral_const_mul] at e2
  refine ((integral_congr_ae (ae_of_all _ fun y => ?_)).trans (e1.trans ?_)).trans
    (e2.symm.trans (integral_congr_ae (ae_of_all _ fun y => ?_)))
  · simp only [orbitDirection, real_inner_smul_left, Fin.sum_univ_three]
    ring
  · ring
  · simp only [orbitAdjoint]
    ring

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : IsSmoothMap q)
  (hx : IsSmoothField x)

include hn hq hx in
/-- The quadratic form of the extended Hessian. -/
theorem integral_inner_pairHessian {w w' : Extended Y} (hw : IsSmoothExtended w)
    (hw' : IsSmoothExtended w') :
    ∫ y, ⟪extendedSection (pairHessian he u q x w) y, extendedSection w' y⟫ ∂frameVolume e =
      ∫ y, w'.1 y * orbitAdjoint he u x w.2 y ∂frameVolume e +
        ∫ y, w.1 y * orbitAdjoint he u x w'.2 y ∂frameVolume e +
          fieldInner e (fieldDerivative (gradient he u q) ![w.2] x) w'.2 := by
  have hK := isSmoothExtended_pairHessian hn hq hx hw
  have hD := isSmoothField_fieldDerivative (isSmoothMap_gradient hn hq) hx hw.2
  have i1 : Integrable (fun y => w'.1 y * (pairHessian he u q x w).1 y) (frameVolume e) :=
    integrable_frameVolume he (hw'.1.continuous.mul hK.1.continuous)
  have e1 := integral_add i1 (integrable_frameVolume he (continuous_fieldInner hK.2 hw'.2))
  refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans (e1.trans ?_)
  · simp only [inner_extendedSection]
    ring
  · have e2 := fieldInner_add_left he hD (isSmoothField_orbitDirection hw.1 hn hx) hw'.2
    rw [fieldInner_orbitDirection hn hx hw'.2 hw.1] at e2
    rw [add_assoc, add_comm (∫ y, w.1 y * _ ∂_), ← e2]
    rfl

/-- **The extended Hessian is symmetric.** -/
theorem isSymmetric_sliceOperator {L : MonopoleFloer.Field Y → ℝ}
    (hL : IsGradientOf e L (gradient he u q)) :
    (sliceOperator hn hq hx).IsSymmetric := fun v w => by
  have hv := isSmoothExtended_symm v.contMDiff
  have hw := isSmoothExtended_symm w.contMDiff
  have h1 := integral_inner_pairHessian hn hq hx hv hw
  have h2 := integral_inner_pairHessian hn hq hx hw hv
  rw [hL.fieldInner_fieldDerivative he (isSmoothMap_gradient hn hq) hx hw.2 hv.2, add_comm
    (∫ y, _ ∂_), ← h1, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h2
  rw [FrameFields.inner_def, FrameFields.inner_def]
  exact h2.symm.trans (integral_congr_ae (ae_of_all _ fun y => real_inner_comm _ _))

end FurtherProofs.MonopoleKnot
