/-
The linearised equation of a map for a target that is carried back by a diffeomorphism of space.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Naturality
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ConicTargets

/-!
# Linear problems of pulled back targets

The linearised equation of a map for a target that is carried back by a cotangent lift is that of
the lifted map for the target itself.

## Main results

* `KnotContact.FramedTarget.pullBack_boundaryFrame`, `KnotContact.FramedTarget.pullBack_potential`,
  `KnotContact.FramedTarget.pullBack_endVariation`: what the linear problem consists of.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact.FramedTarget

variable (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) {F : FramedTarget} {k : ℕ} {x : Fin k → ℝ}
  {v : ℂ → Phase}

/-- The frame of a pulled back target, in terms of the lifted points. -/
theorem inverse_pullBack_frame (y w : Phase) :
    ((F.pullBack (cotangentLift φ)).frame y).inverse w =
      (F.frame (cotangentLift φ y)).inverse (fderiv ℝ (cotangentLift φ) y w) := by
  obtain ⟨e, he⟩ := isInvertible_fderiv_cotangentLift φ y
  change ((fderiv ℝ (cotangentLift φ) y).inverse.comp (F.frame (cotangentLift φ y))).inverse w = _
  rw [← he, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv_comp]
  rfl

theorem pullBack_boundaryFrame (s : ℝ) : (F.pullBack (cotangentLift φ)).boundaryFrame v s =
    F.boundaryFrame (fun z => cotangentLift φ (v z)) s := by
  ext1 e
  change ((F.pullBack (cotangentLift φ)).frame (v s)).inverse
    ((fderiv ℝ (cotangentLift φ) (v s)).inverse (F.boundary _ e)) = _
  rw [inverse_pullBack_frame, (isInvertible_fderiv_cotangentLift φ _).self_apply_inverse]
  rfl

theorem pullBack_field {V V' : ℂ → Phase}
    (h : ∀ z ∈ puncturedHalf x, fderiv ℝ (cotangentLift φ) (v z) (V z) = V' z) :
    (F.pullBack (cotangentLift φ)).field x v V =
      F.field x (fun z => cotangentLift φ (v z)) V' := by
  funext z
  simp only [field]
  split_ifs with hz
  · rw [inverse_pullBack_frame, h z hz]
  · rfl

/-- The velocity of the scaling of covectors is carried to that of the lifted map. -/
theorem pullBack_radialField : (F.pullBack (cotangentLift φ)).radialField x v =
    F.radialField x fun z => cotangentLift φ (v z) := by
  refine pullBack_field φ fun z _ => ?_
  have h := fderiv_cotangentLift_adjoint φ (v z) (cotangentLift φ (v z)).2
  have h1 : ContinuousLinearMap.adjoint (fderiv ℝ φ (v z).1) (cotangentLift φ (v z)).2 = (v z).2 :=
    (isInvertible_adjoint_fderiv φ (v z).1).self_apply_inverse _
  rwa [h1] at h

section Smooth

variable (hv : ContDiffOn ℝ ∞ v (puncturedHalf x))
include hv

theorem fderiv_comp_lift {z : ℂ} (hz : z ∈ puncturedHalf x) (w : ℂ) :
    fderiv ℝ (cotangentLift φ) (v z) (fderivWithin ℝ v upperHalf z w) =
      fderivWithin ℝ (fun z => cotangentLift φ (v z)) upperHalf z w := by
  have hd : DifferentiableWithinAt ℝ v upperHalf z := ((hv _ hz).mono_of_mem_nhdsWithin
    (puncturedHalf_mem_nhdsWithin hz)).differentiableWithinAt (by simp)
  exact (DFunLike.congr_fun (Compactness.fderivWithin_cotangentLift_comp φ
    (uniqueDiffOn_upperHalf z hz.1) hd) w).symm

theorem pullBack_translationField : (F.pullBack (cotangentLift φ)).translationField x v =
    F.translationField x fun z => cotangentLift φ (v z) :=
  pullBack_field φ fun _ hz => fderiv_comp_lift φ hv hz 1

theorem pullBack_scalingField : (F.pullBack (cotangentLift φ)).scalingField x v =
    F.scalingField x fun z => cotangentLift φ (v z) :=
  pullBack_field φ fun z hz => fderiv_comp_lift φ hv hz z

theorem pullBack_endVariation : (F.pullBack (cotangentLift φ)).endVariation x v =
    F.endVariation x fun z => cotangentLift φ (v z) := by
  funext j z
  rw [endVariation, endVariation, pullBack_radialField, pullBack_translationField φ hv]

theorem pullBack_symmetries (n : ℕ) : (F.pullBack (cotangentLift φ)).symmetries x v n =
    F.symmetries x (fun z => cotangentLift φ (v z)) n := by
  funext i
  rw [symmetries, symmetries, pullBack_radialField, pullBack_translationField φ hv,
    pullBack_scalingField φ hv]

end Smooth

/-- **The term of order zero**, off the punctures. -/
theorem pullBack_potential (hF : F.IsComplex) (hv : ContDiffOn ℝ ∞ v (puncturedHalf x))
    (h0 : ∀ z ∈ puncturedHalf x, (v z).2 ≠ 0)
    (hol : ∀ z ∈ puncturedHalf x, fderivWithin ℝ v upperHalf z 1 +
      (F.pullBack (cotangentLift φ)).acs (v z) (fderivWithin ℝ v upperHalf z Complex.I) = 0)
    {z : ℂ} (hz : ∀ i, z ≠ x i) : (F.pullBack (cotangentLift φ)).potential v z =
      F.potential (fun z => cotangentLift φ (v z)) z := by
  by_cases hzu : z ∈ upperHalf
  · have hz' : z ∈ puncturedHalf x := ⟨hzu, hz⟩
    have hd : DifferentiableWithinAt ℝ v upperHalf z := ((hv _ hz').mono_of_mem_nhdsWithin
      (puncturedHalf_mem_nhdsWithin hz')).differentiableWithinAt (by simp)
    have hL (y : Phase) := isInvertible_fderiv_cotangentLift φ y
    refine (termOn_comp (hF.pullBack φ) hF (uniqueDiffOn_upperHalf z hzu) hd (h0 z hz')
      (cotangentLift_snd_ne_zero φ (h0 z hz')) (contDiff_cotangentLift φ).contDiffAt
      (.of_forall fun y => ContinuousLinearMap.ext fun w => ?_)
      (.of_forall fun y => ContinuousLinearMap.ext fun w => ?_) (hol z hz')).symm
    · exact ((hL y).self_apply_inverse _).symm
    · exact ((hL y).self_apply_inverse _).symm
  · have hc : IsClosed upperHalf := isClosed_le continuous_const Complex.continuous_im
    have h1 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
        fderivWithin ℝ f upperHalf z = 0 :=
      fderivWithin_zero_of_notMem_closure (hc.closure_eq.symm ▸ hzu)
    simp only [potential, h1]
    ext1 ζ
    simp

end KnotContact.FramedTarget

end
