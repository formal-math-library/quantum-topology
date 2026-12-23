/-
The linearised equation on a twisted space on which the group acts through an automorphism.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Count
import Canon.Lemmas.FurtherProofs.PropertyP.Relabel.Perturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Relabel.Spaces

/-!
# Solutions with other labels

If the group acts on a twisted space through an automorphism, then conjugation by a constant unit
quaternion carries solutions of the perturbed equation of anti-self-duality to solutions, and their
linearised equations correspond.

## Main results

* `FurtherProofs.PropertyP.IsLabelTurn.isSolution_iff`: solutions.
* `FurtherProofs.PropertyP.IsLabelTurn.isLinearization_iff`: linearised equations.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)} {w : ℍ[ℝ]} {ε : (Fin 2 → ℤˣ) → ℝ}

namespace IsLabelTurn

variable (h : IsLabelTurn σ w ε) {P : Perturbation (I := 𝓡 4) X.frame pairTwist}
  {A : Fin 4 → X → ℍ[ℝ]}

include h

/-- **Solutions** correspond. -/
theorem isSolution_iff : IsSolution (X.relabel σ).isLocalFrameOn (P.relabel h) (turned w A) ↔
    IsSolution X.isLocalFrameOn P A := by
  have hw := h.ne_zero
  have h1 : ∀ {A : Fin 4 → X → ℍ[ℝ]}, IsConnection (𝓡 4) pairTwist A →
      ∀ i j x, curvature X.isLocalFrameOn (turned w A) i j x =
        w * curvature X.isLocalFrameOn A i j x * w⁻¹ := fun {A} hA i j x => by
      rw [← gaugeTransform_const (e := X.frame), curvature_gaugeTransform X.isLocalFrameOn
        contMDiff_const (fun _ => inv_ne_zero hw) fun i => (hA i).1, inv_inv]
  have h2 : ∀ {Y : TwistedSpace} {Q : Perturbation (I := 𝓡 4) Y.frame pairTwist}
      {B : Fin 4 → Y → ℍ[ℝ]}, IsSolution Y.isLocalFrameOn Q B ↔ IsConnection (𝓡 4) pairTwist B ∧
        (∀ i x, selfDualCurvature Y.isLocalFrameOn B i x + Q.toFun B i x = 0) ∧
          Integrable (energyDensity Y.isLocalFrameOn B) (frameVolume Y.frame) :=
    ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [h2, h2, h.isConnection_iff]
  refine and_congr_right fun hA => and_congr (forall_congr' fun i => forall_congr' fun x : X => ?_)
    (iff_of_eq (congrArg (fun u => Integrable u (frameVolume X.frame)) (funext fun x : X => ?_)))
  · rw [P.relabel_toFun]
    have h3 : selfDualCurvature X.isLocalFrameOn (turned w A) i x + w * P.toFun A i x * w⁻¹ =
        w * (selfDualCurvature X.isLocalFrameOn A i x + P.toFun A i x) * w⁻¹ := by
      simp only [selfDualCurvature, selfDual, h1 hA, mul_add, add_mul]
    exact (iff_of_eq (congrArg (· = 0) h3)).trans (by simp [hw])
  · have h3 : ∀ v : ℍ[ℝ], ‖w * v * w⁻¹‖ = ‖v‖ := fun v => by
      rw [norm_mul, norm_mul, norm_inv, h.norm_eq_one, one_mul, inv_one, mul_one]
    show energyDensity X.isLocalFrameOn (turned w A) x = _
    simp only [energyDensity, h1 hA, h3]

variable {T : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn ≃L[ℝ]
    TwistedJets (twistForm pairTwist) imaginaryForms (X.relabel σ).isLocalFrameOn}
  (hT : ∀ J, (T J).1.1 =ᵐ[frameVolume X.frame] fun x =>
    (twistForm id w (J.1.1 x).1, fun i => twistForm id w ((J.1.1 x).2 i)))
  {S : TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume X.frame) ≃L[ℝ]
    TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume (X.relabel σ).frame)}
  (hS : ∀ F, (S F).1 =ᵐ[frameVolume X.frame] fun x => twistForm id w (F.1 x))

include hT

/-- **Smooth forms** correspond. -/
theorem isSmoothJet_iff {J : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn}
    {a : X → FormSpace} : IsSmoothJet (T J) (fun x => twistForm id w (a x)) ↔ IsSmoothJet J a := by
  have h1 : ContMDiff (𝓡 4) 𝓘(ℝ, FormSpace) ∞ (fun x => twistForm id w (a x)) ↔
      ContMDiff (𝓡 4) 𝓘(ℝ, FormSpace) ∞ a := by
    refine ⟨fun ha => ?_, fun ha => (twistForm id w).contDiff.comp_contMDiff ha⟩
    refine ((twistForm id w⁻¹).contDiff.comp_contMDiff ha).congr fun x => ?_
    exact (h.twistForm_inv_twistForm _).symm
  have h2 : ContMDiff (𝓡 4) 𝓘(ℝ, FormSpace) ∞ a →
      ((∀ᵐ x ∂frameVolume X.frame, (T J).1.1 x = (twistForm id w (a x), fun i =>
        frameDeriv X.frame i (fun x => twistForm id w (a x)) x)) ↔
          ∀ᵐ x ∂frameVolume X.frame, J.1.1 x = (a x, fun i => frameDeriv X.frame i a x)) :=
    fun ha => Filter.eventually_congr ((hT J).mono fun (x : X) hx => by
      have h3 : ∀ i, frameDeriv X.frame i (fun x => twistForm id w (a x)) x =
          twistForm id w (frameDeriv X.frame i a x) := fun i =>
        frameDeriv_clm_apply X.frame i _ (ha.mdifferentiable (by simp) x)
      have h4 := Function.LeftInverse.injective h.twistForm_inv_twistForm
      refine (iff_of_eq (congrArg (· = _) hx)).trans ?_
      simp [h3, Prod.ext_iff, funext_iff, h4.eq_iff])
  exact ⟨fun h3 => ⟨h1.1 h3.1, h.isCarried_iff.1 h3.2, (h2 (h1.1 h3.1)).1 h3.3⟩,
    fun h3 => ⟨h1.2 h3.1, h.isCarried_iff.2 h3.2, (h2 h3.1).2 h3.3⟩⟩

include hS

/-- **The linearised equations** correspond. -/
theorem isLinearization_iff {D : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn
    →L[ℝ] TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume X.frame)} :
    IsLinearization (X.relabel σ).isLocalFrameOn (P.relabel h) (turned w A)
        (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap) ↔
      IsLinearization X.isLocalFrameOn P A D := by
  have h0 := Function.LeftInverse.injective h.twistForm_inv_twistForm
  -- the values of the linearised equation
  have h1 : ∀ {a : X → FormSpace}, ContMDiff (𝓡 4) 𝓘(ℝ, FormSpace) ∞ a → ∀ x : X,
      ∑ k, deformationSymbol k (frameDeriv X.frame k (fun x => twistForm id w (a x)) x) +
        deformationPotential X.isLocalFrameOn (turned w A) x (twistForm id w (a x)) +
          selfDualForm ((P.relabel h).deriv (turned w A)
            (components fun x => twistForm id w (a x))) x =
      twistForm id w (∑ k, deformationSymbol k (frameDeriv X.frame k a x) +
        deformationPotential X.isLocalFrameOn A x (a x) +
          selfDualForm (P.deriv A (components a)) x) :=
    fun {a} ha x => by
      have h1 := deformation_twistForm_of_ne_zero X.isLocalFrameOn A (u := fun _ => w) (x := x)
        contMDiffAt_const h.ne_zero (a x) fun k => frameDeriv X.frame k a x
      have h2 : ∀ k, frameDeriv X.frame k (twistForm fun _ : X => w) x = 0 := fun k =>
        frameDeriv_fun_const X.frame k (twistForm id w) x
      have h3 : ∀ k, frameDeriv X.frame k (fun x => twistForm id w (a x)) x =
          twistForm id w (frameDeriv X.frame k a x) := fun k =>
        frameDeriv_clm_apply X.frame k _ (ha.mdifferentiable (by simp) x)
      have h4 : selfDualForm ((P.relabel h).deriv (turned w A)
          (components fun x => twistForm id w (a x))) x =
            twistForm id w (selfDualForm (P.deriv A (components a)) x) := by
        ext i : 1
        refine Fin.cases (by simp [selfDualForm]) (fun i => ?_) i
        exact P.relabel_deriv h A (components a) i x
      simp only [h2, zero_apply, add_zero, gaugeTransform_const] at h1
      rw [h4, map_add]
      simp only [h3]
      exact congrArg (· + _) h1
  have h2 : ∀ J, (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap) (T J) = S (D J) :=
    fun J => congrArg (fun K => S (D K)) (T.symm_apply_apply J)
  constructor
  · intro h3 J a hJ
    have h4 := h3 (T J) _ ((h.isSmoothJet_iff hT).2 hJ)
    rw [h2] at h4
    filter_upwards [hS (D J), h4] with x h5 h6
    exact h0 (h5.symm.trans (h6.trans (h1 hJ.contMDiff x)))
  · intro h3 J' a' hJ'
    obtain ⟨J, rfl⟩ := T.surjective J'
    obtain ⟨a, rfl⟩ : ∃ a : X → FormSpace, (fun x => twistForm id w (a x)) = a' :=
      ⟨fun x => twistForm id w⁻¹ (a' x), funext fun x => h.twistForm_twistForm_inv _⟩
    have hJ := (h.isSmoothJet_iff hT).1 hJ'
    rw [h2]
    filter_upwards [hS (D J), h3 J a hJ] with x h5 h6
    exact h5.trans ((congrArg _ h6).trans (h1 hJ.contMDiff x).symm)

end IsLabelTurn

end FurtherProofs.PropertyP
