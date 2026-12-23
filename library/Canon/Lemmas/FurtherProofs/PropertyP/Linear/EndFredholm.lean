/-
The deformation operator on framed four-manifolds with torus ends is Fredholm.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Deformation
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.AdjointDeformation
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndCoercive
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.FarOut
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedField

/-!
# The deformation operator with torus ends

On a framed four-manifold with torus ends whose twist has anticommuting quaternions, the deformation
operator of a connection whose curvature tends to zero on the ends is Fredholm.

## Main results

* `FurtherProofs.PropertyP.IsEndSystem.exists_norm_twistedValue_le`: the lower bound far out.
* `FurtherProofs.PropertyP.IsEndSystem.isFredholm_deformationOperator`: the Fredholm property.
-/

open scoped Manifold ContDiff ENNReal Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Module
open SeibergWitten (jetValue coeFn_jetValue)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {N : ℝ}

variable {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G} {g g' : G}

/-- **The lower bound far out**, with constants which do not depend on the connection. -/
theorem IsEndSystem.exists_norm_twistedValue_le [Finite κ] (h : IsEndSystem τ Φ)
    (ht : IsTwist e q) (hgg : q g * q g' = -(q g' * q g))
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) :
    ∃ m C : ℝ, 0 < m ∧ 0 ≤ C ∧ ∀ (A : Fin 4 → M → ℍ[ℝ]) (hA : IsConnection I q A)
      (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (R : ℝ), 0 ≤ R →
      (∀ x, R < τ x → ∀ i j, ‖curvature he A i j x‖ ≤ m) →
      ∀ J : TwistedJets (twistForm q) imaginaryForms he,
        J.1 ∈ supportedJets FormSpace he {x | R + 3 ≤ τ x} →
        ‖twistedValue (twistForm q) imaginaryForms he J‖ ≤ C * ‖deformationOperator ht hA hm J‖ ∧
          ‖twistedValue (twistForm q) imaginaryForms he J‖ ≤
            C * ‖deformationAdjoint ht hA hN hm J‖ := by
  obtain ⟨m, C, hm0, hC, hmC⟩ := h.exists_integral_le he ht hgg
  refine ⟨m, √C, hm0, Real.sqrt_nonneg C, fun A hA hm R hR hcurv J hJ => ?_⟩
  have hr := ht.isIsometricAction_twistForm
  have key {T : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
      {D : (M → FormSpace) → M → FormSpace}
      (hT : ∀ J w, IsSmoothJet J w → (T J).1 =ᵐ[frameVolume e] D w)
      (hD : ∀ w : M → FormSpace, ContMDiff I 𝓘(ℝ, FormSpace) ∞ w →
        IsCarried (twistForm q) imaginaryForms w → HasCompactSupport w →
        tsupport w ⊆ {x | R < τ x} →
        ∫ x, ‖w x‖ ^ 2 ∂frameVolume e ≤ C * ∫ x, ‖D w x‖ ^ 2 ∂frameVolume e) :
      ‖twistedValue (twistForm q) imaginaryForms he J‖ ≤ √C * ‖T J‖ := by
    refine norm_twistedValue_le_of_smooth (h.isExhaustion he) h.smul ht hr
      (fun J w hJ hwc hws => ?_) J hJ
    have h1 : (twistedValue (twistForm q) imaginaryForms he J).1 =ᵐ[frameVolume e] w := by
      filter_upwards [coeFn_jetValue he J.1, hJ.ae_eq] with x h1 h2
      exact h1.trans (congrArg Prod.fst h2)
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt hC, norm_eq_norm_coe, norm_eq_norm_coe, norm_sq_eq_integral h1,
      norm_sq_eq_integral (hT J w hJ)]
    exact hD w hJ.contMDiff hJ.isCarried hwc hws
  refine ⟨key (D := deformationAt he A) (fun J w hJ => ?_) fun w hw hwr hwc hws =>
      (hmC A hA R hR hcurv w hw hwr hwc hws).1,
    key (D := deformationAdjointAt he A) (fun J w hJ => ?_) fun w hw hwr hwc hws =>
      (hmC A hA R hR hcurv w hw hwr hwc hws).2⟩
  · filter_upwards [coeFn_deformationOperator ht hA hm J, hJ.ae_eq] with x h1 h2
    rw [h1, h2]
    rfl
  · filter_upwards [coeFn_twistedAdjoint ht ht.isTwistedSymbol_deformationSymbol hN hm
      (ht.isTwistedField_deformationPotential hA) adjoint_deformationPotential_mem J, hJ.ae_eq]
      with x h1 h2
    refine h1.trans ?_
    rw [h2]
    rfl

/-- **The deformation operator is Fredholm** if the curvature of the connection tends to zero on
the torus ends.  Its index is the difference of the dimensions of its kernel and of that of its
formal adjoint. -/
theorem IsEndSystem.isFredholm_deformationOperator [Finite κ] (h : IsEndSystem τ Φ)
    (ht : IsTwist e q) (hgg : q g * q g' = -(q g' * q g))
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hF : ∀ ε > 0, ∃ R, ∀ x, R < τ x → ∀ i j, ‖curvature he A i j x‖ ≤ ε) :
    IsFredholm (deformationOperator ht hA hm) ∧
      (deformationOperator ht hA hm).toLinearMap.index =
        (finrank ℝ (deformationOperator ht hA hm).ker : ℤ) -
          finrank ℝ (deformationAdjoint ht hA hN hm).ker := by
  obtain ⟨m, C, hm0, -, hC⟩ := h.exists_norm_twistedValue_le ht hgg hN
  obtain ⟨R, hR⟩ := hF m hm0
  have h1 := hC A hA hm (max R 0) (le_max_right _ _) fun x hx =>
    hR x ((le_max_left _ _).trans_lt hx)
  exact isFredholm_twistedOperator (h.isExhaustion he) h.smul ht
    ht.isTwistedSymbol_deformationSymbol hN (isLayered_twistedField h.smul hm _)
    ⟨_, C, fun J hJ => (h1 J hJ).1⟩ ⟨_, C, fun J hJ => (h1 J hJ).2⟩

end FurtherProofs.PropertyP
