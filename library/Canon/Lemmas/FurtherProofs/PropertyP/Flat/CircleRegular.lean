/-
Flat connections on spaces with circles are regular.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SpaceIndex

/-!
# Flat connections on spaces with circles

If a field of the frame of a twisted space is parallel, the index of the linearised equation at a
connection of finite energy is twice its charge.  If the field is the direction of circles, a bound
for the deformation operator of the connection zero gives one for every flat connection, so all of
them are regular if this one is.

## Main results

* `FurtherProofs.PropertyP.IsParallelField.index_eq`: the index.
* `FurtherProofs.PropertyP.IsCircleMotion.bijective_deformationOperator`: flat connections are
  regular.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module
open ContinuousLinearMap (IsFredholm)
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {p : Fin 4}

/-- **The index is twice the charge** on a twisted space with a parallel field. -/
theorem IsParallelField.index_eq (hp : IsParallelField X.isLocalFrameOn p)
    (hX : 0 < X.card) {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {A : Fin 4 → X → ℍ[ℝ]}
    {D : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn →L[ℝ]
      TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume X.frame)}
    (hP : P.HasCompactDomain) (hA : IsConnection (𝓡 4) pairTwist A)
    (hAb : ∃ K, ∀ i x, ‖A i x‖ ≤ K)
    (hE : Integrable (energyDensity X.isLocalFrameOn A) (frameVolume X.frame))
    (hA0 : ∃ R, ∀ x, R ≤ X.time x → ∀ i, selfDualCurvature X.isLocalFrameOn A i x = 0)
    (hD : IsLinearization X.isLocalFrameOn P A D) :
    IsFredholm D ∧ (D.toLinearMap.index : ℝ) = 2 * charge X.isLocalFrameOn A := by
  obtain ⟨c, hc⟩ := X.exists_index_eq hX
  obtain ⟨N, hN⟩ := X.exists_structureFunction_le
  have h0 : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → X → ℍ[ℝ]) := isConnection_zero _
  have hm0 := memLp_top_deformationPotential (he := X.isLocalFrameOn) (A := 0)
    (fun _ => continuous_const) hN (K := 0) fun i x => by simp
  have hE0 : energyDensity X.isLocalFrameOn 0 = 0 := funext fun x => by
    simp [energyDensity, curvature_zero]
  obtain ⟨h1, h2⟩ := hc Perturbation.hasCompactDomain_zero h0 ⟨0, fun i x => by simp⟩
    (hE0 ▸ integrable_zero _ _ _) ⟨0, fun x _ i => by
      simp [selfDualCurvature, selfDual, curvature_zero]⟩
    (isLinearization_deformationOperator X.isTwist h0 hm0)
  rw [hp.index_zero_eq X.isExhaustion X.isTwist hN h1] at h2
  have h3 : charge X.isLocalFrameOn (0 : Fin 4 → X → ℍ[ℝ]) = 0 := by
    simp [charge, chargeDensity, curvature_zero]
  rw [h3, mul_zero, add_zero, Int.cast_zero] at h2
  have h4 := hc hP hA hAb hE hA0 hD
  rwa [← h2, zero_add] at h4

/-- Injective Fredholm operators of index zero are bijective. -/
private theorem bijective_of_index {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {D : V →L[ℝ] W} (hD : IsFredholm D)
    (h : D.toLinearMap.index = 0) (hi : Function.Injective D) : Function.Bijective D := by
  have : FiniteDimensional ℝ (W ⧸ D.toLinearMap.range) := hD.finite_coker
  rw [LinearMap.index_of_injective hi, neg_eq_zero, Nat.cast_eq_zero,
    Module.finrank_eq_zero_iff_of_free] at h
  exact ⟨hi, LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 h)⟩

variable {ℓ : ℝ} {γ γ' : Fin 2 → ℤˣ} {Ξ : ℝ → X → X}
  {h0 : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → X → ℍ[ℝ])}
  {hm0 : MemLp (deformationPotential X.isLocalFrameOn 0) ∞ (frameVolume X.frame)}
  {A : Fin 4 → X → ℍ[ℝ]}

/-- **Flat connections are regular** on a space with circles if the connection zero is regular. -/
theorem IsCircleMotion.bijective_deformationOperator
    (h : IsCircleMotion (𝓡 4) X.frame univ p ℓ γ Ξ) (hX : X.IsConnected)
    (hp : IsParallelField X.isLocalFrameOn p)
    (hγ : pairTwist γ' * pairTwist γ = -(pairTwist γ * pairTwist γ'))
    (hinj : Function.Injective (deformationOperator X.isTwist h0 hm0))
    (hA : IsConnection (𝓡 4) pairTwist A) (hAb : ∃ K, ∀ i x, ‖A i x‖ ≤ K)
    (hF : ∀ i j x, curvature X.isLocalFrameOn A i j x = 0)
    (hm : MemLp (deformationPotential X.isLocalFrameOn A) ∞ (frameVolume X.frame)) :
    Function.Bijective (deformationOperator X.isTwist hA hm) := by
  have := hX.preconnectedSpace_carrier
  have key : ∀ {A : Fin 4 → X → ℍ[ℝ]} {hA : IsConnection (𝓡 4) pairTwist A}
      {hm : MemLp (deformationPotential X.isLocalFrameOn A) ∞ (frameVolume X.frame)},
      (∃ K, ∀ i x, ‖A i x‖ ≤ K) → (∀ i j x, curvature X.isLocalFrameOn A i j x = 0) →
      Function.Injective (deformationOperator X.isTwist hA hm) →
        Function.Bijective (deformationOperator X.isTwist hA hm) := fun {A hA hm} hAb hF hi => by
    have hE : energyDensity X.isLocalFrameOn A = 0 := funext fun x => by simp [energyDensity, hF]
    obtain ⟨h1, h2⟩ := hp.index_eq hX.1 Perturbation.hasCompactDomain_zero hA hAb
      (hE ▸ integrable_zero _ _ _) ⟨0, fun x _ i => by simp [selfDualCurvature, selfDual, hF]⟩
      (isLinearization_deformationOperator X.isTwist hA hm)
    have h3 : charge X.isLocalFrameOn A = 0 := by simp [charge, chargeDensity, hF]
    rw [h3, mul_zero] at h2
    exact bijective_of_index h1 (by exact_mod_cast h2) hi
  refine key hAb hF ((injective_iff_map_eq_zero _).2 fun J hJ => ?_)
  -- the norms of smooth forms
  have hv : ∀ {K : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn}
      {v : X → FormSpace}, IsSmoothJet K v →
      ‖twistedValue (twistForm pairTwist) imaginaryForms X.isLocalFrameOn K‖ ^ 2 =
        ∫ x, ‖v x‖ ^ 2 ∂frameVolume X.frame := fun hK => norm_sq_eq_integral hK.coeFn_twistedValue
  have hD : ∀ {B : Fin 4 → X → ℍ[ℝ]} {hB : IsConnection (𝓡 4) pairTwist B}
      {hm : MemLp (deformationPotential X.isLocalFrameOn B) ∞ (frameVolume X.frame)}
      {K : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn}
      {v : X → FormSpace}, IsSmoothJet K v → ‖deformationOperator X.isTwist hB hm K‖ ^ 2 =
        ∫ x, ‖deformationAt X.isLocalFrameOn B v x‖ ^ 2 ∂frameVolume X.frame :=
      fun {B hB hm K v} hK => norm_sq_eq_integral (by
    filter_upwards [coeFn_deformationOperator X.isTwist hB hm K, hK.ae_eq] with x h1 h2
    refine h1.trans ?_
    rw [h2]
    rfl)
  -- the bound for the connection zero
  have hb := key (hA := h0) (hm := hm0) ⟨0, fun i x => by simp⟩ (curvature_zero _) hinj
  set S := ContinuousLinearEquiv.ofBijective (deformationOperator X.isTwist h0 hm0)
    (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
  set V := twistedValue (twistForm pairTwist) imaginaryForms X.isLocalFrameOn
  set c := ‖V ∘L S.symm.toContinuousLinearMap‖
  have hc : ∀ v : X → FormSpace, ContMDiff (𝓡 4) 𝓘(ℝ, FormSpace) ∞ v → HasCompactSupport v →
      tsupport v ⊆ univ → IsCarried (twistForm pairTwist) imaginaryForms v →
        ∫ x, ‖v x‖ ^ 2 ∂frameVolume X.frame ≤ c ^ 2 *
          ∫ x, ‖deformationAt X.isLocalFrameOn 0 v x + (0 : FormSpace →L[ℝ] FormSpace) (v x)‖ ^ 2
            ∂frameVolume X.frame := fun v hv1 hv2 _ hv3 => by
    obtain ⟨K, hK⟩ : ∃ K : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn,
        IsSmoothJet K v := by
      obtain ⟨L, hL⟩ := exists_jet_of_hasCompactSupport X.isLocalFrameOn hv1 hv2
      refine ⟨⟨L, (mem_twistedJets_iff X.isTwist X.isTwist.isIsometricAction_twistForm L).2
        ⟨v, ?_, hv3⟩⟩, hv1, hv3, hL⟩
      filter_upwards [hL, coeFn_jetValue X.isLocalFrameOn L] with z h4 h5
      rw [h5, h4]
    simp only [_root_.zero_apply, add_zero]
    rw [← hv hK, ← hD (hB := h0) (hm := hm0) hK, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h1 := (V ∘L S.symm.toContinuousLinearMap).le_opNorm (S K)
    have h2 : (V ∘L S.symm.toContinuousLinearMap) (S K) = V K :=
      congrArg V (S.symm_apply_apply K)
    rwa [h2] at h1
  have hbound : ∀ K : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn,
      ‖V K‖ ^ 2 ≤ max (c ^ 2) (ℓ ^ 2) * ‖deformationOperator X.isTwist hA hm K‖ ^ 2 := fun K => by
    refine induction_on_twisted X.isTwist
      X.isTwist.isIsometricAction_twistForm.isTwistedProjection X.isExhaustion
      (Q := fun K => ‖V K‖ ^ 2 ≤ max (c ^ 2) (ℓ ^ 2) *
        ‖deformationOperator X.isTwist hA hm K‖ ^ 2) (isClosed_le (by fun_prop) (by fun_prop))
      (fun K v hv1 hv2 hv3 hK => ?_) K
    rw [hv ⟨hv1, hv3, hK⟩, hD ⟨hv1, hv3, hK⟩]
    have h1 := h.integral_norm_sq_le X.isLocalFrameOn X.isTwist hp isOpen_univ isPreconnected_univ
      (fun _ _ _ => mem_univ _) hγ
      (X.isTwist.exists_mul_eq_smul (fun k l => mul_comm k l) γ) hA (fun x _ i j => hF i j x)
      (W := fun _ => 0) (δ := 0) continuous_const (fun x T a => by simp) le_rfl
      (fun x _ => (norm_zero (E := FormSpace →L[ℝ] FormSpace)).le) (by simp) hc hv1 hv2
      (subset_univ _) hv3
    simpa only [_root_.zero_apply, add_zero] using h1
  have h1 := hbound J
  rw [hJ, norm_zero, zero_pow two_ne_zero, mul_zero] at h1
  have h2 : V J = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h1 (sq_nonneg _)))
  exact Subtype.ext (injective_jetValue X.isLocalFrameOn ((congrArg Subtype.val h2).trans
    (map_zero _).symm))

end FurtherProofs.PropertyP
