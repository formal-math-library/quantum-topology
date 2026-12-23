/-
The index of the linearised equation on a half of a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.LevelIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SpaceIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TorusLimit
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.FormLimit
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfAnalysis

/-!
# The index on a half

On a half of a twisted space let the perturbation be, on the neck, a term of the connections on the
slices.  Then the index of the linearised equation at a connection of finite energy with a flat
limit on the neck is twice its charge and the level of the limit, up to a constant which does not
depend on the connection and the perturbation.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.index_eq_level`: the index.
* `FurtherProofs.PropertyP.TwistedHalf.index_eq_level_of_isSolution`: the index at solutions.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame chernSimons starCurvature)

theorem HasExpLimit.congr {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {τ : M → ℝ}
    {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
    {A A' : Fin 4 → M → ℍ[ℝ]} {β : Fin 3 → N → ℍ[ℝ]} (h : HasExpLimit τ R j A β)
    (hA : ∀ x, 1 ≤ τ x → ∀ i, A' i x = A i x) : HasExpLimit τ R j A' β := by
  obtain ⟨δ, hδ, K, hK⟩ := h
  exact ⟨δ, hδ, K, fun x hx i => by rw [hA x hx]; exact hK x hx i⟩

namespace TwistedHalf

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} (L : TwistedHalf f.toFun R c)
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} {S : SliceTerm f.isFrame pairTwist}
  {ρ : ℝ → ℝ} {r : ℝ} {A : Fin 4 → L.toPiece → ℍ[ℝ]} {β : Fin 3 → N → ℍ[ℝ]}
  {D : TwistedJets (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn →L[ℝ]
    TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume L.toPiece.frame)}
  {K : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
  {B : TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume L.toPiece.frame) →L[ℝ]
    TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume L.toPiece.frame)}
  {h0 : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → L.toPiece → ℍ[ℝ])}
  {hm0 : MemLp (deformationPotential L.toPiece.isLocalFrameOn 0) ∞ (frameVolume L.toPiece.frame)}
  {ht : IsTwist f.toFun pairTwist}

omit [MeasurableSpace N] [BorelSpace N] [T2Space N] [MeasurableSpace L.toPiece]
  [BorelSpace L.toPiece] in
/-- Without torus ends the neck is the only end. -/
theorem isExhaustion_neckTime (h : L.card = 0) :
    IsExhaustion L.toPiece.frame L.neckTime := by
  refine L.isProductEnd.isExhaustion L.toPiece.isLocalFrameOn L.isNeckTimeFunction.contMDiff
    one_pos ?_
  refine (L.isCompact_le 1).of_isClosed_subset (isClosed_le L.continuous_neckTime
    continuous_const) fun x hx => ⟨le_of_not_gt fun hx => ?_, hx⟩
  obtain ⟨k, -⟩ := L.exists_toFun_eq x (one_pos.trans hx)
  exact (h ▸ k).elim0

/-- **The index and the level** on a half. -/
theorem index_eq_level (hP : P.IsEndTerm S L.neckTime R L.neck ρ) (hρ : ∃ T, ∀ t, T < t → ρ t = 1)
    (hPr : P.HasDomain {x | L.time x ≤ r}) (hA : IsConnection (𝓡 4) pairTwist A)
    (hAb : ∃ C, ∀ i x, ‖A i x‖ ≤ C)
    (hE : Integrable (energyDensity L.toPiece.isLocalFrameOn A) (frameVolume L.toPiece.frame))
    (hA0 : ∃ T, ∀ x, T ≤ L.time x → ∀ i, selfDualCurvature L.toPiece.isLocalFrameOn A i x = 0)
    (hlim : ∃ u ∈ gaugeGroup (𝓡 3) pairTwist, ∃ g ∈ gaugeGroup (𝓡 4) pairTwist,
      (∀ x, L.neckTime x ≤ 0 → g x = 1) ∧ HasExpLimit L.neckTime R L.neck
        (gaugeTransform L.toPiece.frame g A) (gaugeTransform f.toFun u β))
    (hβ : IsConnection (𝓡 3) pairTwist β) (hβ0 : starCurvature f β = 0)
    (hker : S.HasNoKernel ht hβ) (hD : IsLinearization L.toPiece.isLocalFrameOn P A D)
    (hK : Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) K))
    (hB : L.isProductEnd.HasSliceLimit f.isFrame L.toPiece.isLocalFrameOn L.toPiece.isTwist ht B K)
    (hB' : IsSmallFarOut L.time B) :
    IsFredholm D ∧ (D.toLinearMap.index : ℝ) = (deformationOperator L.toPiece.isTwist h0 hm0 +
      B ∘L twistedValue (twistForm pairTwist) imaginaryForms
        L.toPiece.isLocalFrameOn).toLinearMap.index + 2 * charge L.toPiece.isLocalFrameOn A +
          S.level ht K hβ := by
  obtain ⟨u, hu, g₁, hg₁, hg₁1, hlim₁⟩ := hlim
  have he := L.toPiece.isLocalFrameOn
  have ht' := L.toPiece.isTwist
  obtain ⟨K₀, hK₀⟩ := L.exists_structureFunction_le
  obtain ⟨C, hC⟩ := L.exists_isSobolevPiece_univ
  have hC' := L.isExhaustion.isEmbedded he hC pairTwist
  have hd : DenseRange (smoothJet (twistForm pairTwist) imaginaryForms he) :=
    denseRange_smoothJet ht' ht'.isIsometricAction_twistForm.isTwistedProjection L.isExhaustion
  have hβ' := hβ.gaugeTransform ht f.isFrame hu
  have hβ0' : starCurvature f (gaugeTransform f.toFun u β) = 0 := funext fun i => funext fun y => by
    refine (InstantonFloer.Closed.starCurvature_gaugeTransform f ⟨hu.1, hu.2.1⟩
      (fun l => ⟨(hβ l).1, (hβ l).2.1⟩) i y).trans ?_
    rw [hβ0, Pi.zero_apply, Pi.zero_apply, mul_zero, zero_mul]
  have hker' := hker.gaugeTransform hu hβ' rfl
  obtain ⟨B₀, hB₀, -⟩ := id hB
  have hlev := SliceTerm.level_gaugeTransform (S := S) (ht := ht) hB₀.symm hu hβ hβ' rfl
  -- the index of a transform with limits on the ends
  have key : ∀ g ∈ gaugeGroup (𝓡 4) pairTwist,
      (∃ C, ∀ i x, ‖gaugeTransform L.toPiece.frame g A i x‖ ≤ C) →
      (∀ D', IsLinearization he P (gaugeTransform L.toPiece.frame g A) D' → IsFredholm D' ∧
        (D'.toLinearMap.index : ℝ) = (deformationOperator L.toPiece.isTwist h0 hm0 +
          B ∘L twistedValue (twistForm pairTwist) imaginaryForms he).toLinearMap.index +
            2 * charge he (gaugeTransform L.toPiece.frame g A) + S.level ht K hβ') →
      IsFredholm D ∧ (D.toLinearMap.index : ℝ) = (deformationOperator L.toPiece.isTwist h0 hm0 +
        B ∘L twistedValue (twistForm pairTwist) imaginaryForms he).toLinearMap.index +
          2 * charge he A + S.level ht K hβ := fun g hg hgb H => by
    obtain ⟨D', hD', h1⟩ := hD.exists_gaugeTransform hd hK₀ ht' hC' hA hAb hg hgb
    obtain ⟨h2, h3⟩ := H D' hD'
    rw [charge_gaugeTransform hg hA, hlev, ← (h1 h2).2] at h3
    exact ⟨(h1 h2).1, h3⟩
  have hE' : ∀ g ∈ gaugeGroup (𝓡 4) pairTwist, Integrable (energyDensity he
      (gaugeTransform L.toPiece.frame g A)) (frameVolume L.toPiece.frame) := fun g hg => by
    rwa [show energyDensity he (gaugeTransform L.toPiece.frame g A) = energyDensity he A from
      funext (energyDensity_gaugeTransform hg hA)]
  rcases L.card.eq_zero_or_pos with h | h
  · have hτ := L.isExhaustion_neckTime h
    have hA₁ := hA.gaugeTransform ht' he hg₁
    exact key g₁ hg₁ (L.isProductEnd.exists_norm_le_of_hasFormLimit hτ hA₁ hβ' hlim₁.hasFormLimit)
      fun D' hD' => L.isProductEnd.index_eq_level ht' ht hτ L.isNeckTimeFunction.smul hC' hd hK₀ hρ
        hA₁ (hE' g₁ hg₁) hβ' hβ0' hker' hD' hK hP hlim₁ hB
  · have : Nonempty (Fin L.card) := ⟨0, h⟩
    obtain ⟨j, hj, hjt⟩ := TorusSlices.exists_isProductEnd he L.isTorusTime
    obtain ⟨o₂, f₂, hf₂⟩ := exists_orientedFrame (TorusSlices.isLocalFrameOn_frame (Φ := L.ends))
    obtain ⟨γ, T, hγ, hT, g₂, hg₂, hg₂1, hlim₂⟩ := L.isTorusTime.exists_hasExpLimit ht'
      hasNoInvariants_pairTwist hj hjt hA hE hA0
    have hinj : ∀ f' (_ : f' = TorusSlices.frame L.ends) (h1 : IsTwist f' pairTwist)
        (h2 : IsLocalFrameOn (𝓡 3) _ ∞ f' univ), Function.Injective (sliceOperator h1 h2) := by
      rintro _ rfl h1 h2
      exact TorusSlices.injective_sliceOperator ht' hasNoInvariants_pairTwist
    have ht₂ := TorusSlices.isTwist (Φ := L.ends) ht'
    rw [← hf₂] at hj hT ht₂
    have hg := mul_mem hg₁ hg₂
    have h1 : HasExpLimit L.neckTime R L.neck (gaugeTransform L.toPiece.frame (g₁ * g₂) A)
        (gaugeTransform f.toFun u β) := hlim₁.congr fun x hx i => gaugeTransform_congr (by
      filter_upwards [(isOpen_lt continuous_const L.continuous_neckTime).mem_nhds
        (one_pos.trans_le hx)] with y hy
      rw [Pi.mul_apply, hg₂1 y (by rw [L.time_eq_of_neckTime y hy]; norm_num), mul_one]) i
    have h2 : HasExpLimit L.time _ j (gaugeTransform L.toPiece.frame (g₁ * g₂) A) γ :=
      hlim₂.congr fun x hx i => gaugeTransform_congr (by
        filter_upwards [(isOpen_lt continuous_const L.contMDiff_time.continuous).mem_nhds
          (one_pos.trans_le hx)] with y hy
        rw [Pi.mul_apply, hg₁1 y (by rw [L.neckTime_eq_of_time y hy]; norm_num), one_mul]) i
    have hA₁ := hA.gaugeTransform ht' he hg
    have hU := L.isTimeUnion.symm
    exact key _ hg (hU.exists_norm_le_of_hasFormLimit L.isProductEnd hj L.isExhaustion hA₁ hβ' hγ
      h1.hasFormLimit h2.hasFormLimit) fun D' hD' => hU.index_eq_level ht' ht L.isExhaustion
        L.endTime_smul hC' hd hK₀ hρ hA₁ (hE' _ hg) hβ' hβ0' hker' hD' hK L.isProductEnd hj ht₂
        L.continuous_neckTime L.contMDiff_time.continuous L.isNeckTimeFunction.smul L.time_smul hP
        hPr h1 h2 hγ hT (hinj _ hf₂ ht₂ f₂.isFrame) hB hB'

/-- **The index at solutions** which tend to the critical point `x k` on the neck. -/
theorem index_eq_level_of_isSolution {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]}
    (hS : S.IsQuietSystem x) (hP : P.IsEndTerm S L.neckTime R L.neck fun _ => 1)
    (hPr : P.HasDomain {x | L.time x ≤ r}) (hPs : P.support ⊆ {x | L.time x ≤ r})
    (hA : IsSolution L.toPiece.isLocalFrameOn P A) (hAb : ∃ C, ∀ i x, ‖A i x‖ ≤ C) {k : κ}
    (hk : IsAsymptotic pairTwist f.isFrame R L.neck A (x k))
    (hker : S.HasNoKernel ht (hS.isCritical k).1)
    (hD : IsLinearization L.toPiece.isLocalFrameOn P A D)
    (hK : Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) K))
    (hB : L.isProductEnd.HasSliceLimit f.isFrame L.toPiece.isLocalFrameOn L.toPiece.isTwist ht B K)
    (hB' : IsSmallFarOut L.time B) :
    IsFredholm D ∧ (D.toLinearMap.index : ℝ) = (deformationOperator L.toPiece.isTwist h0 hm0 +
      B ∘L twistedValue (twistForm pairTwist) imaginaryForms
        L.toPiece.isLocalFrameOn).toLinearMap.index + 2 * charge L.toPiece.isLocalFrameOn A +
          S.level ht K (hS.isCritical k).1 := by
  refine L.index_eq_level hP ⟨0, fun _ _ => rfl⟩ hPr hA.isConnection hAb hA.integrable
    ⟨r + 1, fun y hy i => ?_⟩ (hS.exists_hasExpLimit L.isProductEnd L.toPiece.isTwist ht
      L.continuous_neckTime hP hA.isConnection hA.integrable (c := 0)
        (fun y _ i => hA.selfDualCurvature_add i y) hk 0) _ ?_ hker hD hK hB hB'
  · have h1 := hA.selfDualCurvature_add i y
    rwa [P.eq_zero i fun h => (lt_add_one r).not_ge (hy.trans (hPs h)), add_zero] at h1
  · refine funext fun i => funext fun y => ?_
    have h1 := (hS.isCritical k).2 i y
    rwa [hS.toFun_eq_zero k, Pi.zero_apply, Pi.zero_apply, add_zero] at h1

end TwistedHalf

end FurtherProofs.PropertyP
