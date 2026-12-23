/-
The number of solutions without insertions on spaces with circles.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.ClassFarOut
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Independence
import Canon.Lemmas.FurtherProofs.PropertyP.Count.SolutionLaw
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleRegular
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.EmptyHalf

/-!
# Numbers of flat connections

On a space with circles the number of solutions without insertions is a sum of signs over the
classes of flat connections with trivial ends, if these are finite in number.  No further condition
is needed: then all flat connections are regular.  Classes which are related by a double-valued
gauge transformation have the same sign.

## Main definition

* `FurtherProofs.PropertyP.IsFlatConnection X A`: bounded flat connections with trivial ends.

## Main results

* `FurtherProofs.PropertyP.IsCircleMotion.exists_number_eq_sum`: the number as a sum of signs.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- Bounded flat connections with trivial ends. -/
structure IsFlatConnection (X : TwistedSpace) (A : Fin 4 → X → ℍ[ℝ]) : Prop where
  isConnection : IsConnection (𝓡 4) pairTwist A
  exists_norm_le : ∃ K, ∀ i x, ‖A i x‖ ≤ K
  curvature_eq_zero (i j : Fin 4) (x : X) : curvature X.isLocalFrameOn A i j x = 0
  hasTrivialEnds : HasTrivialEnds X.frame pairTwist X.time A

variable {X : TwistedSpace} {A A' : Fin 4 → X → ℍ[ℝ]}

theorem IsFlatConnection.energyDensity_eq_zero (hA : IsFlatConnection X A) :
    energyDensity X.isLocalFrameOn A = 0 :=
  funext fun x => by simp [energyDensity, hA.curvature_eq_zero]

/-- Flat connections are solutions of the equation without a perturbation. -/
theorem IsFlatConnection.isSolution (hA : IsFlatConnection X A) :
    IsSolution X.isLocalFrameOn (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A := by
  refine ⟨hA.isConnection, fun i x => ?_, hA.energyDensity_eq_zero ▸ integrable_zero _ _ _⟩
  have h1 : selfDualCurvature X.isLocalFrameOn A i x = 0 := by
    simp [selfDualCurvature, selfDual, hA.curvature_eq_zero]
  rw [h1]
  exact zero_add _

/-- Flat connections near the connection zero. -/
theorem IsFlatConnection.of_isNear_zero (hA : IsConnection (𝓡 4) pairTwist A)
    (h : IsNear X.frame A 0) (hF : ∀ i j x, curvature X.isLocalFrameOn A i j x = 0) :
    IsFlatConnection X A where
  isConnection := hA
  exists_norm_le := h.exists_norm_le_of_bounded ⟨0, fun i x => by simp⟩
  curvature_eq_zero := hF
  hasTrivialEnds := (isTrivialFarOut_zero X).hasTrivialEnds.of_isNear
    X.isEndSystem.contMDiff.continuous h

/-- Flat connections with trivial ends are equivalent to connections near the connection zero. -/
theorem IsFlatConnection.exists_isNear (hA : IsFlatConnection X A) (hX : X.IsConnected) :
    ∃ A', IsFlatConnection X A' ∧ IsNear X.frame A' 0 ∧
      IsGaugeEquivalent X.frame pairTwist A A' := by
  obtain ⟨v, hv, h⟩ := ((isTrivialFarOut_zero X).inClass_iff hX hA.isConnection hA.exists_norm_le
    hA.isSolution.integrable).2 ⟨hA.hasTrivialEnds, by
      simp [charge, chargeDensity, curvature_zero, hA.curvature_eq_zero]⟩
  refine ⟨_, .of_isNear_zero (hA.isConnection.gaugeTransform X.isTwist X.isLocalFrameOn hv) h
    fun i j x => ?_, h, v, hv, rfl⟩
  rw [curvature_gaugeTransform X.isLocalFrameOn hv.1 (ne_zero_of_mem_gaugeGroup hv)
    fun i => (hA.isConnection i).1, hA.curvature_eq_zero, mul_zero, zero_mul]

variable {p : Fin 4} {ℓ : ℝ} {γ γ' : Fin 2 → ℤˣ} {Ξ : ℝ → X → X}

/-- **The index** of the equation without a perturbation on a space with a parallel field. -/
theorem IsParallelField.index_eq_charge (hp : IsParallelField X.isLocalFrameOn p)
    (hX : X.IsConnected)
    (hA : IsSolution X.isLocalFrameOn (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A)
    (hAb : ∃ K, ∀ i x, ‖A i x‖ ≤ K) {D}
    (hD : IsLinearization X.isLocalFrameOn (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A D) :
    (D.toLinearMap.index : ℝ) = 2 * charge X.isLocalFrameOn A :=
  (hp.index_eq hX.1 Perturbation.hasCompactDomain_zero hA.isConnection hAb hA.integrable
    ⟨0, fun x _ i => by simpa using hA.selfDualCurvature_add i x⟩ hD).2

attribute [local instance] isEmpty_fin_length_nil

/-- **Data without insertions** are in general position if the connection zero is regular. -/
theorem IsCircleMotion.isCountData_nil
    (h : IsCircleMotion (𝓡 4) X.frame univ p ℓ γ Ξ) (hX : X.IsConnected)
    (hp : IsParallelField X.isLocalFrameOn p)
    (hγ : pairTwist γ' * pairTwist γ = -(pairTwist γ * pairTwist γ'))
    {h0 : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → X → ℍ[ℝ])}
    {hm0 : MemLp (deformationPotential X.isLocalFrameOn 0) ∞ (frameVolume X.frame)}
    (hinj : Function.Injective (deformationOperator X.isTwist h0 hm0)) {κ : Type} [Fintype κ]
    (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin ([] : List (Place X.toPiece)).length) κ ℂ) :
    IsCountData X [] 0 C 0 := by
  obtain ⟨N, hN⟩ := X.exists_structureFunction_le
  have hz : IsFlatConnection X 0 := .of_isNear_zero h0 (.refl _) (curvature_zero _)
  exact
  { hasCompactDomain := Perturbation.hasCompactDomain_zero
    exists_isSlicedBy := ⟨0, default, .zero⟩
    isAdmissible := ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      isEmptyElim⟩
    isAt := ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      fun {i} => isEmptyElim i, fun {i} => isEmptyElim i⟩
    exists_isFreePart := ⟨univ, hX.isFreePart, isEmptyElim⟩
    isInGeneralPosition :=
      { two_mul_card_le := fun {A x J D} hA hAb hD _ => by
          have h1 := hp.index_eq_charge hX hA hAb hD
          have h2 := hA.charge_nonneg
          rw [Finset.eq_empty_of_isEmpty J, Finset.card_empty, Nat.cast_zero, mul_zero]
          exact_mod_cast h1.symm ▸ (by positivity : 0 ≤ 2 * charge X.isLocalFrameOn A)
        isRegularInsertion := fun {A x D} hA hAb hD _ _ hD0 => by
          have h1 := hp.index_eq_charge hX hA hAb hD
          rw [hD0, Fintype.card_eq_zero, Nat.cast_zero, mul_zero, Int.cast_zero] at h1
          have hF := hA.curvature_eq_zero_of_charge (by linarith)
          have hm := memLp_top_deformationPotential (he := X.isLocalFrameOn)
            (fun i => (hA.isConnection i).1.continuous) hN hAb.choose_spec
          exact (isLinearization_deformationOperator X.isTwist hA.isConnection
            hm).isRegularInsertion (h.bijective_deformationOperator hX hp hγ hinj hA.isConnection
              hAb hF hm) C x }
    isTrivialFarOut := isTrivialFarOut_zero X
    exists_index_eq := ⟨_, isLinearization_deformationOperator X.isTwist h0 hm0, by
      have h1 := hp.index_eq_charge hX hz.isSolution hz.exists_norm_le
        (isLinearization_deformationOperator X.isTwist h0 hm0)
      have h2 : charge X.isLocalFrameOn (0 : Fin 4 → X → ℍ[ℝ]) = 0 := by
        simp [charge, chargeDensity, curvature_zero]
      rw [h2, mul_zero] at h1
      rw [List.length_nil, Nat.cast_zero, mul_zero]
      exact_mod_cast h1⟩ }

/-- **The number of solutions without insertions** on a space with circles is a sum of signs over
the classes of flat connections with trivial ends, and classes which are related by a double-valued
gauge transformation have the same sign. -/
theorem IsCircleMotion.exists_number_eq_sum
    (h : IsCircleMotion (𝓡 4) X.frame univ p ℓ γ Ξ) (hX : X.IsConnected)
    (hp : IsParallelField X.isLocalFrameOn p)
    (hγ : pairTwist γ' * pairTwist γ = -(pairTwist γ * pairTwist γ')) {κ : Type*} [Fintype κ]
    {B : κ → Fin 4 → X → ℍ[ℝ]} (hB : ∀ k, IsFlatConnection X (B k))
    (hB' : ∀ A, IsFlatConnection X A → ∃! k, IsGaugeEquivalent X.frame pairTwist A (B k)) :
    ∃ σ : κ → ℤˣ, number X [] = ∑ k, (σ k : ℤ) ∧
      ∀ k l w, IsDoubleGauge X.frame pairTwist w (B k) (B l) → σ k = σ l := by
  obtain ⟨N, hN⟩ := X.exists_structureFunction_le
  obtain ⟨K₀, hK₀⟩ := X.exists_isEmbedded
  have hinj := h.injective_deformationOperator (h0 := isConnection_zero _)
    (hm0 := memLp_deformationPotential_zero X) hX hp hγ fun A hA _ => by
      have h1 := hA 1
      rw [one_smul] at h1
      exact (hB' A (.of_isNear_zero h1.1 h1.2.1 h1.2.2)).exists
  let C : Insertions X.frame (Fin 2 → ℤˣ) (Fin ([] : List (Place X.toPiece)).length) (Fin 0) ℂ :=
    ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  have hC := h.isCountData_nil hX hp hγ hinj C
  have hm : ∀ {A}, IsFlatConnection X A →
      MemLp (deformationPotential X.isLocalFrameOn A) ∞ (frameVolume X.frame) := fun hA =>
    memLp_top_deformationPotential (fun i => (hA.isConnection i).1.continuous) hN
      hA.exists_norm_le.choose_spec
  have hsq : ∀ {A}, IsFlatConnection X A → ∃ σ : ℤˣ,
      insertionSign (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) C A isEmptyElim X.isTwist
        X.isComplexField = σ := fun {A} hA => by
    obtain ⟨⟨D, l⟩, hl, hinv⟩ := (isLinearization_deformationOperator X.isTwist hA.isConnection
      (hm hA)).isRegularInsertion (h.bijective_deformationOperator hX hp hγ hinj hA.isConnection
        hA.exists_norm_le hA.curvature_eq_zero (hm hA)) C isEmptyElim
    dsimp only at hl hinv
    have hD : IsAlmostComplex (leftJets X.isTwist X.isComplexField)
        (leftLp pairTwist X.isComplexField) D := by
      rw [hl.isLinearization.eq X.denseRange_smoothJet
        (isLinearization_sliceDeriv X.isTwist hA.isConnection (hm hA) hK₀ X.denseRange_smoothJet)]
      exact isAlmostComplex_sliceDeriv hA.isConnection X.isTwist hK₀ X.denseRange_smoothJet
        hC.hasCompactDomain X.isExhaustion X.isComplexField (hm hA) 0
    rw [insertionSign_eq X.isTwist hA.isConnection (hm hA) hK₀ X.denseRange_smoothJet
      hC.isAdmissible X.isComplexField hl hinv hD]
    rcases complexSign_eq_one_or (prodMap_comp_self (leftJets_comp_self X.isTwist X.isComplexField)
      (pointLeft_comp_self _)) (prodMap_comp_self (leftLp_comp_self pairTwist X.isComplexField)
        (valueLeft_comp_self _ ℂ)) hinv (hD.border _ _ _ _) with h1 | h1
    exacts [⟨1, h1⟩, ⟨-1, h1⟩]
  choose A hA hA0 hAB using fun k => (hB k).exists_isNear hX
  choose σ hσ using fun k => hsq (hB k)
  refine ⟨σ, ?_, fun k l w hw => Units.ext ?_⟩
  · rw [← hC.insertionCount_eq hX List.Pairwise.nil, insertionCount_eq_sum X.isTwist hK₀
      X.denseRange_smoothJet hC.isAdmissible X.isComplexField hC.hasCompactDomain X.isExhaustion hN
      ⟨0, fun i x => by simp⟩ (R := Finset.univ) (f := fun k => (A k, isEmptyElim))
      (fun k _ => ⟨⟨(hA k).isSolution, hA0 k⟩, isEmptyElim, Subsingleton.elim _ _⟩) fun z hz => ?_]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hσ k]
      exact (insertionSign_eq_of_isGaugeEquivalent X.isTwist hK₀ X.denseRange_smoothJet
        hC.isAdmissible X.isComplexField hC.hasCompactDomain X.isExhaustion hN (hB k).isConnection
        (hB k).exists_norm_le (hA k).exists_norm_le (hAB k) (Subsingleton.elim _ _)).symm
    · obtain ⟨k, hk, huniq⟩ := hB' z.1 (.of_isNear_zero hz.1.1.isConnection hz.1.2
        (hz.1.1.curvature_eq_zero X.isExhaustion (isConnection_zero _) (curvature_zero _) hz.1.2))
      exact ⟨k, ⟨Finset.mem_univ k, hk.trans (hAB k), Subsingleton.elim _ _⟩,
        fun l hl => huniq l (hl.2.1.trans (hAB l).symm)⟩
  · rw [← hσ, ← hσ]
    exact insertionSign_eq_of_isDoubleGauge X.isTwist hK₀ X.denseRange_smoothJet hC.isAdmissible
      hC.isAdmissible X.isComplexField hC.hasCompactDomain X.isExhaustion hN (hB k).isConnection
      (hB l).isConnection (hB k).exists_norm_le (hB l).exists_norm_le hw
      (fun a _ i x => (by rw [mul_zero, zero_mul] : (0 : ℍ[ℝ]) = _ * 0 * _)) isEmptyElim
      isEmptyElim (Subsingleton.elim _ _)

end FurtherProofs.PropertyP
