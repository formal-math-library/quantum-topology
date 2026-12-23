/-
Solutions with insertions near approximate ones are regular.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Approximate

/-!
# Solutions with insertions near approximate solutions

A solution with insertions near an approximate solution is regular, and its sign is the sign of the
linearised problem at the approximate solution.

## Main result

* `FurtherProofs.PropertyP.IsEndSystem.isRegularInsertion_of_near`: regularity and the sign.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {P : Perturbation (I := I) e q} [BoundarylessManifold I M]
  {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ}
  [SigmaCompactSpace M] [T2Space M] [Fintype G] {K₀ K c ε δ : ℝ≥0}
  {A : Fin 4 → M → ℍ[ℝ]} {ψ : (ι → ℍ[ℝ]) → ι → M}
  {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
  {ν : Type*} [Finite ν] {τ : M → ℝ} {Ψ : ν → TorusEnd e G} [FiniteDimensional ℂ Φ]

/-- **A solution with insertions near an approximate one** is regular, with the sign of the
linearised problem at the approximate one. -/
theorem IsEndSystem.isRegularInsertion_of_near (hτ : IsEndSystem τ Ψ) (hE : finrank ℝ E = 4)
    (ht : IsTwist e q) {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) (hK₀ : IsEmbedded he q K₀)
    {R : ℝ} (hP : P.HasCompactDomain) (hPK : P.majorant.bound ≤ K) (hC : C.IsAdmissible P)
    (hδ : 0 < δ) (hA : IsApproximateInsertion he P C A ψ l K c ε δ)
    (hε : ε ≤ insertionRadius K₀ K c δ) (hR : ∀ i x, R < τ x → selfDualCurvature he A i x = 0)
    (ha : ∃ K, ∀ i x, ‖A i x‖ ≤ K) {B : Fin 4 → M → ℍ[ℝ]} (hB : IsSolution he P B)
    (hb : ∃ K, ∀ i x, ‖B i x‖ ≤ K) {v : ι → ℍ[ℝ]} (hv : ‖v‖ ≤ insertionRadius K₀ K c δ)
    (h0 : C.value q B (ψ v) = 0)
    (h2 : eLpNorm (toForm (B - A)) 2 (frameVolume e) ≤ insertionRadius K₀ K c δ)
    (h4 : eLpNorm (toForm (B - A)) 4 (frameVolume e) ≤ insertionRadius K₀ K c δ)
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} (hD : IsLinearization he P A D) :
    IsRegularInsertion he P C B (ψ v) ∧ insertionSign P C B (ψ v) ht hs =
      complexSign ((leftJets ht hs).prodMap (pointLeft ι)) ((leftLp q hs).prodMap (valueLeft ι Φ))
        (border D l (C.derivPoints q A (ψ 0))) := by
  have hτ' := hτ.isExhaustion he
  have hd : DenseRange (smoothJet (twistForm q) imaginaryForms he) :=
    denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection hτ'
  obtain ⟨V, hV⟩ := hτ.exists_frameVolume_le he
  obtain ⟨χ, hχ⟩ := hτ'.exists_isSlowCutoff hτ.smul hV
  obtain ⟨N, hN⟩ := (hτ.hasTranslations he).exists_structureFunction_le he (hτ.isCompact_le 1)
  obtain ⟨η, hη0, hηδ, -, hη2, hη3, hη4⟩ := exists_insertionRadius_le (K₀ := K₀) (c := c) hPK hδ
  have hAc := hA.isConnection
  have hm := hA.isSliceBound.memLp_deformationPotential hAc
  obtain ⟨D', L, hD', hL, hLc, -⟩ := hA.exists_equiv
  obtain rfl : D' = D := hD'.eq hd hD
  have hDS := (isLinearization_sliceDeriv ht hAc hm hK₀ hd).eq hd hD
  have hr : insertionRadius K₀ K c δ ≤ η := by
    refine (le_mul_of_one_le_left' ?_).trans (hη3.trans (mul_le_of_le_one_left' (min_le_left _ _)))
    exact one_le_two.trans (le_mul_of_one_le_right' (one_le_pow₀ le_add_self))
  have h5 : ∀ {x : ℝ≥0∞}, x ≤ insertionRadius K₀ K c δ → x ≤ sliceRadius (max K₀ K) η := fun h =>
    h.trans (ENNReal.coe_le_coe.2 hη2)
  -- the solution in the slice
  obtain ⟨J, b, u, hJ, hJb, hbu, -, hJS⟩ := (hA.isSliceBound.mono
    (le_max_right K₀ K)).exists_sliceMap_eq ht hχ hτ' hAc hm hK₀ (le_max_left K₀ K) hd hη0
    (h5 (hA.eLpNorm_le.trans (ENNReal.coe_le_coe.2 hε))) hB.isLimitSolution
    (isWeakTransform_toForm he hB.isConnection hAc (h2.trans_lt ENNReal.coe_lt_top)) (h5 h2) (h5 h4)
  obtain ⟨w, hw, a, hwa⟩ := hτ.exists_isSmoothJet hE ht hAc hA.isSliceBound hK₀ hd hR hJS
  have hF := hAc.memLp_selfDualForm hA.eLpNorm_le
  have hw0 : sliceEquation he P A w = 0 := by
    refine hw.sliceEquation_eq_zero ht hAc hm hK₀ hd hF (Subtype.ext (Lp.ext (hJS.trans ?_)))
    filter_upwards [Lp.coeFn_neg hF.toLp, hF.coeFn_toLp] with x h2 h3
    exact (h2.trans (congrArg Neg.neg h3)).symm
  have hBw : IsGaugeEquivalent e q B (A + components w) := by
    refine hbu.isGaugeEquivalent ht hB.isConnection hAc hw.contMDiff (hJb.symm.trans ?_)
    filter_upwards [hw.ae_eq] with x hx
    rw [hx]
  obtain ⟨K₁, hK₁⟩ : ∃ K, ∀ i x, ‖(A + components w) i x‖ ≤ K := by
    obtain ⟨K, hK⟩ := ha
    exact ⟨K + a, fun i x =>
      norm_add_le_of_le (hK i x) ((PiLp.norm_apply_le (w x) i).trans (hwa x))⟩
  have hm' := memLp_top_deformationPotential
    (fun i => (hAc.add hw.isConnection i).1.continuous) hN hK₁
  -- the sign
  have h6 : 4 * ((c + 1) * (sliceBound P K₀ * η)) ≤ 1 := by
    refine le_trans ?_ (hη4.trans (min_le_left _ _))
    gcongr
    exact le_self_pow₀ le_add_self two_ne_zero
  have hψ := hA.isConditionChart hC ht hK₀ hd hηδ
    ((by gcongr; exact le_self_add : _ ≤ 4 * ((c + 1) * (sliceBound P K₀ * η))).trans h6)
    ((by gcongr; exact le_self_add : _ ≤ 4 * ((c + 1) ^ 2 * (sliceBound P K₀ * η))).trans
      (hη4.trans (min_le_right _ _)))
  have h7 : ((c + 1 : ℝ≥0) : ℝ) * (sliceBound P K₀ * ‖J‖) < 1 := by
    have h8 : (4 * ((c + 1 : ℝ≥0) * (sliceBound P K₀ * η)) : ℝ) ≤ 1 := by exact_mod_cast h6
    have h9 : ((c + 1 : ℝ≥0) : ℝ) * (sliceBound P K₀ * ‖J‖) ≤
      (c + 1 : ℝ≥0) * (sliceBound P K₀ * η) := by gcongr
    linarith
  have hsign := hψ.insertionSign_eq ht hAc hm hK₀ hd hC hτ' hs hP (hDS ▸ hL) (c := (c + 1 : ℝ≥0))
    (by positivity) (fun y => (hLc y).trans (by gcongr; exact le_self_add)) hw hw0 hJ h7 hm'
    (hv.trans (by exact_mod_cast hr))
  rw [← insertionSign_eq_of_isGaugeEquivalent ht hK₀ hd hC hs hP hτ' hN hB.isConnection hb
    ⟨K₁, hK₁⟩ hBw h0, hDS] at hsign
  refine ⟨?_, hsign⟩
  by_contra hreg
  rw [insertionSign, dif_neg hreg] at hsign
  have h8 := complexSign_eq_one_or
    (prodMap_comp_self (leftJets_comp_self ht hs) (pointLeft_comp_self ι))
    (prodMap_comp_self (leftLp_comp_self q hs) (valueLeft_comp_self ι Φ)) ⟨L, hL.symm⟩
    ((hDS ▸ isAlmostComplex_sliceDeriv hAc ht hK₀ hd hP hτ' hs hm 0).border _ _ _ _)
  rw [← hsign] at h8
  simp at h8

end FurtherProofs.PropertyP
