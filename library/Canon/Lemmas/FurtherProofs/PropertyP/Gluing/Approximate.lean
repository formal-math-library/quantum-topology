/-
The number of solutions on a manifold with torus ends from approximate solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Volume
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.ApproximateCount
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.FarOut
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.SlowCutoff
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.TorusEnds

/-!
# Approximate solutions

An approximate solution solves the perturbed equation of anti-self-duality up to a small error, and
its linearised equation is invertible, all with given constants.  On a manifold with torus ends the
number of solutions is the sum of the signs of finitely many approximate solutions, if every
solution is close to one of them.

## Main definitions

* `FurtherProofs.PropertyP.IsApproximate he P A K c κ`: approximate solutions.
* `FurtherProofs.PropertyP.countRadius C K c`: the distance up to which solutions are counted.

## Main result

* `FurtherProofs.PropertyP.IsEndSystem.solutionCount_eq_sum_solutionSign`: the number.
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
  {P : Perturbation (I := I) e q} {A A₀ : Fin 4 → M → ℍ[ℝ]} {C K K' c κ : ℝ≥0}

theorem IsSliceBound.mono (h : IsSliceBound he P A K) (hK : K ≤ K') : IsSliceBound he P A K' where
  structureFunction_le x i j k := (h.structureFunction_le x i j k).trans hK
  potential_le x := (h.potential_le x).trans hK
  curvature_le i x := (h.curvature_le i x).trans hK
  hasGap φ hφ := (h.hasGap φ hφ).trans (mul_le_mul' (ENNReal.coe_le_coe.2 hK) le_rfl)
  bound_le := h.bound_le.trans hK

/-- The part of order zero of the deformation operator is bounded. -/
theorem IsSliceBound.memLp_deformationPotential (h : IsSliceBound he P A K)
    (hA : IsConnection I q A) : MemLp (deformationPotential he A) ∞ (frameVolume e) :=
  memLp_top_of_bound (E := FormSpace →L[ℝ] FormSpace)
    (continuous_deformationPotential he fun i => (hA i).1.continuous).aestronglyMeasurable K
    (ae_of_all _ h.potential_le)

variable [BoundarylessManifold I M]

/-- The connection `A` solves the perturbed equation of anti-self-duality up to an error of norm
`κ`, its constants are at most `K`, and the inverse of the linearised equation is at most `c`. -/
structure IsApproximate (he : IsLocalFrameOn I E ∞ e univ) (P : Perturbation (I := I) e q)
    (A : Fin 4 → M → ℍ[ℝ]) (K c κ : ℝ≥0) : Prop where
  isConnection : IsConnection I q A
  isSliceBound : IsSliceBound he P A K
  eLpNorm_le : eLpNorm (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e) ≤ κ
  exists_equiv : ∃ L : TwistedJets (twistForm q) imaginaryForms he ≃L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e),
    IsLinearization he P A L ∧ ∀ w, ‖L.symm w‖ ≤ c * ‖w‖

/-- The norm up to which the equation in the slice is nearly linear. -/
private def slopeRadius (C K c : ℝ≥0) : ℝ≥0 :=
  (4 * ((c + 1) * (32 * C ^ 2 + (4 * K + (4 * K * C) ^ 2))) + 1)⁻¹

/-- **The distance up to which solutions are counted** by approximate solutions with constants `K`
and `c`, if `C` is the constant of the embedding in `L⁴`. -/
def countRadius (C K c : ℝ≥0) : ℝ≥0 :=
  min (sliceRadius (max C K) (slopeRadius C K c)) (slopeRadius C K c / (2 * (c + 1)))

theorem countRadius_pos (C K c : ℝ≥0) : 0 < countRadius C K c := by
  have h : 0 < slopeRadius C K c := by
    rw [slopeRadius]
    positivity
  exact lt_min (sliceRadius_pos _ h) (by positivity)

variable [SigmaCompactSpace M] [T2Space M] [Fintype G] {τ : M → ℝ}

/-- **Small forms which correct an approximate solution are smooth and bounded** on a manifold whose
ends have translations. -/
theorem HasTranslations.exists_isSmoothJet (h : HasTranslations e τ) (hτ : IsExhaustion e τ)
    {S : ℝ≥0} (hS : IsSobolevPiece I e univ S) (hE : finrank ℝ E = 4)
    (ht : IsTwist e q) (hA : IsConnection I q A) (hK : IsSliceBound he P A K)
    (hC : IsEmbedded he q C) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) {R L : ℝ}
    (hL : ∀ x, R ≤ τ x → ‖selfDualForm (selfDualCurvature he A) x‖ ≤ L)
    {J : TwistedJets (twistForm q) imaginaryForms he}
    (hJ : (sliceMap P ht hA (hK.memLp_deformationPotential hA) hC hd J).1 =ᵐ[frameVolume e]
      fun x => -selfDualForm (selfDualCurvature he A + P.toFun A) x) :
    ∃ w, IsSmoothJet J w ∧ ∃ B, ∀ x, ‖w x‖ ≤ B := by
  have := isOpenPosMeasure_frameVolume he
  have hF : ContMDiff I 𝓘(ℝ, FormSpace) ∞ (selfDualForm (selfDualCurvature he A + P.toFun A)) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
      (contMDiff_pi_space.2 (Fin.cases contMDiff_const fun i =>
        ((contMDiff_curvature he (fun i => (hA i).1) _ _).add
          (contMDiff_curvature he (fun i => (hA i).1) _ _)).add (P.contMDiff i hA)))
  obtain ⟨w, hw⟩ := exists_isSmoothJet_of_sliceMap ht hA (hK.memLp_deformationPotential hA) hC hd hE
    hτ hK.structureFunction_le (hτ.eLpNorm_four_le hS) hF.neg hJ
  have h0 : sliceEquation he P A w = 0 := by
    refine ((continuous_sliceEquation P hA hw.isConnection).ae_eq_iff_eq (frameVolume e)
      continuous_zero).1 ?_
    filter_upwards [coeFn_sliceMap (P := P) ht hA (hK.memLp_deformationPotential hA) hC hd hw, hJ]
      with x h1 h2
    rw [h2, sliceEquation_zero] at h1
    exact (sub_eq_iff_eq_add.1 h1.symm).trans (neg_add_cancel _)
  exact ⟨w, hw, h.exists_norm_le_of_sliceEquation hτ.contMDiff.continuous hτ.isCompact_le hA
    (fun x _ => hK.potential_le x) hL hw.contMDiff hw.isConnection
    ⟨hw.contMDiff.continuous.aestronglyMeasurable, (hw.eLpNorm_le hC).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)⟩ fun x _ => congrFun h0 x⟩

variable {ν : Type*} {Φ : ν → TorusEnd e G}

/-- Small forms which correct an approximate solution on a manifold with torus ends. -/
theorem IsEndSystem.exists_isSmoothJet (hτ : IsEndSystem τ Φ) (hE : finrank ℝ E = 4)
    (ht : IsTwist e q) (hA : IsConnection I q A) (hK : IsSliceBound he P A K)
    (hC : IsEmbedded he q C) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) {R : ℝ}
    (hR : ∀ i x, R < τ x → selfDualCurvature he A i x = 0)
    {J : TwistedJets (twistForm q) imaginaryForms he}
    (hJ : (sliceMap P ht hA (hK.memLp_deformationPotential hA) hC hd J).1 =ᵐ[frameVolume e]
      fun x => -selfDualForm (selfDualCurvature he A + P.toFun A) x) :
    ∃ w, IsSmoothJet J w ∧ ∃ B, ∀ x, ‖w x‖ ≤ B := by
  obtain ⟨S, hS⟩ := hτ.exists_isSobolevPiece_univ he
  refine (hτ.hasTranslations he).exists_isSmoothJet (hτ.isExhaustion he) hS hE ht hA hK hC hd
    (R := R + 1) (L := 0) (fun x hx => ?_) hJ
  have h1 : selfDualForm (selfDualCurvature he A) x = 0 := by
    ext i : 1
    exact Fin.cases rfl (fun i => hR i x (by linarith)) i
  rw [h1, norm_zero]

variable [Finite ν]

/-- **The number of solutions from approximate solutions** on a manifold with torus ends. -/
theorem IsEndSystem.solutionCount_eq_sum_solutionSign (hτ : IsEndSystem τ Φ)
    (hE : finrank ℝ E = 4) (ht : IsTwist e q) {s : M → ℍ[ℝ]} (hs : IsComplexField he G s)
    (hC : IsEmbedded he q C) {R : ℝ} (hP : P.HasCompactDomain) (hPK : P.majorant.bound ≤ K)
    (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
    {ι : Type*} [Fintype ι] {A : ι → Fin 4 → M → ℍ[ℝ]} (hA : ∀ k, IsApproximate he P (A k) K c κ)
    (hnear : ∀ k, IsNear e (A k) A₀)
    (hint : ∀ k, Integrable (energyDensity he (A k)) (frameVolume e))
    (hR : ∀ k i x, R < τ x → selfDualCurvature he (A k) i x = 0) (hκ : κ ≤ countRadius C K c)
    (hclose : ∀ B, IsSolution he P B → IsNear e B A₀ → ∃ k B', IsGaugeEquivalent e q B B' ∧
      eLpNorm (toForm (B' - A k)) 2 (frameVolume e) ≤ countRadius C K c ∧
      eLpNorm (toForm (B' - A k)) 4 (frameVolume e) ≤ countRadius C K c)
    (hsep : ∀ k l, k ≠ l → ∀ u ∈ gaugeGroup I q,
      (4 * ((c + 1) * κ) : ℝ≥0) <
        eLpNorm (toForm (gaugeTransform e u (A k) - A l)) 2 (frameVolume e)) :
    solutionCount P A₀ ht hs = ∑ k, solutionSign P (A k) ht hs := by
  have hτ' := hτ.isExhaustion he
  have hd : DenseRange (smoothJet (twistForm q) imaginaryForms he) :=
    denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection hτ'
  obtain ⟨D, hD⟩ := hτ.exists_frameVolume_le he
  obtain ⟨χ, hχ⟩ := hτ'.exists_isSlowCutoff hτ.smul hD
  obtain ⟨N, hN⟩ := (hτ.hasTranslations he).exists_structureFunction_le he (hτ.isCompact_le 1)
  set η := slopeRadius C K c with hη
  set S : ℝ≥0 := 32 * C ^ 2 + (4 * K + (4 * K * C) ^ 2) with hS
  have hη0 : 0 < η := by
    rw [hη, slopeRadius]
    positivity
  have h1 : κ ≤ sliceRadius (max C K) η := hκ.trans (min_le_left _ _)
  have h2 : 2 * ((c + 1) * κ) ≤ η := by
    have h3 : κ ≤ η / (2 * (c + 1)) := hκ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h3
    exact (le_of_eq (by ring)).trans h3
  have h3 : 4 * ((c + 1) * sliceBound P C * η) ≤ 1 := by
    have h4 : sliceBound P C ≤ S := by
      rw [sliceBound, perturbationBound, hS]
      gcongr
    have h5 : (4 * ((c + 1) * S) + 1) * η = 1 := mul_inv_cancel₀ (by positivity)
    calc 4 * ((c + 1) * sliceBound P C * η) ≤ 4 * ((c + 1) * S * η) := by gcongr
      _ = 4 * ((c + 1) * S) * η := (mul_assoc _ _ _).symm
      _ ≤ (4 * ((c + 1) * S) + 1) * η := by gcongr; exact le_self_add
      _ = 1 := h5
  have hm := fun k => (hA k).isSliceBound.memLp_deformationPotential (hA k).isConnection
  choose L hL hLc using fun k => (hA k).exists_equiv
  have hL' : ∀ k, sliceDeriv P ht (hA k).isConnection (hm k) hC hd 0 = L k := fun k =>
    (isLinearization_sliceDeriv ht (hA k).isConnection (hm k) hC hd).eq hd (hL k)
  rw [solutionCount_eq_sum_complexSign ht hs hC hd hP hN hτ' hχ hA₀ (fun k => (hA k).isConnection)
    hnear hint hm (fun k => (hA k).isSliceBound.mono (le_max_right C K)) (le_max_left C K) hη0 hL'
    (c := c + 1) (by positivity) (fun k w => (hLc k w).trans (mul_le_mul_of_nonneg_right
      (by simp) (norm_nonneg w))) h3 (fun k => (hA k).eLpNorm_le) h1 h2 (fun k J _ hJ =>
      hτ.exists_isSmoothJet hE ht (hA k).isConnection (hA k).isSliceBound hC hd (hR k) hJ)
    (fun B hB hB₀ => ?_) hsep]
  · exact Finset.sum_congr rfl fun k _ => (solutionSign_eq ht hs (hA k).isConnection (hm k) hC hd
      ⟨L k, hL k, ⟨L k, rfl⟩⟩).symm
  · obtain ⟨k, B', hB', h4, h5⟩ := hclose B hB hB₀
    have h6 : (countRadius C K c : ℝ≥0∞) ≤ sliceRadius (max C K) η :=
      ENNReal.coe_le_coe.2 (min_le_left _ _)
    exact ⟨k, B', hB', h4.trans h6, h5.trans h6⟩

end FurtherProofs.PropertyP
