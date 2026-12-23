import Canon.Lemmas.Analysis.EllipticFredholm.Model
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.BoundedGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.ClassIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Index.FlatModelIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.TorusEnds

/-!
# The index on manifolds with torus ends

The linearised equation at a bounded connection of finite energy, which is anti-self-dual far out,
is Fredholm on a manifold with torus ends.  Up to a constant, which depends on the manifold only,
its index is twice the charge.

## Main results

* `FurtherProofs.PropertyP.isFredholm_sliceDeriv_of_gaugeTransform`,
  `FurtherProofs.PropertyP.IsLinearization.exists_gaugeTransform`: gauge transformations keep the
  index.
* `FurtherProofs.PropertyP.InClass.isFredholm_index`: the index in a class of connections.
* `FurtherProofs.PropertyP.IsEndSystem.index_eq`: the index formula.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {he : IsLocalFrameOn I E ∞ e univ} {A B : Fin 4 → M → ℍ[ℝ]} {τ : M → ℝ}
  {P : Perturbation (I := I) e q}
  {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}

/-- A gauge transformation does not change the index. -/
theorem isFredholm_sliceDeriv_of_gaugeTransform (ht : IsTwist e q) {C : ℝ≥0}
    (hC : IsEmbedded he q C) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    {u : M → ℍ[ℝ]}
    (hu : u ∈ gaugeGroup I q) (hb : ∃ C, ∀ i x, ‖frameDeriv e i u x‖ ≤ C)
    (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hA' : IsConnection I q (gaugeTransform e (fun y => (u y)⁻¹) A))
    (hm' : MemLp (deformationPotential he (gaugeTransform e (fun y => (u y)⁻¹) A)) ∞
      (frameVolume e)) (h : IsFredholm (sliceDeriv P ht hA' hm' hC hd 0)) :
    IsFredholm (sliceDeriv P ht hA hm hC hd 0) ∧
      (sliceDeriv P ht hA hm hC hd 0).toLinearMap.index =
        (sliceDeriv P ht hA' hm' hC hd 0).toLinearMap.index := by
  have h1 := sliceDeriv_conjugateJets (P := P) ht hA hm hC hd hu hb hA' hm'
  obtain ⟨U, hU⟩ : (conjugateJets he hu hb ht).IsInvertible := isInvertible_twistedJetMul he ht _ _
    (isBoundedField_twistForm (inv_mem_gaugeGroup hu) (exists_norm_frameDeriv_inv_le hu hb))
    (isTwistedField_twistForm (inv_mem_gaugeGroup hu))
    (twistForm_twistForm_inv (ne_zero_of_mem_gaugeGroup hu))
    (twistForm_inv_twistForm (ne_zero_of_mem_gaugeGroup hu))
  obtain ⟨V, hV⟩ : (conjugateLp (q := q) hu hb).IsInvertible := isInvertible_twistedField _ _
    (isBoundedField_twistForm (inv_mem_gaugeGroup hu)
      (exists_norm_frameDeriv_inv_le hu hb)).memLp_top
    (isTwistedField_twistForm (inv_mem_gaugeGroup hu))
    (twistForm_twistForm_inv (ne_zero_of_mem_gaugeGroup hu))
    (twistForm_inv_twistForm (ne_zero_of_mem_gaugeGroup hu))
  rw [← hU, ← hV] at h1
  have h2 := EllipticFredholm.isFredholm_conj h U.symm V.symm
  have h3 : V.symm.toContinuousLinearMap ∘L sliceDeriv P ht hA' hm' hC hd 0 ∘L
      U.symm.symm.toContinuousLinearMap = sliceDeriv P ht hA hm hC hd 0 := by
    ext1 J
    have h4 := DFunLike.congr_fun h1 J
    exact (congrArg V.symm h4).trans (V.symm_apply_apply _)
  rw [← h3]
  exact ⟨h2.1, h2.2.1⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [Fintype G] in
/-- Gauge transformations between bounded connections have bounded derivatives. -/
theorem exists_norm_frameDeriv_inv_le_of_bounded {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q)
    (hA : ∃ C, ∀ i x, ‖A i x‖ ≤ C) (hA' : ∃ C, ∀ i x, ‖gaugeTransform e u A i x‖ ≤ C) :
    ∃ C, ∀ i x, ‖frameDeriv e i (fun y => (u y)⁻¹) x‖ ≤ C := by
  refine exists_norm_frameDeriv_inv_le hu ?_
  obtain ⟨C, hC⟩ := hA
  obtain ⟨D, hD⟩ := hA'
  refine ⟨D + C, fun i x => ?_⟩
  have h1 : frameDeriv e i u x = u x * gaugeTransform e u A i x - A i x * u x := by
    rw [gaugeTransform, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hu x), one_mul, one_mul, add_sub_cancel_left]
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, hu.2.1, one_mul, mul_one]
  exact add_le_add (hD i x) (hC i x)

/-- **Gauge transformations do not change the index** of the linearised equation at bounded
connections. -/
theorem IsLinearization.exists_gaugeTransform (hD : IsLinearization he P A D)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (ht : IsTwist e q) {C : ℝ≥0}
    (hC : IsEmbedded he q C) (hA : IsConnection I q A) (hAb : ∃ C, ∀ i x, ‖A i x‖ ≤ C)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup I q)
    (hAb' : ∃ C, ∀ i x, ‖gaugeTransform e g A i x‖ ≤ C) :
    ∃ D', IsLinearization he P (gaugeTransform e g A) D' ∧
      (IsFredholm D' → IsFredholm D ∧ D.toLinearMap.index = D'.toLinearMap.index) := by
  have hbound : ∀ {A : Fin 4 → M → ℍ[ℝ]}, IsConnection I q A → (∃ C, ∀ i x, ‖A i x‖ ≤ C) →
      MemLp (deformationPotential he A) ∞ (frameVolume e) := fun hA ⟨C, hC⟩ =>
    memLp_top_deformationPotential (fun i => (hA i).1.continuous) hN hC
  have hA' := hA.gaugeTransform ht he hg
  refine ⟨_, isLinearization_sliceDeriv ht hA' (hbound hA' hAb') hC hd, fun h => ?_⟩
  have h1 := isFredholm_sliceDeriv_of_gaugeTransform (P := P) ht hC hd (inv_mem_gaugeGroup hg)
    (exists_norm_frameDeriv_inv_le_of_bounded hg hAb hAb') hA (hbound hA hAb)
  simp only [inv_inv] at h1
  rw [hD.eq hd (isLinearization_sliceDeriv ht hA (hbound hA hAb) hC hd)]
  exact h1 hA' (hbound hA' hAb') h

/-- **The index of the linearised equation in a class of connections.** -/
theorem InClass.isFredholm_index (h : InClass e q B A) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (ht : IsTwist e q) {C : ℝ≥0}
    (hC : IsEmbedded he q C) (hP : P.HasCompactDomain) (hA : IsConnection I q A)
    (hAb : ∃ C, ∀ i x, ‖A i x‖ ≤ C) (hB : IsConnection I q B) (hBb : ∃ C, ∀ i x, ‖B i x‖ ≤ C)
    {hm : MemLp (deformationPotential he B) ∞ (frameVolume e)}
    (hF : IsFredholm (deformationOperator ht hB hm)) (hD : IsLinearization he P A D) :
    IsFredholm D ∧ D.toLinearMap.index = (deformationOperator ht hB hm).toLinearMap.index := by
  obtain ⟨u, hu, hu'⟩ := h
  have hd : DenseRange (smoothJet (twistForm q) imaginaryForms he) :=
    denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection hτ
  have hA' := hA.gaugeTransform ht he hu
  have hAb' := hu'.exists_norm_le_of_bounded hBb
  have hm' : MemLp (deformationPotential he (gaugeTransform e u A)) ∞ (frameVolume e) := by
    obtain ⟨K, hK⟩ := hAb'
    exact memLp_top_deformationPotential (fun i => (hA' i).1.continuous) hN hK
  obtain ⟨D', hD', h1⟩ := hD.exists_gaugeTransform hd hN ht hC hA hAb hu hAb'
  obtain ⟨K, hK⟩ := hBb
  have h2 := isFredholm_of_sub_mem_approximable hF (hu'.sliceDeriv_sub_mem_approximable hτ hτG hN hK
    ht hA' hB hm' hm hC hd hP)
  rw [hD'.eq hd (isLinearization_sliceDeriv ht hA' hm' hC hd)] at h1
  exact ⟨(h1 h2.1).1, (h1 h2.1).2.trans h2.2⟩

/-- **The index formula.**  The index of the linearised equation at a bounded connection of finite
energy which is anti-self-dual on the torus ends is its charge, up to a constant. -/
theorem IsEndSystem.index_eq [IsKleinFour G] {κ : Type} [Finite κ] [Nonempty κ]
    {Φ : κ → TorusEnd e G} (h : IsEndSystem τ Φ) (ht : IsTwist e q) (hq : HasNoInvariants q)
    {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
    {hm0 : MemLp (deformationPotential he 0) ∞ (frameVolume e)} (hP : P.HasCompactDomain)
    (hA : IsConnection I q A) (hAb : ∃ C, ∀ i x, ‖A i x‖ ≤ C)
    (hE : Integrable (energyDensity he A) (frameVolume e))
    (hA0 : ∃ R, ∀ x, R ≤ τ x → ∀ i, selfDualCurvature he A i x = 0)
    (hD : IsLinearization he P A D) : IsFredholm D ∧ (D.toLinearMap.index : ℝ) =
      (deformationOperator ht h0 hm0).toLinearMap.index + 2 * charge he A := by
  obtain ⟨σ, v, B, hB, g, hg, hgB⟩ := h.exists_isNear_isFlatModel (he := he) ht hq hA hE hA0
  obtain ⟨N, hN⟩ := (h.hasTranslations he).exists_structureFunction_le he (h.isCompact_le 1)
  obtain ⟨S, hS⟩ := h.exists_isSobolevPiece_univ he
  have hBb : ∃ K, ∀ i x, ‖B i x‖ ≤ K := by
    obtain ⟨K, hK⟩ := hB.exists_norm_le h.toIsTorusTime
    choose L hL using fun i => (h.isCompact_le 1).exists_bound_of_continuousOn
      (hB.isConnection i).1.continuous.continuousOn
    refine ⟨max K (∑ i, |L i|), fun i x => ?_⟩
    rcases le_total (τ x) 1 with hx | hx
    · exact (hL i x hx).trans (((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |L i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i))).trans (le_max_right _ _))
    · exact (hK i x hx).trans (le_max_left _ _)
  have hm : MemLp (deformationPotential he B) ∞ (frameVolume e) := by
    obtain ⟨K, hK⟩ := hBb
    exact memLp_top_deformationPotential (fun i => (hB.isConnection i).1.continuous) hN hK
  have h1 := hB.index_deformationOperator_eq (ht := ht) (h0 := h0) (hm0 := hm0)
    (hB' := hB.isConnection) (hm := hm) h hq
  have h2 := InClass.isFredholm_index (P := P) ⟨g, hg, hgB⟩ (h.isExhaustion he) h.smul hN ht
    ((h.isExhaustion he).isEmbedded he hS q) hP hA hAb hB.isConnection hBb h1.1 hD
  have hE' : Integrable (energyDensity he (gaugeTransform e g A)) (frameVolume e) := by
    rwa [show energyDensity he (gaugeTransform e g A) = energyDensity he A from
      funext (energyDensity_gaugeTransform hg hA)]
  have hA' := hA.gaugeTransform ht he hg
  have h3 : charge he (gaugeTransform e g A) = charge he B :=
    charge_eq_of_memLp he (h.isExhaustion he) (fun i => (hA' i).1) (fun i => (hA' i).2.1)
      (fun i => (hB.isConnection i).1) (fun i => (hB.isConnection i).2.1) hE'
      (hB.integrable_energyDensity h) (fun i => memLp_piLp_iff.1 hgB.symm.memLp_two i)
      fun i => memLp_piLp_iff.1 hgB.symm.memLp_four i
  refine ⟨h2.1, ?_⟩
  rw [h2.2, h1.2, ← h3, charge_gaugeTransform hg hA]

end FurtherProofs.PropertyP
