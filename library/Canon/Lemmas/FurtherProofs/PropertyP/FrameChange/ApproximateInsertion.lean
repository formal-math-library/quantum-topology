/-
Regular solutions with insertions are approximate solutions for nearby frames.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.ApproximateSolutions
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.ConditionModel
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.NearBorder
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TruncateInsertions
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Comparison

/-!
# Regular solutions for nearby frames

A regular solution with insertions is an approximate solution with insertions for all frames which
are close and equal on the regions of the insertions.  The constants do not depend on the frame, and
the signs are the same.

## Main results

* `FurtherProofs.PropertyP.IsRegularInsertion.exists_isApproximateInsertion_frame`: the theorem.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {hf : IsLocalFrameOn I E ∞ f univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {ι κ Φ : Type*} {C : Insertions e G ι κ Φ}
  {B : Fin 4 → M → ℍ[ℝ]} {x : ι → M}

/-- Forms have the same components where the frames are equal. -/
private theorem formIn_eq_of_mem (hef : ∀ y ∈ ⋃ i, C.region i, ∀ i, f i y = e i y) :
    ∀ y ∈ ⋃ i, C.region i, ∀ i, formIn he f B i y = B i y := fun y hy i => by
  have h1 : frameMatrix he f y = 1 := frameMatrix_eq he fun i => by
    simp [Matrix.one_apply, hef y hy i]
  simp [formIn, h1, Matrix.one_apply]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) f q} {K : Set M}

/-- The energy bounds the curvature of a solution on a compact set and its norm. -/
private theorem exists_curvature_bounds (hB : IsSolution he P B) {K : Set M} (hK : IsCompact K) :
    ∃ B₁ F : ℝ≥0, (∀ y ∈ K, ∀ i j, ‖curvature he B i j y‖ ≤ B₁) ∧
      ∀ i j, eLpNorm (curvature he B i j) 2 (frameVolume e) ≤ F := by
  have hEc : Continuous fun y => √(energyDensity he B y) :=
    hB.isConnection.continuous_energyDensity.sqrt
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn hEc.continuousOn
  have hE2 : MemLp (fun y => √(energyDensity he B y)) 2 (frameVolume e) :=
    (memLp_two_iff_integrable_sq hEc.aestronglyMeasurable).2 (hB.integrable.congr
      (ae_of_all _ fun y => (Real.sq_sqrt (energyDensity_nonneg he B y)).symm))
  refine ⟨B₁.toNNReal, (eLpNorm (fun y => √(energyDensity he B y)) 2 (frameVolume e)).toNNReal,
    fun y hy i j => ?_, fun i j => ?_⟩
  · exact (norm_curvature_le_sqrt he B y i j).trans ((le_abs_self _).trans ((hB₁ y hy).trans
      (Real.le_coe_toNNReal _)))
  · exact (eLpNorm_mono_real fun y => norm_curvature_le_sqrt he B y i j).trans
      (ENNReal.coe_toNNReal hE2.2.ne).ge

variable [BoundarylessManifold I M] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]

/-- The derivatives of the conditions in the points are the same for both frames. -/
private theorem derivPoints_push_refl (hef : ∀ y ∈ ⋃ i, C.region i, ∀ i, f i y = e i y)
    (hB : IsConnection I q (formIn he f B)) (hC : C.IsAdmissible P)
    (hC' : (C.push (isFrameDiffeo_refl f G) he hf).IsAdmissible P')
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (hx : ∀ i, x i ∈ C.region i) :
    (C.push (isFrameDiffeo_refl f G) he hf).derivPoints q (formIn he f B) x =
      C.derivPoints q B x := by
  exact ContinuousLinearMap.ext fun ξ => funext fun a =>
    (C.isImage_push_refl he hf hrun hef).derivPoints_eq
      (isFrameIdentification_ofSet (isOpen_iUnion hC.isOpen_region) fun y hy i => (hef y hy i).symm)
      hC.isTransportWeight hC'.isTransportWeight hC'.contMDiff_place hrun hB
      (fun y hy => formIn_eq_of_mem hef y (mem_iUnion_of_mem a hy)) (hC.isOpen_region a)
      (subset_iUnion C.region a) (hx a) rfl ξ

variable [SigmaCompactSpace M] [Fintype ι] {θ : ℝ}
  {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
  {D' : TwistedJets (twistForm q) imaginaryForms hf →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)}
  {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
  {T : TwistedJets (twistForm q) imaginaryForms he ≃L[ℝ]
    TwistedJets (twistForm q) imaginaryForms hf}

/-- A solution with insertions is an approximate one for nearby frames, if the linearised problem
for the frame is invertible. -/
private theorem isApproximateInsertion_formIn (h : IsFrameNear he f K θ) (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ 1 / 8) (hB : IsSolution he P B) (ht : IsTwist e q) (ht' : IsTwist f q)
    (hPP' : IsSameTerm he P P') (hsupp : P'.support = P.support) (hC : C.IsAdmissible P)
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (hKC : Disjoint (⋃ i, C.region i) K) {ψ : (ι → ℍ[ℝ]) → ι → M} {δ δ' K₁ c ε F : ℝ≥0}
    (hK₁ : IsSliceBound hf P' (formIn he f B) K₁)
    (hF : ∀ i j, eLpNorm (curvature he B i j) 2 (frameVolume e) ≤ F)
    (hε : 2 ^ 15 * (F + 1) * θ ≤ ε) (hδ : (δ' : ℝ) = δ / (2 * 512))
    (hψ : ∀ v, ‖v‖ ≤ δ → ∀ i, ψ v i ∈ C.domain i) (hval : C.value q B (ψ 0) = 0)
    (hl : ∀ J ∈ vanishingJets he (⋃ i, C.region i), l J = 0)
    (hTc : ∀ J, ‖T.symm J‖ ≤ 512 * ‖J‖) (hT : ∀ J, (T J).1.1 =ᵐ[frameVolume f] fun x =>
      jetTurn FormSpace (frameMatrix he f x) (J.1.1 x))
    (hD' : IsLinearization hf P' (formIn he f B) D')
    {Q : (TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])) ≃L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) × (ι → ℍ[ℝ] × Φ)}
    {Q' : (TwistedJets (twistForm q) imaginaryForms hf × (ι → ℍ[ℝ])) ≃L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f) × (ι → ℍ[ℝ] × Φ)}
    (hQ' : border D' (l ∘L T.symm.toContinuousLinearMap) (C.derivPoints q B (ψ 0)) =
      Q'.toContinuousLinearMap) (hQ'c : ∀ w, ‖Q'.symm w‖ ≤ c * ‖w‖)
    (hz : ∀ y, ‖Q'.symm (0, y) - (T (Q.symm (0, y)).1, (Q.symm (0, y)).2)‖ ≤
      δ / (2 * 512) * ‖y‖)
    (hmod : IsConditionModel he B C ψ (Q.symm.toContinuousLinearMap ∘L .inr ℝ _ _) (1 / 4) δ) :
    IsApproximateInsertion hf P' (C.push (isFrameDiffeo_refl f G) he hf) (formIn he f B) ψ
      (l ∘L T.symm.toContinuousLinearMap) K₁ c ε δ' := by
  have hA := hB.isConnection
  have hef : ∀ y ∈ ⋃ i, C.region i, ∀ i, f i y = e i y := fun y hy i =>
    h.eq_of_notMem i (disjoint_left.1 hKC hy)
  have hBf := hA.formIn ht ht' he hf
  have hCC := C.isImage_push_refl he hf hrun hef
  have hC' : (C.push (isFrameDiffeo_refl f G) he hf).IsAdmissible P' :=
    hC.push (isFrameDiffeo_refl f G) he hf (hsupp.trans (image_id _).symm)
  have hac : frameVolume e ≪ frameVolume f :=
    Measure.absolutelyContinuous_of_le_smul (h.frameVolume_ge hf hθ)
  have hδ' : (δ' : ℝ) ≤ δ := by
    rw [hδ]
    exact div_le_self δ.coe_nonneg (by norm_num)
  have hx : ∀ i, ψ 0 i ∈ C.region i := fun i => hC.domain_subset i (hψ 0 (by simp) i)
  have h1 : border D' (l ∘L T.symm.toContinuousLinearMap)
      ((C.push (isFrameDiffeo_refl f G) he hf).derivPoints q (formIn he f B) (ψ 0)) =
        Q'.toContinuousLinearMap := by
    rw [derivPoints_push_refl hef hBf hC hC' hrun hx, hQ']
  have h2 : IsConditionModel hf (formIn he f B) (C.push (isFrameDiffeo_refl f G) he hf) ψ
      (Q'.symm.toContinuousLinearMap ∘L .inr ℝ _ _) (1 / 4) δ' := by
    rw [hδ]
    exact hmod.changeFrame (by norm_num) hTc hac hT hef hC hC' hrun hCC hBf (formIn_eq_of_mem hef)
      hψ hz
  have hU' : ⋃ i, (C.push (isFrameDiffeo_refl f G) he hf).region i = ⋃ i, C.region i :=
    iUnion_congr fun i => (hCC.region_eq i).trans (image_id _)
  have h3 : ∀ {J : TwistedJets (twistForm q) imaginaryForms hf}, J ∈ vanishingJets hf
      (⋃ i, (C.push (isFrameDiffeo_refl f G) he hf).region i) →
        (l ∘L T.symm.toContinuousLinearMap) J = 0 := fun {J} hJ => by
    have h5 : T.symm J ∈ vanishingJets he (⋃ i, C.region i) :=
      symm_mem_vanishingJets hac hT hef (hU' ▸ hJ)
    exact (ContinuousLinearMap.comp_apply _ _ _).trans (hl (T.symm J) h5)
  have h4 : ∀ {v : ι → ℍ[ℝ]}, ‖v‖ ≤ δ' → ∀ i,
      ψ v i ∈ (C.push (isFrameDiffeo_refl f G) he hf).domain i := fun {v} hv i => by
    have h5 : (C.push (isFrameDiffeo_refl f G) he hf).domain i = C.domain i :=
      (hCC.domain_eq i).trans (image_id _)
    exact h5 ▸ hψ v (hv.trans hδ') i
  have h5 : eLpNorm (selfDualForm (selfDualCurvature hf (formIn he f B) +
      P'.toFun (formIn he f B))) 2 (frameVolume f) ≤ ε := by
    have h6 : selfDualForm (selfDualCurvature he B + P.toFun B) = 0 := by
      funext y
      ext i : 1
      exact Fin.cases rfl (fun i => hB.selfDualCurvature_add i y) i
    refine (h.eLpNorm_error_le hf hθ hA hPP' (κ := 0) (by simp [h6]) hF).trans ?_
    have h7 : (64 * (18 * θ * (16 * F)) : ℝ) ≤ ε := by
      linarith [mul_nonneg hθ0 F.coe_nonneg]
    have h8 : (64 : ℝ≥0) * ((0 : ℝ≥0) + ENNReal.ofReal (18 * θ) * (16 * F)) =
        ENNReal.ofReal (64 * (18 * θ * (16 * F))) := by
      have h9 : ENNReal.ofReal (16 * F) = 16 * F := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
      rw [ENNReal.coe_zero, zero_add, ← h9, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.coe_ofNat, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    rw [h8, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal h7
  have h6 : ∀ {y : M}, y ∈ ⋃ i, (C.push (isFrameDiffeo_refl f G) he hf).region i → ∀ i,
      selfDualCurvature hf (formIn he f B) i y = 0 := fun {y} hy i => by
    rw [hU'] at hy
    rw [h.selfDualCurvature_eq hf hA i (disjoint_left.1 hKC hy)]
    have h7 := hB.selfDualCurvature_add i y
    rwa [P.eq_zero i (disjoint_left.1 (disjoint_iUnion_left.2 hC.disjoint_support) hy),
      add_zero] at h7
  have h7 : (C.push (isFrameDiffeo_refl f G) he hf).value q (formIn he f B) (ψ 0) = 0 :=
    funext fun a => (hCC.value_eq hC.isTransportWeight hrun
      (fun y hy => formIn_eq_of_mem hef y (mem_iUnion_of_mem a hy)) (hx a) rfl).trans
        (congrFun hval a)
  exact
  { isConnection := hBf
    isSliceBound := hK₁
    eLpNorm_le := h5
    selfDualCurvature_eq_zero := h6
    mem_domain := h4
    value_eq_zero := h7
    eq_zero := h3
    exists_equiv := ⟨D', Q', hD', h1, hQ'c, h2⟩ }

variable [T2Space M] [Nonempty M] [FiniteDimensional ℂ Φ]

/-- A small number for given constants. -/
private theorem exists_small {k c δ F ε : ℝ} (hk : 0 < k) (hc : 0 < c) (hδ : 0 < δ) (hF : 0 ≤ F)
    (hε : 0 < ε) : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 8 ∧ 128 * c * (k * θ) ≤ 1 ∧
      2 ^ 26 * c ^ 2 * (k * θ) ≤ δ ∧ 2 ^ 15 * (F + 1) * θ ≤ ε := by
  refine ⟨min (min (1 / 8) (1 / (128 * c * k))) (min (δ / (2 ^ 26 * c ^ 2 * k))
    (ε / (2 ^ 15 * (F + 1)))), lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (by positivity) (by positivity)), (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  set θ := min (min (1 / 8) (1 / (128 * c * k))) (min (δ / (2 ^ 26 * c ^ 2 * k))
    (ε / (2 ^ 15 * (F + 1))))
  have h1 : θ ≤ 1 / (128 * c * k) := (min_le_left _ _).trans (min_le_right _ _)
  have h2 : θ ≤ δ / (2 ^ 26 * c ^ 2 * k) := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : θ ≤ ε / (2 ^ 15 * (F + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The approximate solution for a frame which is near enough, and the sign of its linearised
problem. -/
private theorem exists_isApproximateInsertion_of_isFrameNear (h : IsFrameNear he f K θ)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 8) (hB : IsSolution he P B) {T₀ L c₀ c δ δ' K₁ F ε : ℝ≥0}
    (hT₀ : IsSliceBound he P B T₀) (hL : ∀ i y, ‖B i y‖ ≤ L) (ht : IsTwist e q) (ht' : IsTwist f q)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hPP' : IsSameTerm he P P')
    (hsupp : P'.support = P.support) (hC : C.IsAdmissible P)
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (hKC : Disjoint (⋃ i, C.region i) K) {ψ : (ι → ℍ[ℝ]) → ι → M}
    (hK₁ : IsSliceBound hf P' (formIn he f B) K₁)
    (hF : ∀ i j, eLpNorm (curvature he B i j) 2 (frameVolume e) ≤ F)
    (hψ : ∀ v, ‖v‖ ≤ δ → ∀ i, ψ v i ∈ C.domain i) (hval : C.value q B (ψ 0) = 0)
    (hl : ∀ J ∈ vanishingJets he (⋃ i, C.region i), l J = 0) (hD : IsLinearization he P B D)
    (hD' : IsLinearization hf P' (formIn he f B) D')
    {Q : (TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])) ≃L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) × (ι → ℍ[ℝ] × Φ)}
    (hQ : Q.toContinuousLinearMap = border D l (C.derivPoints q B (ψ 0))) (hc₀ : 0 < (c₀ : ℝ))
    (hc : (2 ^ 16 * c₀ : ℝ) ≤ c) (hQc : ∀ w, ‖Q.symm w‖ ≤ c₀ * ‖w‖)
    (hmod : IsConditionModel he B C ψ (Q.symm.toContinuousLinearMap ∘L .inr ℝ _ _) (1 / 4) δ)
    {k : ℝ} (hk : frameConstant P T₀ L ≤ k) (h1 : 128 * c₀ * (k * θ) ≤ 1)
    (h2 : 2 ^ 26 * c₀ ^ 2 * (k * θ) ≤ δ) (h3 : 2 ^ 15 * (F + 1) * θ ≤ ε)
    (hδ : (δ' : ℝ) = δ / (2 * 512)) :
    ∃ l', IsApproximateInsertion hf P' (C.push (isFrameDiffeo_refl f G) he hf) (formIn he f B) ψ l'
        K₁ c ε δ' ∧
      ∀ {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) (hs' : IsComplexField hf G s),
        IsAlmostComplex (leftJets ht hs) (leftLp q hs) D →
        IsAlmostComplex (leftJets ht' hs') (leftLp q hs') D' →
        complexSign ((leftJets ht' hs').prodMap (pointLeft ι))
          ((leftLp q hs').prodMap (valueLeft ι Φ)) (border D' l' (C.derivPoints q B (ψ 0))) =
          complexSign ((leftJets ht hs).prodMap (pointLeft ι))
            ((leftLp q hs).prodMap (valueLeft ι Φ)) (border D l (C.derivPoints q B (ψ 0))) := by
  have := FiniteDimensional.complexToReal Φ
  obtain ⟨T, hT1, hT2, hT3⟩ := h.exists_equivJets (r := twistForm q) (V₀ := imaginaryForms) hθ ht
    ht' hf
  obtain ⟨S, -, hS2, hS3⟩ := exists_equivLp (s := twistForm q) (W₀ := imaginaryForms)
    (h.frameVolume_le hf hθ) (h.frameVolume_ge hf hθ) (by norm_num)
  have h4 : ‖D' ∘L T.toContinuousLinearMap - S.toContinuousLinearMap ∘L D‖ ≤ k * θ :=
    (h.norm_linearization_sub_le hθ ht ht' hPP' hT₀.structureFunction_le hL hB.isConnection hd hD
      hD' (T := T.toContinuousLinearMap) hT3 (S := S.toContinuousLinearMap) hS3).trans
        (mul_le_mul_of_nonneg_right hk hθ0)
  obtain ⟨-, Q', hQ', hQ'c, hz⟩ := exists_equiv_border T S Q hQ hc₀ hT1 hS2 hQc h4 h1
    (c' := c) (δ := δ / (2 * 512)) hc (by linarith)
  refine ⟨l ∘L T.symm.toContinuousLinearMap, isApproximateInsertion_formIn h hθ0 hθ hB ht ht' hPP'
    hsupp hC hrun hKC hK₁ hF h3 hδ hψ hval hl hT2 hT3 hD' hQ' hQ'c hz hmod,
      fun {s} hs hs' hDs hDs' => ?_⟩
  exact complexSign_border_eq T S Q hQ hc₀ hT1 hS2 hQc h4 h1 (leftJets_comp_self ht hs)
    (leftLp_comp_self q hs) (leftJets_comp_self ht' hs') (leftLp_comp_self q hs')
    (pointLeft_comp_self ι) (valueLeft_comp_self ι Φ)
    (isComplexIso_changeJets ht ht' hs hs' (h.absolutelyContinuous hf hθ) hT3)
    (isComplexIso_changeLp hs hs' (h.absolutelyContinuous hf hθ) hS3) hDs hDs'

variable [I.Boundaryless] [Fintype G]

/-- **A regular solution with insertions is an approximate one for nearby frames**, with the same
sign. -/
theorem IsRegularInsertion.exists_isApproximateInsertion_frame (hr : IsRegularInsertion he P C B x)
    (hB : IsSolution he P B) {T₀ L K₀ : ℝ≥0} (hT₀ : IsSliceBound he P B T₀)
    (hL : ∀ i y, ‖B i y‖ ≤ L) (ht : IsTwist e q) (hK₀ : IsEmbedded he q K₀)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hP : P.HasCompactDomain)
    (hC : C.IsAdmissible P)
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (hx : ∀ i, x i ∈ C.domain i) (hval : C.value q B x = 0) (hK : IsCompact K)
    (hKC : Disjoint (⋃ i, C.region i) K) (b : ℝ≥0) :
    ∃ K₁ c δ : ℝ≥0, 0 < δ ∧ ∀ ε : ℝ≥0, 0 < ε → ∃ θ : ℝ, 0 < θ ∧
      ∀ {f : Fin 4 → (x : M) → TangentSpace I x} (hf : IsLocalFrameOn I E ∞ f univ)
        (ht' : IsTwist f q), IsFrameNear he f K θ → ∀ {P' : Perturbation (I := I) f q},
      IsSameTerm he P P' → P'.support = P.support → P'.majorant.bound ≤ b →
      ∀ {D' : TwistedJets (twistForm q) imaginaryForms hf →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)},
      IsLinearization hf P' (formIn he f B) D' → ∃ l',
        IsApproximateInsertion hf P' (C.push (isFrameDiffeo_refl f G) he hf) (formIn he f B)
          (fun v i => frameShift e (x i) (v i)) l' K₁ c ε δ ∧
        ∀ {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) (hs' : IsComplexField hf G s),
          IsAlmostComplex (leftJets ht' hs') (leftLp q hs') D' →
          complexSign ((leftJets ht' hs').prodMap (pointLeft ι))
            ((leftLp q hs').prodMap (valueLeft ι Φ)) (border D' l'
              ((C.push (isFrameDiffeo_refl f G) he hf).derivPoints q (formIn he f B)
                fun i => frameShift e (x i) ((0 : ι → ℍ[ℝ]) i))) =
            insertionSign P C B x ht hs := by
  have := FiniteDimensional.complexToReal Φ
  have hA := hB.isConnection
  obtain ⟨⟨D, l₀⟩, hl₀, hinv₀⟩ := hr
  have := finiteDimensional_ker_of_border hinv₀
  obtain ⟨l, hl, hker, hvan⟩ := hl₀.exists_local hC.isOpen_region
  have hinv := isInvertible_border_congr hinv₀ hker
  obtain ⟨Q, hQ⟩ := hinv
  have hm := hT₀.memLp_deformationPotential hA
  obtain ⟨δ₁, hδ₁, hmod⟩ := hl.exists_isConditionModel hC hrun ht hA hm hK₀ hd
    (z := Q.symm.toContinuousLinearMap ∘L .inr ℝ _ _) (fun y => by
      rw [← hQ]
      exact Q.apply_symm_apply (0, y)) (ε := 1 / 4) (by norm_num)
  obtain ⟨δ₂, hδ₂, hdom⟩ := exists_frameShift_mem (e := e) hC.isOpen_domain hx
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0, (δ : ℝ) = min δ₁ δ₂ := ⟨⟨min δ₁ δ₂, (lt_min hδ₁ hδ₂).le⟩, rfl⟩
  have hδ0 : (0 : ℝ) < δ := hδ ▸ lt_min hδ₁ hδ₂
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ≥0, (δ' : ℝ) = δ / (2 * 512) :=
    ⟨⟨δ / (2 * 512), by positivity⟩, rfl⟩
  obtain ⟨c₀, hc₀, hQc⟩ : ∃ c₀ : ℝ≥0, 0 < (c₀ : ℝ) ∧ ∀ w, ‖Q.symm w‖ ≤ c₀ * ‖w‖ :=
    ⟨‖Q.symm.toContinuousLinearMap‖₊ + 1, by positivity, fun w =>
      (Q.symm.toContinuousLinearMap.le_opNorm w).trans (mul_le_mul_of_nonneg_right (by
        rw [NNReal.coe_add, coe_nnnorm]
        exact le_add_of_nonneg_right (by simp)) (norm_nonneg w))⟩
  obtain ⟨B₁, F, hB₁, hF⟩ := exists_curvature_bounds hB hK
  set k := |frameConstant P T₀ L| + 1
  have hk : 0 < k := by positivity
  have hδ'0 : 0 < δ' := by
    rw [← NNReal.coe_pos, hδ']
    positivity
  refine ⟨2 ^ 15 * (T₀ + B₁ + L + 1) + b, 2 ^ 16 * c₀, δ', hδ'0, fun ε hε => ?_⟩
  obtain ⟨θ, hθ0, hθ1, hθ2, hθ3, hθ4⟩ := exists_small hk hc₀ hδ0 F.coe_nonneg
    (NNReal.coe_pos.2 hε)
  refine ⟨θ, hθ0, fun {f} hf ht' hθ {P'} hPP' hsupp hPb {D'} hD' => ?_⟩
  have hψ0 : (fun i => frameShift e (x i) ((0 : ι → ℍ[ℝ]) i)) = x := funext fun i => frameShift_zero
  obtain ⟨l', h1, h2⟩ := exists_isApproximateInsertion_of_isFrameNear hθ hθ0.le hθ1 hB hT₀ hL ht ht'
    hd hPP' hsupp hC hrun hKC (ψ := fun v i => frameShift e (x i) (v i)) (c := 2 ^ 16 * c₀) (δ := δ)
    (hθ.isSliceBound hf hθ1 hA hT₀ hB₁ hL hPb) hF
    (fun v hv => hdom v (hv.trans (hδ.trans_le (min_le_right _ _)))) (hψ0.symm ▸ hval) hvan
    hl.isLinearization hD' (hψ0.symm ▸ hQ) hc₀ (by push_cast; rfl) hQc
    (hmod.mono (hδ.trans_le (min_le_left _ _)))
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hθ2 hθ3 hθ4 hδ'
  refine ⟨l', h1, fun {s} hs hs' hDs' => ?_⟩
  have hDs := (hl.isLinearization.hasDeformationPart hP ht hA hm hK₀ hd).isAlmostComplex ht
    (fun i => (hA i).1.continuous) hs
  have h3 := h2 hs hs' hDs hDs'
  rw [hψ0] at h3 ⊢
  rw [derivPoints_push_refl (P := P) (P' := P') (fun y hy i => hθ.eq_of_notMem i
    (disjoint_left.1 hKC hy)) (hA.formIn ht ht' he hf) hC
      (hC.push (isFrameDiffeo_refl f G) he hf (hsupp.trans (image_id _).symm)) hrun
        fun i => hC.domain_subset i (hx i), h3]
  exact (insertionSign_eq ht hA hm hK₀ hd hC hs hl ⟨Q, hQ⟩ hDs).symm

end FurtherProofs.PropertyP
