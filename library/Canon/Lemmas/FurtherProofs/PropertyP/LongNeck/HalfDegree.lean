/-
The degree of a half of a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.WeightFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SmallTerms
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfIndex
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LaterHalf

/-!
# The degree of a half

The degree of a half of a twisted space is the index of the deformation operator of the connection
zero with a small exponential weight on the neck.  It does not change if the neck starts later.  The
index at a solution is the sum of the degree, twice the charge and the level of the limit.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.degree L δ`: the index with the weight `exp (δ t)`.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.index_eq_degree_add`: the index at a solution.
* `FurtherProofs.PropertyP.TwistedHalf.degree_later`: a later start of the neck.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

section Term

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ σ ζ ζ' : M → ℝ} {δ : ℝ}

/-- The derivatives of a multiple of a function. -/
theorem frameDeriv_const_mul {x : M} (hσ : MDifferentiableAt I 𝓘(ℝ) σ x) (δ : ℝ) (k : Fin 4) :
    frameDeriv e k (fun x => δ * σ x) x = δ * frameDeriv e k σ x :=
  frameDeriv_clm_apply e k (δ • ContinuousLinearMap.id ℝ ℝ) hσ

/-- Multiples of the time on a neck are weights. -/
theorem IsNeckTimeFunction.isWeightFunction (h : IsNeckTimeFunction G e σ) (δ : ℝ) :
    IsWeightFunction e G fun x => δ * σ x where
  contMDiff := contMDiff_const.mul h.contMDiff
  exists_bound := ⟨|δ|, fun x k => by
    rw [frameDeriv_const_mul (h.contMDiff.mdifferentiableAt (by simp)), abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg δ) (h.abs_frameDeriv_le k x)⟩
  smul g x := by rw [h.smul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- The term of a weight which is locally constant far out. -/
theorem isSmallFarOut_gradientTerm (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hζ : IsWeightFunction e G ζ) {T : ℝ} (h : ∀ x, T < τ x → ∀ k, frameDeriv e k ζ x = 0) :
    IsSmallFarOut τ (gradientTerm ht he hζ) := fun ε hε => ⟨T, fun u hu => by
  have h1 : gradientTerm ht he hζ u = 0 := Subtype.ext (Lp.ext (by
    filter_upwards [hu, coeFn_twistedField (hζ.memLp_top he) (hζ.isTwistedField ht) u,
      Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x h1 h2 h3
    refine h2.trans (Eq.trans ?_ h3.symm)
    rcases le_or_gt (τ x) T with hx | hx
    · rw [h1 hx, map_zero]
      rfl
    · simp [symbolAt, h x hx]))
  rw [h1, norm_zero]
  positivity⟩

/-- The terms of two weights with the same derivatives far out. -/
theorem isSmallFarOut_gradientTerm_sub (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hζ : IsWeightFunction e G ζ) (hζ' : IsWeightFunction e G ζ') {T : ℝ}
    (h : ∀ x, T < τ x → ∀ k, frameDeriv e k ζ x = frameDeriv e k ζ' x) :
    IsSmallFarOut τ (gradientTerm ht he hζ - gradientTerm ht he hζ') :=
  isSmallFarOut_twistedField_sub _ _ _ _ fun ε hε => ⟨T, fun x hx => by
    have h1 : symbolAt e deformationSymbol ζ x = symbolAt e deformationSymbol ζ' x := by
      simp only [symbolAt, h x hx]
    rw [h1, sub_self, norm_zero]
    exact hε.le⟩

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- **Terms which are small far out** do not change the index. -/
theorem IsSmallFarOut.isFredholm_add {he : IsLocalFrameOn I E ∞ e univ}
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    {B B' : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} (h : IsSmallFarOut τ (B' - B))
    (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)
    (hD : IsFredholm (D + B ∘L twistedValue (twistForm q) imaginaryForms he)) :
    IsFredholm (D + B' ∘L twistedValue (twistForm q) imaginaryForms he) ∧
      (D + B' ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index =
        (D + B ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index := by
  have := completeSpace_frameSobolevJets (V := FormSpace) he
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms he) :=
    (isClosed_twistedJets he imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have h1 := FloerAnalysis.isFredholm_add_compact hD (h.isCompactOperator (he := he) hτ hτG)
  rwa [add_assoc, ← ContinuousLinearMap.add_comp, add_sub_cancel] at h1

omit [SigmaCompactSpace M] in
/-- The operator on the slices **becomes injective** if a small positive number is added. -/
theorem exists_forall_injective_sliceOperator_add [CompactSpace M] [Fintype G]
    {f : Fin 3 → (x : M) → TangentSpace I x} (ht : IsTwist f q)
    (hf : IsLocalFrameOn I E ∞ f univ) : ∃ μ > 0, ∀ δ ∈ Ioc (0 : ℝ) μ, Function.Injective
      (perturbed (twistedValue (twistForm q) imaginaryForms hf) (sliceOperator ht hf)
        (δ • ContinuousLinearMap.id ℝ _)) := by
  have := completeSpace_frameSobolevJets (V := FormSpace) hf
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms hf) :=
    (isClosed_twistedJets hf imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  obtain ⟨μ, hμ, h⟩ := exists_forall_boundedFlow_eq_zero (compactResolvent_sliceOperator ht hf)
  exact ⟨μ, hμ, fun δ hδ => (h δ hδ).1⟩

end Term

namespace TwistedHalf

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N]

section Degree

variable {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} (L : TwistedHalf f R c)
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]

theorem memLp_top_deformationPotential_zero :
    MemLp (deformationPotential L.toPiece.isLocalFrameOn 0) ∞ (frameVolume L.toPiece.frame) := by
  obtain ⟨K, hK⟩ := L.exists_structureFunction_le
  exact memLp_top_deformationPotential (fun _ => continuous_const) hK (K := 0) (by simp)

/-- The part of order zero which belongs to the weight `exp (δ t)` on the neck. -/
def neckTerm (δ : ℝ) :
    TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume L.toPiece.frame) →L[ℝ]
      TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume L.toPiece.frame) :=
  gradientTerm L.toPiece.isTwist L.toPiece.isLocalFrameOn (L.isNeckTimeFunction.isWeightFunction δ)

/-- The deformation operator of the connection zero with the weight `exp (δ t)` on the neck. -/
def weightedOperator (δ : ℝ) :
    TwistedJets (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn →L[ℝ]
      TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume L.toPiece.frame) :=
  deformationOperator L.toPiece.isTwist (isConnection_zero _)
    L.memLp_top_deformationPotential_zero + L.neckTerm δ ∘L twistedValue (twistForm pairTwist)
      imaginaryForms L.toPiece.isLocalFrameOn

/-- **The degree of a half**: the index of the deformation operator with a weight. -/
def degree (δ : ℝ) : ℤ :=
  (L.weightedOperator δ).toLinearMap.index

omit [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] in
/-- On the torus ends the time on the neck is constant. -/
theorem frameDeriv_neckTime_eq_zero {x : L.toPiece} (hx : 0 < L.time x) (k : Fin 4) :
    frameDeriv L.toPiece.frame k L.neckTime x = 0 := by
  have h1 : L.neckTime =ᶠ[𝓝 x] fun _ => -1 := by
    filter_upwards [(isOpen_lt continuous_const L.contMDiff_time.continuous).mem_nhds hx]
      with y hy using L.neckTime_eq_of_time y hy
  rw [frameDeriv, h1.mfderiv_eq, mfderiv_const]
  rfl

/-- On the torus ends the term is zero. -/
theorem isSmallFarOut_neckTerm (δ : ℝ) : IsSmallFarOut L.time (L.neckTerm δ) :=
  isSmallFarOut_gradientTerm _ _ _ (T := 0) fun x hx k => by
    rw [frameDeriv_const_mul (L.isNeckTimeFunction.contMDiff.mdifferentiableAt (by simp)),
      L.frameDeriv_neckTime_eq_zero hx, mul_zero]

end Degree

variable [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {c : N → ℍ[ℝ]} (L : TwistedHalf f.toFun R c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  (ht : IsTwist f.toFun pairTwist) {δ : ℝ}

/-- On the slices of the neck the term is a number. -/
theorem hasSliceLimit_neckTerm (δ : ℝ) :
    L.isProductEnd.HasSliceLimit f.isFrame L.toPiece.isLocalFrameOn L.toPiece.isTwist ht
      (L.neckTerm δ) (δ • ContinuousLinearMap.id ℝ _) := by
  obtain ⟨B₀, hB₀, h1⟩ := L.isProductEnd.hasSliceLimit_weightTerm_of_eq f.isFrame
    L.toPiece.isLocalFrameOn L.toPiece.isTwist ht L.isExhaustion L.endTime_smul
    L.continuous_neckTime L.isTimeUnion.right δ
  have he := L.toPiece.isLocalFrameOn
  have hw := L.isNeckTimeFunction.isWeightFunction δ
  have h2 : IsSmallFarOut L.neckTime (L.neckTerm δ - weightTerm L.toPiece.isTwist
      L.toPiece.isLocalFrameOn L.isExhaustion L.endTime_smul δ) :=
    isSmallFarOut_twistedField_sub (hw.memLp_top he) (L.isExhaustion.memLp_top_weight he _ δ)
      (hw.isTwistedField L.toPiece.isTwist)
      (L.isExhaustion.isTwistedField_weight L.toPiece.isTwist L.endTime_smul δ)
        fun ε hε => ⟨0, fun x hx => by
      have h2 : L.endTime =ᶠ[𝓝 x] L.neckTime := by
        filter_upwards [(isOpen_lt continuous_const L.continuous_neckTime).mem_nhds hx]
          with y hy using L.isTimeUnion.right y hy
      have h3 : symbolAt L.toPiece.frame deformationSymbol (fun x => δ * L.neckTime x) x =
          δ • symbolAt L.toPiece.frame deformationSymbol L.endTime x := by
        have h3 : ∀ k, frameDeriv L.toPiece.frame k (fun x => δ * L.neckTime x) x =
            δ * frameDeriv L.toPiece.frame k L.endTime x := fun k => by
          rw [frameDeriv_const_mul (L.isNeckTimeFunction.contMDiff.mdifferentiableAt (by simp)),
            frameDeriv, frameDeriv, h2.mfderiv_eq]
          rfl
        refine ContinuousLinearMap.ext fun v => ?_
        simp [symbolAt, h3, Finset.smul_sum, mul_smul]
      rw [h3, sub_self, norm_zero]
      exact hε.le⟩
  exact ⟨B₀, hB₀, by simpa using h2.add h1⟩

variable {ht}
  {h0 : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → L.toPiece → ℍ[ℝ])}
  {hm0 : MemLp (deformationPotential L.toPiece.isLocalFrameOn 0) ∞ (frameVolume L.toPiece.frame)}
  {K : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
  {B : TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume L.toPiece.frame) →L[ℝ]
    TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume L.toPiece.frame)}

/-- **The Fredholm property** on a half. -/
theorem isFredholm_of_hasSliceLimit
    (hK : Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) K))
    (hB : L.isProductEnd.HasSliceLimit f.isFrame L.toPiece.isLocalFrameOn L.toPiece.isTwist ht B K)
    (hB' : IsSmallFarOut L.time B) : IsFredholm (deformationOperator L.toPiece.isTwist h0 hm0 +
      B ∘L twistedValue (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn) := by
  have he := L.toPiece.isLocalFrameOn
  have ht' := L.toPiece.isTwist
  obtain ⟨K₀, hK₀⟩ := L.exists_structureFunction_le
  rcases L.card.eq_zero_or_pos with h | h
  · exact L.isProductEnd.isFredholm_of_hasSliceLimit f.isFrame he ht' ht (L.isExhaustion_neckTime h)
      L.isNeckTimeFunction.smul hK₀ hB hK
  · have : Nonempty (Fin L.card) := ⟨0, h⟩
    obtain ⟨j, hj, -⟩ := TorusSlices.exists_isProductEnd he L.isTorusTime
    have hf := TorusSlices.isLocalFrameOn_frame (Φ := L.ends)
    have ht₂ := TorusSlices.isTwist (Φ := L.ends) ht'
    have hB₂ : hj.HasSliceLimit hf he ht' ht₂ B 0 :=
      ⟨0, ⟨zero_mem_symmOps, fun v g u => by simp, fun z u _ => by simp⟩, by rwa [sub_zero]⟩
    have hi := TorusSlices.injective_sliceOperator (Φ := L.ends) ht' hasNoInvariants_pairTwist
    exact L.isTimeUnion.symm.isFredholm_of_hasSliceLimit L.isProductEnd hj f.isFrame hf he ht' ht
      ht₂ L.isExhaustion L.endTime_smul L.continuous_neckTime L.contMDiff_time.continuous
      L.isNeckTimeFunction.smul L.time_smul hK₀ hB hB₂ hK fun a b hab =>
        hi ((add_zero _).symm.trans (hab.trans (add_zero _)))

theorem isFredholm_weightedOperator (hδ : Function.Injective (perturbed (twistedValue
    (twistForm pairTwist) imaginaryForms f.isFrame) (sliceOperator ht f.isFrame)
      (δ • ContinuousLinearMap.id ℝ _))) : IsFredholm (L.weightedOperator δ) :=
  L.isFredholm_of_hasSliceLimit hδ (L.hasSliceLimit_neckTerm ht δ) (L.isSmallFarOut_neckTerm δ)

/-- **The index at solutions** which tend to the critical point `x k` on the neck. -/
theorem index_eq_degree_add {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]}
    {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} {S : SliceTerm f.isFrame pairTwist}
    {r : ℝ} {A : Fin 4 → L.toPiece → ℍ[ℝ]}
    {D : TwistedJets (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn →L[ℝ]
      TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume L.toPiece.frame)}
    (hδ : Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)))
    (hS : S.IsQuietSystem x) (hP : P.IsEndTerm S L.neckTime R L.neck fun _ => 1)
    (hPr : P.HasDomain {x | L.time x ≤ r}) (hPs : P.support ⊆ {x | L.time x ≤ r})
    (hA : IsSolution L.toPiece.isLocalFrameOn P A) (hAb : ∃ C, ∀ i x, ‖A i x‖ ≤ C) {k : κ}
    (hk : IsAsymptotic pairTwist f.isFrame R L.neck A (x k))
    (hker : S.HasNoKernel ht (hS.isCritical k).1)
    (hD : IsLinearization L.toPiece.isLocalFrameOn P A D) :
    IsFredholm D ∧ (D.toLinearMap.index : ℝ) = L.degree δ + 2 * charge L.toPiece.isLocalFrameOn A +
      S.level ht (δ • ContinuousLinearMap.id ℝ _) (hS.isCritical k).1 :=
  L.index_eq_level_of_isSolution hS hP hPr hPs hA hAb hk hker hD hδ (L.hasSliceLimit_neckTerm ht δ)
    (L.isSmallFarOut_neckTerm δ)

/-- **The degree does not depend on the start of the neck.** -/
theorem degree_later [Nonempty N] (hδ : Function.Injective (perturbed (twistedValue
    (twistForm pairTwist) imaginaryForms f.isFrame) (sliceOperator ht f.isFrame)
      (δ • ContinuousLinearMap.id ℝ _))) (b : ℝ≥0) : (L.later b).degree δ = L.degree δ := by
  refine (IsSmallFarOut.isFredholm_add (isSmallFarOut_gradientTerm_sub (τ := L.endTime)
    (T := b + 2) _ _ _ _ fun x hx k => ?_) L.isExhaustion L.endTime_smul
      (L.isFredholm_weightedOperator hδ)).2
  rw [frameDeriv_const_mul ((L.later b).isNeckTimeFunction.contMDiff.mdifferentiableAt (by simp)),
    frameDeriv_const_mul (L.isNeckTimeFunction.contMDiff.mdifferentiableAt (by simp))]
  rcases L.isTimeUnion.pos_or_pos x (by linarith [b.2]) with h | h
  · rw [(L.later b).frameDeriv_neckTime_eq_zero h, L.frameDeriv_neckTime_eq_zero h]
  · rw [L.isTimeUnion.right x h] at hx
    have h1 : (L.later b).neckTime =ᶠ[𝓝 x] fun y => L.neckTime y - (b + 2) := by
      filter_upwards [(isOpen_lt continuous_const L.continuous_neckTime).mem_nhds hx] with y hy
      have hy : (b : ℝ) + 2 < L.neckTime y := hy
      exact (lateTime_of_ge (by linarith)).trans (sub_sub _ _ _)
    have h2 := frameDeriv_comp_real (e := L.toPiece.frame) (i := k) (p := fun t => t - (b + 2))
      (t := L.neckTime) (x := x) (by fun_prop)
      (L.isNeckTimeFunction.contMDiff.mdifferentiableAt (by simp))
    rw [deriv_sub_const_fun, deriv_id'', one_mul] at h2
    rw [← h2, frameDeriv, h1.mfderiv_eq]
    rfl

end TwistedHalf

end FurtherProofs.PropertyP
