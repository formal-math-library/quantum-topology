/-
The index of the deformation operator with a weight on the product of the line with a
three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.UnionEnds
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.FlowJump
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.Weight
import Canon.Lemmas.FurtherProofs.PropertyP.Held.ConstantTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Held.ProductEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Index.OddPair
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TrivialSlices
import Canon.Lemmas.FurtherProofs.PropertyP.Index.UnionLinearization

/-!
# The index with a weight on the product with the line

On the product of the line with a closed three-manifold let a connection tend exponentially to
connections on the slices which are trivial as connections of rotations.  Then the deformation
operator with a small weight has the index `2 k - n`, where `k` is the charge and `n` is the
dimension of the kernel of the operator on the slices.

## Main results

* `FurtherProofs.PropertyP.exists_boundedFlow_isTrivialisation`: the flows on the slices.
* `FurtherProofs.PropertyP.IsProductPart.exists_forall_index_eq`: the index.
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory Module
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Flow

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}

/-- **The flow across the kernel** when a small number changes its sign. -/
theorem exists_boundedFlow_smul_id_eq (hT : CompactResolvent j T) : ∃ μ > (0 : ℝ), ∀ δ ∈ Ioc 0 μ,
    Function.Injective (perturbed j T (δ • ContinuousLinearMap.id ℝ 𝓗)) ∧
    Function.Injective (perturbed j T (-δ • ContinuousLinearMap.id ℝ 𝓗)) ∧
    ∀ K ∈ symmOps 𝓗, boundedFlow j T (δ • ContinuousLinearMap.id ℝ 𝓗) K =
      boundedFlow j T (-δ • ContinuousLinearMap.id ℝ 𝓗) K - finrank ℝ T.ker := by
  have h1 : Reduces j T (ContinuousLinearMap.id ℝ 𝓗) :=
    ⟨fun _ => rfl, fun _ _ => rfl, fun a => ⟨a, rfl, rfl⟩⟩
  obtain ⟨μ, hμ, h2⟩ := h1.exists_boundedFlow_eq_finrank hT
  refine ⟨μ, hμ, fun δ hδ => ?_⟩
  obtain ⟨ε, hε, h3⟩ := h2 δ hδ
  obtain ⟨h4, h5, h6⟩ := h3 0 zero_mem_symmOps (norm_zero.trans_le hε.le)
  have e1 : (0 : 𝓗 →L[ℝ] 𝓗) - δ • ContinuousLinearMap.id ℝ 𝓗 =
      -δ • ContinuousLinearMap.id ℝ 𝓗 := by module
  have e2 : -δ • ContinuousLinearMap.id ℝ 𝓗 + (2 * δ) • ContinuousLinearMap.id ℝ 𝓗 =
      δ • ContinuousLinearMap.id ℝ 𝓗 := by module
  have e3 : LinearMap.ker (j - ContinuousLinearMap.id ℝ 𝓗 ∘L j).toLinearMap = ⊤ :=
    LinearMap.ker_eq_top.2 (by simp)
  rw [e1, e2] at h5 h6
  rw [e1] at h4
  rw [e3, inf_top_eq] at h6
  have hs : ∀ r : ℝ, r • ContinuousLinearMap.id ℝ 𝓗 ∈ symmOps 𝓗 := fun r =>
    smul_mem_symmOps (fun _ _ => rfl) r
  refine ⟨h5, h4, fun K hK => ?_⟩
  rw [← h6, ← boundedFlow_add hT (hs (-δ)) (hs δ) hK, add_sub_cancel_left]

/-- An isometry which carries the operator to its sum with the term `W` does the same for the
operator and a number. -/
theorem injective_and_boundedFlow_smul_id (hT : CompactResolvent j T) {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗}
    {W : 𝓗 →L[ℝ] 𝓗} (hU : Intertwines j T j T U W) {r : ℝ}
    (hr : Function.Injective (perturbed j T (r • ContinuousLinearMap.id ℝ 𝓗))) :
    Function.Injective (perturbed j T (W + r • ContinuousLinearMap.id ℝ 𝓗)) ∧
    boundedFlow j T (r • ContinuousLinearMap.id ℝ 𝓗) (W + r • ContinuousLinearMap.id ℝ 𝓗) =
      boundedFlow j T 0 W := by
  have hW := hU.mem_symmOps hT hT
  have hr' : r • ContinuousLinearMap.id ℝ 𝓗 ∈ symmOps 𝓗 := smul_mem_symmOps (fun _ _ => rfl) r
  have h1 : conjOp U (r • ContinuousLinearMap.id ℝ 𝓗) = r • ContinuousLinearMap.id ℝ 𝓗 := by
    ext v
    simp
  have h2 := hU.boundedFlow_map hT hT zero_mem_symmOps hr'
  have h3 := injective_perturbed_of_intertwines
    (hU.add (r • ContinuousLinearMap.id ℝ 𝓗)) hT.injective hr
  have h4 : conjOp U (0 : 𝓗 →L[ℝ] 𝓗) = 0 := by
    ext v
    simp
  rw [h1] at h2 h3
  rw [h4, add_zero] at h2
  have h5 := boundedFlow_add hT hr' zero_mem_symmOps hW
  have h6 := boundedFlow_add hT hr' hW (add_mem_symmOps hW hr')
  have h7 := boundedFlow_add hT hr' zero_mem_symmOps hr'
  rw [boundedFlow_self hT hr'] at h7
  exact ⟨h3, by omega⟩

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- The index compared with a bijective operator. -/
theorem index_eq_of_bijective {S : X →L[ℝ] 𝓗} (hS : Function.Bijective S) {n : ℤ}
    (h : T.toLinearMap.index - S.toLinearMap.index = n) : T.toLinearMap.index = n := by
  rwa [LinearMap.index_of_surjective hS.2, LinearMap.ker_eq_bot.2 hS.1, finrank_bot, Nat.cast_zero,
    sub_zero] at h

end Flow

section Slice

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  {G : Type*} [CommGroup G] [IsKleinFour G] [MulAction G N] [Fintype G] {q : G → ℍ[ℝ]}
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}

/-- **The flow to a connection which is trivial as a connection of rotations**, with a small number
on both sides. -/
theorem exists_boundedFlow_isTrivialisation (ht : IsTwist f.toFun q) : ∃ μ > (0 : ℝ),
    ∀ δ ∈ Ioc 0 μ,
      Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
        (sliceOperator ht f.isFrame) (-δ • ContinuousLinearMap.id ℝ _)) ∧
      ∀ (β : Fin 3 → N → ℍ[ℝ]) (hβ : IsConnection (𝓡 3) q β) (T : N → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
        IsTrivialisation (𝓡 3) f.toFun q β univ T →
          Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
            (sliceOperator ht f.isFrame)
            (connectionTerm ht f.isFrame hβ + -δ • ContinuousLinearMap.id ℝ _)) ∧
          (boundedFlow (twistedValue (twistForm q) imaginaryForms f.isFrame)
            (sliceOperator ht f.isFrame) (-δ • ContinuousLinearMap.id ℝ _)
            (connectionTerm ht f.isFrame hβ + -δ • ContinuousLinearMap.id ℝ _) : ℝ) =
              2 * ((2 * Real.pi ^ 2)⁻¹ * ∫ y, ⟪β 0 y, β 1 y * β 2 y⟫ ∂frameVolume f.toFun) := by
  have := completeSpace_frameSobolevJets (V := FormSpace) f.isFrame
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms f.isFrame) :=
    (isClosed_twistedJets f.isFrame imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have hT := compactResolvent_sliceOperator ht f.isFrame
  have h1 := exists_boundedFlow_smul_id_eq hT
  refine h1.imp fun μ h2 => ⟨h2.1, fun δ hδ => ⟨(h2.2 δ hδ).2.1, fun β hβ T h => ?_⟩⟩
  have h5 := h.exists_intertwines ht hβ
  obtain ⟨U, -, hU⟩ := h5
  have h6 := injective_and_boundedFlow_smul_id hT hU (h2.2 δ hδ).2.1
  have h7 := ht.exists_isOddPair
  obtain ⟨a, b, p, p', hp⟩ := h7
  exact ⟨h6.1, (congrArg Int.cast h6.2).trans ((congrArg (fun K => (boundedFlow _ _ K _ : ℝ))
    (connectionTerm_zero ht f.isFrame)).symm.trans (h.boundedFlow_eq ht hβ hp))⟩

omit [IsKleinFour G] in
/-- The flow to the term of a connection from a small number and from the opposite number. -/
theorem exists_boundedFlow_connectionTerm_eq (ht : IsTwist f.toFun q) : ∃ μ > (0 : ℝ),
    ∀ δ ∈ Ioc 0 μ,
      Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
        (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)) ∧
      ∀ (β : Fin 3 → N → ℍ[ℝ]) (hβ : IsConnection (𝓡 3) q β),
        boundedFlow (twistedValue (twistForm q) imaginaryForms f.isFrame)
            (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)
            (connectionTerm ht f.isFrame hβ + -δ • ContinuousLinearMap.id ℝ _) =
          boundedFlow (twistedValue (twistForm q) imaginaryForms f.isFrame)
              (sliceOperator ht f.isFrame) (-δ • ContinuousLinearMap.id ℝ _)
              (connectionTerm ht f.isFrame hβ + -δ • ContinuousLinearMap.id ℝ _) -
            finrank ℝ (sliceOperator ht f.isFrame).ker := by
  have := completeSpace_frameSobolevJets (V := FormSpace) f.isFrame
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms f.isFrame) :=
    (isClosed_twistedJets f.isFrame imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have h1 := exists_boundedFlow_smul_id_eq (compactResolvent_sliceOperator ht f.isFrame)
  exact h1.imp fun μ h2 => ⟨h2.1, fun δ hδ => ⟨(h2.2 δ hδ).1, fun β hβ => (h2.2 δ hδ).2.2 _
    (add_mem_symmOps (connectionTerm_mem_symmOps ht f.isFrame hβ)
      (smul_mem_symmOps (fun _ _ => rfl) (-δ)))⟩⟩

end Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [Nonempty N] {G : Type*} [CommGroup G] [IsKleinFour G] [MulAction G N] [MulAction G M] [Fintype G]
  {q : G → ℍ[ℝ]} {o o' : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {f' : OrientedFrame o'}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ σ : M → ℝ}
  {R R' : N → Matrix (Fin 4) (Fin 4) ℝ} {j j' : OpenPartialHomeomorph (ℝ × N) M}

omit [Nonempty N] [IsKleinFour G] in
/-- **The index with a weight and the flows on the slices.** -/
theorem IsProductPart.index_weightedDeformation (h : IsProductPart G f.toFun e univ τ R j)
    (h' : IsProductPart G f'.toFun e univ (fun x => -τ x) R' j') (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (ht' : IsTwist f.toFun q) (ht'' : IsTwist f'.toFun q)
    (hσ : IsExhaustion e σ) (hσt : IsTimeUnion (fun x => τ x - 1) (fun x => -τ x - 1) σ)
    (hσG : ∀ (g : G) (x : M), σ (g • x) = σ x) {C : ℝ}
    (hC : ∀ x i k l, |structureFunction he i k l x| ≤ C) {δ : ℝ} {A : Fin 4 → M → ℍ[ℝ]}
    (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    {β β' : Fin 3 → N → ℍ[ℝ]} (hβ : IsConnection (𝓡 3) q β) (hβ' : IsConnection (𝓡 3) q β')
    {j₁ j₂ : OpenPartialHomeomorph (ℝ × N) M}
    (h₁ : IsProductEnd G f.toFun e (fun x => τ x - 1) R j₁)
    (h₂ : IsProductEnd G f'.toFun e (fun x => -τ x - 1) R' j₂)
    (hj₁ : ⇑j₁ = fun p => j (p.1 + 1, p.2)) (hj₂ : ⇑j₂ = fun p => j' (p.1 + 1, p.2))
    (hlim : HasExpLimit (fun x => τ x - 1) R j₁ A β)
    (hlim' : HasExpLimit (fun x => -τ x - 1) R' j₂ A β')
    (i₁ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht' f.isFrame) (δ • ContinuousLinearMap.id ℝ _)))
    (i₂ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f'.isFrame)
      (sliceOperator ht'' f'.isFrame) (-δ • ContinuousLinearMap.id ℝ _)))
    (k₁ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht' f.isFrame)
      (connectionTerm ht' f.isFrame hβ + -δ • ContinuousLinearMap.id ℝ _)))
    (k₂ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f'.isFrame)
      (sliceOperator ht'' f'.isFrame)
      (connectionTerm ht'' f'.isFrame hβ' + -δ • ContinuousLinearMap.id ℝ _))) :
    (weightedDeformation ht hA hm hσ hσG δ).toLinearMap.index =
      boundedFlow (twistedValue (twistForm q) imaginaryForms f.isFrame)
        (sliceOperator ht' f.isFrame) (δ • ContinuousLinearMap.id ℝ _)
        (connectionTerm ht' f.isFrame hβ + -δ • ContinuousLinearMap.id ℝ _) +
      boundedFlow (twistedValue (twistForm q) imaginaryForms f'.isFrame)
        (sliceOperator ht'' f'.isFrame) (-δ • ContinuousLinearMap.id ℝ _)
        (connectionTerm ht'' f'.isFrame hβ' + -δ • ContinuousLinearMap.id ℝ _) := by
  have hτ := h.contMDiff_time.continuous
  have hc₁ : Continuous fun x => τ x - 1 := hτ.sub continuous_const
  have hc₂ : Continuous fun x => -τ x - 1 := hτ.neg.sub continuous_const
  have h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ]) := isConnection_zero I
  have hm0 : MemLp (deformationPotential he 0) ∞ (frameVolume e) :=
    memLp_top_deformationPotential (fun _ => continuous_const) hC (K := 0) fun i x => by simp
  -- the operator with a constant term
  have hR := h.bijective_constantTerm he ht δ f.isFrame ht' (h0 := h0) (hm := hm0) hσ hC i₁
  have hR₁ := h.hasSliceLimit_constantTerm he ht δ f.isFrame ht' h₁ hj₁
  have hR₂ := h'.hasSliceLimit_constantTerm he ht (-δ) f'.isFrame ht'' h₂ hj₂
  rw [h.constantTerm_neg he ht δ h'] at hR₂
  -- the operator with the weight
  have hB' := h₁.exists_hasSliceLimit_pair (hf₁ := f.isFrame) (hf₂ := f'.isFrame) h₂ ht ht' ht''
    (h0 := h0) (hm0 := hm0) hA hm hβ hβ' hlim.hasFormLimit hlim'.hasFormLimit
  obtain ⟨B, hB₁, hB₂, hB⟩ := hB'
  have hW₁ := h₁.hasSliceLimit_weightTerm_of_eq f.isFrame he ht ht' hσ hσG hc₁ hσt.left (-δ)
  have hW₂ := h₂.hasSliceLimit_weightTerm_of_eq f'.isFrame he ht ht'' hσ hσG hc₂ hσt.right (-δ)
  have hW : weightedDeformation ht hA hm hσ hσG δ = deformationOperator ht h0 hm0 +
      (B + weightTerm ht he hσ hσG (-δ)) ∘L twistedValue (twistForm q) imaginaryForms he := by
    rw [ContinuousLinearMap.add_comp, ← add_assoc, ← hB, weightedDeformation]
  have h3 := hσt.index_sub_index_eq_boundedFlow_add h₁ h₂ f.isFrame f'.isFrame he ht ht' ht'' hσ hσG
    hc₁ hc₂ (fun g x => by rw [h.time_smul_line]) (fun g x => by rw [h.time_smul_line]) hC hR₁ hR₂
    i₁ i₂ (IsProductEnd.HasSliceLimit.add h₁ f.isFrame he ht ht' hB₁ hW₁)
    (IsProductEnd.HasSliceLimit.add h₂ f'.isFrame he ht ht'' hB₂ hW₂) k₁ k₂ (h0 := h0) (hm := hm0)
  exact (congrArg (fun T => T.toLinearMap.index) hW).trans (index_eq_of_bijective hR h3)

/-- **The index with a weight** of connections which tend exponentially to trivial connections of
rotations on both ends. -/
theorem IsProductPart.exists_forall_index_eq (h : IsProductPart G f.toFun e univ τ R j)
    (h' : IsProductPart G f'.toFun e univ (fun x => -τ x) R' j') (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (ht' : IsTwist f.toFun q) (ht'' : IsTwist f'.toFun q)
    (hσ : IsExhaustion e σ) (hσt : IsTimeUnion (fun x => τ x - 1) (fun x => -τ x - 1) σ)
    (hσG : ∀ (g : G) (x : M), σ (g • x) = σ x) :
    ∃ μ > (0 : ℝ), ∀ δ ∈ Ioc 0 μ, ∀ (A A₀ : Fin 4 → M → ℍ[ℝ]) (hA : IsConnection I q A)
      (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (β β' : Fin 3 → N → ℍ[ℝ])
      (T T' : N → ℍ[ℝ] →L[ℝ] ℍ[ℝ]), Integrable (energyDensity he A) (frameVolume e) →
      IsConnection (𝓡 3) q β → IsConnection (𝓡 3) q β' →
      IsTrivialisation (𝓡 3) f.toFun q β univ T → IsTrivialisation (𝓡 3) f'.toFun q β' univ T' →
      (∀ᶠ t in atTop, IsConstantAt R j A₀ β t) → (∀ᶠ t in atTop, IsConstantAt R' j' A₀ β' t) →
      (∃ m > 0, ∃ D : ℝ, ∀ z, ‖toForm (A - A₀) z‖ ≤ D * Real.exp (-(m * |τ z|))) →
        ((weightedDeformation ht hA hm hσ hσG δ).toLinearMap.index : ℝ) =
          2 * charge he A - finrank ℝ (sliceOperator ht' f.isFrame).ker := by
  have h1 := exists_boundedFlow_isTrivialisation ht'
  have h1' := exists_boundedFlow_isTrivialisation ht''
  obtain ⟨μ, hμ, h2⟩ := h1
  obtain ⟨μ', hμ', h2'⟩ := h1'
  have h3 := h.exists_isProductEnd 1
  have h3' := h'.exists_isProductEnd 1
  obtain ⟨j₁, h₁, hj₁⟩ := h3
  obtain ⟨j₂, h₂, hj₂⟩ := h3'
  have hθ := h.exists_isExhaustion_hasTranslations he
  obtain ⟨θ, hθ, hθt, -, -⟩ := hθ
  obtain ⟨C, hC⟩ := hθt.exists_structureFunction_le he (hθ.isCompact_le 1)
  have hz := exists_boundedFlow_connectionTerm_eq ht'
  obtain ⟨μ₀, hμ₀, hz⟩ := hz
  have hτ := h.contMDiff_time.continuous
  refine ⟨min μ₀ (min μ μ'), lt_min hμ₀ (lt_min hμ hμ'), fun δ hδ A A₀ hA hm β β' T T' hE hβ hβ' hT₁
    hT₂ hA₀ hA₀' hAA₀ => ?_⟩
  obtain ⟨m, hm1, D, hD⟩ := hAA₀
  have hδ' := le_min_iff.1 (le_min_iff.1 hδ.2).2
  have hlim := h.hasExpLimit h₁ hj₁ (fun i => (hA i).1.continuous) (fun i => (hβ i).1.continuous)
    hA₀ hm1 hD
  have hlim' := h'.hasExpLimit h₂ hj₂ (fun i => (hA i).1.continuous)
    (fun i => (hβ' i).1.continuous) hA₀' hm1 fun z => by rw [abs_neg]; exact hD z
  have h4 := h2 δ ⟨hδ.1, hδ'.1⟩
  have h4' := h2' δ ⟨hδ.1, hδ'.2⟩
  have h5 := h4.2 β hβ T hT₁
  have h5' := h4'.2 β' hβ' T' hT₂
  have hz := hz δ ⟨hδ.1, (le_min_iff.1 hδ.2).1⟩
  have h6 := h.index_weightedDeformation h' he ht ht' ht'' hσ hσt hσG hC hA hm hβ hβ' h₁ h₂ hj₁ hj₂
    hlim hlim' hz.1 h4'.1 h5.1 h5'.1
  have h7 := hσt.charge_eq h₁ h₂ f.isFrame f'.isFrame he hσ (hτ.sub continuous_const)
    (hτ.neg.sub continuous_const) (fun i => (hA i).1) (fun i => (hA i).2.1) hE
    (fun i => (hβ i).1.continuous) (fun i => (hβ' i).1.continuous)
    (fun i => (hβ i).2.1) (fun i => (hβ' i).2.1)
    (fun p hp => hlim.memLp h₁ f.isFrame he (hτ.sub continuous_const)
      (fun i => (hA i).1.continuous) (fun i => (hβ i).1.continuous) hp)
    fun p hp => hlim'.memLp h₂ f'.isFrame he (hτ.neg.sub continuous_const)
      (fun i => (hA i).1.continuous) (fun i => (hβ' i).1.continuous) hp
  have h8 : ∀ {a b c : ℝ} {m n l s : ℤ} {r : ℕ}, c = a + b → m = s + l → s = n - r →
      (n : ℝ) = 2 * a → (l : ℝ) = 2 * b → (m : ℝ) = 2 * c - r := by
    rintro a b c m n l s r rfl rfl rfl hn hl
    rw [Int.cast_add, Int.cast_sub, Int.cast_natCast, hn, hl]
    ring
  exact h8 (h7.trans (mul_add _ _ _)) h6 (hz.2 β hβ) h5.2 h5'.2

end FurtherProofs.PropertyP
