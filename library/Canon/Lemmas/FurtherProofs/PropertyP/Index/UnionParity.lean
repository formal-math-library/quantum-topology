/-
The parity of the index with two product ends.
-/
import Canon.Lemmas.InstantonFloer.Closed.DegreeInteger
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TermGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TrivialSlices
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TurnParity
import Canon.Lemmas.FurtherProofs.PropertyP.Index.UnionLinearization

/-!
# The parity of the index with two ends

On a framed four-manifold with two product ends let the deformation operator be complex linear on
the second one.  Then the parity of its index, with a term whose limit on the slices of the first
end is a given operator, depends only on these slices and on the degree of the field of complex
structures on them.

## Main results

* `FurtherProofs.PropertyP.IsTimeUnion.exists_hasSliceLimit_even_index`: an even index.
* `FurtherProofs.PropertyP.IsTimeUnion.exists_index_eq`: the parity of the index.
* `FurtherProofs.PropertyP.IsTimeUnion.exists_index_eq_of_isLinearization`: the same for the
  linearised equation with a slice term.
-/

open scoped Manifold ContDiff ENNReal NNReal Matrix Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow InstantonFloer.Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ E₁ H₁}
  {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold J₁ ∞ N₁]
  [BoundarylessManifold J₁ N₁] [CompactSpace N₁] [T2Space N₁] [MeasurableSpace N₁] [BorelSpace N₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {J₂ : ModelWithCorners ℝ E₂ H₂}
  {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold J₂ ∞ N₂]
  [BoundarylessManifold J₂ N₂] [CompactSpace N₂] [T2Space N₂] [MeasurableSpace N₂] [BorelSpace N₂]
  {G : Type*} [Group G] [MulAction G N₁] [MulAction G N₂] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f₁ : Fin 3 → (y : N₁) → TangentSpace J₁ y}
  {f₂ : Fin 3 → (y : N₂) → TangentSpace J₂ y} {τ₁ τ₂ τ : M → ℝ}
  {R₁ : N₁ → Matrix (Fin 4) (Fin 4) ℝ} {R₂ : N₂ → Matrix (Fin 4) (Fin 4) ℝ}
  {j₁ : OpenPartialHomeomorph (ℝ × N₁) M} {j₂ : OpenPartialHomeomorph (ℝ × N₂) M}
  {s : M → ℍ[ℝ]} {c : N₁ → ℍ[ℝ]} {β : Fin 3 → N₂ → ℍ[ℝ]}
  {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}

section Slice

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  {G : Type*} [Group G] [Fintype G] [MulAction G N] {q : G → ℍ[ℝ]}
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}

namespace SliceTerm

variable (ht : IsTwist f.toFun q) (S : SliceTerm f.isFrame q) {α β : Fin 3 → N → ℍ[ℝ]}
  (hα : IsConnection (𝓡 3) q α) (hβ : IsConnection (𝓡 3) q β) {g : N → ℍ[ℝ]}
  (hg : g ∈ gaugeGroup (𝓡 3) q) (hαβ : β = gaugeTransform f.toFun g α)

include hg hαβ in
/-- **The operator on the slices at a gauge transform** of a connection is injective if it is at the
connection. -/
theorem injective_of_eq_gaugeTransform
    (hinj : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) (connectionTerm ht f.isFrame hα + S.operator hα))) :
    Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) (connectionTerm ht f.isFrame hβ + S.operator hβ)) := by
  obtain ⟨U, hU, hi⟩ := exists_intertwines_gaugeTransform ht ⟨hg.1, hg.2.1⟩
    (fun c y => .inl (hg.2.2 c y)) hβ hα hαβ
  have hinj' := injective_perturbed_of_intertwines (intertwines_perturbed_add hi
    (S.operator_conjugation ht hg hα hβ hαβ hU)) (compactResolvent_sliceOperator ht
      f.isFrame).injective hinj
  rwa [perturbed_zero] at hinj'

theorem mem_symmOps : connectionTerm ht f.isFrame hα + S.operator hα ∈ symmOps _ :=
  add_mem_symmOps (connectionTerm_mem_symmOps ht f.isFrame hα) (S.operator_mem_symmOps ht hα)

include hg hαβ in
/-- **The flow between gauge transforms is even.** -/
theorem exists_boundedFlow_eq_add {a b : G} {w w' : N → ℍ[ℝ]} (hw : IsOddPair a b w w')
    {K : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun))} (hK : K ∈ symmOps _) :
    ∃ n : ℤ, boundedFlow (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) K (connectionTerm ht f.isFrame hβ + S.operator hβ) =
        boundedFlow (twistedValue (twistForm q) imaginaryForms f.isFrame)
          (sliceOperator ht f.isFrame) K (connectionTerm ht f.isFrame hα + S.operator hα) +
            2 * n := by
  have := completeSpace_frameSobolevJets (V := FormSpace) f.isFrame
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms f.isFrame) :=
    (isClosed_twistedJets f.isFrame imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have hg' : g ∈ InstantonFloer.Closed.gaugeGroup N := ⟨hg.1, hg.2.1⟩
  obtain ⟨n, hn⟩ := exists_int_gaugeDegree_eq f hg'
  have h1 : chernSimons f β = chernSimons f α + gaugeDegree f g :=
    hαβ ▸ chernSimons_gaugeTransform f (fun i => ⟨(hα i).1, (hα i).2.1⟩) hg'
  have h2 : 2 * (chernSimons f β - chernSimons f α) = ((2 * n : ℤ) : ℝ) := by
    rw [h1, add_sub_cancel_left, hn]
    push_cast
    rfl
  have h3 := Int.cast_injective ((S.boundedFlow_gaugeTransform ht hw hg hα hβ hαβ).trans h2)
  exact ⟨n, by rw [← boundedFlow_add (compactResolvent_sliceOperator ht f.isFrame) hK
    (S.mem_symmOps ht hα) (S.mem_symmOps ht hβ), h3]⟩

end SliceTerm

end Slice

namespace IsTimeUnion

/-- **The index is even** if the operator commutes with the complex structure on both ends. -/
theorem exists_hasSliceLimit_even_index (h : IsTimeUnion τ₁ τ₂ τ)
    (h₁ : IsProductEnd G f₁ e τ₁ R₁ j₁) (h₂ : IsProductEnd G f₂ e τ₂ R₂ j₂)
    (hf₁ : IsLocalFrameOn J₁ E₁ ∞ f₁ univ) (hf₂ : IsLocalFrameOn J₂ E₂ ∞ f₂ univ)
    (he : IsLocalFrameOn I E ∞ e univ) {hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)}
    (ht : IsTwist e q) (ht₁ : IsTwist f₁ q) (ht₂ : IsTwist f₂ q) (hτ : IsExhaustion e τ)
    (hc₁ : Continuous τ₁) (hc₂ : Continuous τ₂) (hG₁ : ∀ (g : G) (x : M), τ₁ (g • x) = τ₁ x)
    (hG₂ : ∀ (g : G) (x : M), τ₂ (g • x) = τ₂ x) (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hs2 : ∀ x, s x * s x = -1) (hsG : ∀ (g : G) x, s (g • x) = s x)
    (hsC : ∃ C, ∀ i x, ‖frameDeriv e i s x‖ ≤ C)
    (hs0 : ∃ r, ∀ x, r < τ₂ x → leftCommutator he s x = 0) (hc : ContMDiff J₁ 𝓘(ℝ, ℍ[ℝ]) ∞ c)
    (hsc : ∀ t y, 0 < t → quaternionTurn (R₁ y) (s (j₁ (t, y))) = c y)
    {k : N₁ → FormSpace →L[ℝ] FormSpace} (hk : Continuous k) (hkm : MemLp k ∞ (frameVolume f₁))
    (hkr : IsTwistedField k (twistForm q) imaginaryForms (twistForm q) imaginaryForms)
    (hks : ∀ y v w, ⟪k y v, w⟫ = ⟪v, k y w⟫)
    (hkc : ∀ y v, ∑ l, sliceSymbol l (formLeft (frameDeriv f₁ l c y) v) +
      (sliceField hf₁ y (formLeft (c y) v) - formLeft (c y) (sliceField hf₁ y v)) +
        (k y (formLeft (c y) v) - formLeft (c y) (k y v)) = 0) (hβ : IsConnection J₂ q β) :
    ∃ B, h₁.HasSliceLimit hf₁ he ht ht₁ B (twistedField (frameVolume f₁) k hkm hkr) ∧
      h₂.HasSliceLimit hf₂ he ht ht₂ B (connectionTerm ht₂ hf₂ hβ) ∧
      (IsFredholm (deformationOperator ht h0 hm +
        B ∘L twistedValue (twistForm q) imaginaryForms he) →
          Even (deformationOperator ht h0 hm +
            B ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index) := by
  obtain ⟨A₁, hA₁, hm₁, hr₁, hz₁, ha₁⟩ := h₁.exists_field he ht ht₁ hc₁ hG₁ hk hkr
  obtain ⟨A₂, hA₂, hm₂, hr₂, hz₂, ha₂⟩ := h₂.exists_field he ht ht₂ hc₂ hG₂
    hβ.continuous_sliceBracket (hβ.isTwistedField_sliceBracket ht₂.ne_zero)
  set A : M → FormSpace →L[ℝ] FormSpace := A₁ + A₂
  have hA : Continuous A := continuous_clm_apply.2 fun v =>
    (hA₁.clm_apply continuous_const).add (hA₂.clm_apply continuous_const)
  have hAm : MemLp A ∞ (frameVolume e) :=
    MemLp.mono' (f := A) (hm₁.norm.add hm₂.norm) hA.aestronglyMeasurable (ae_of_all _ fun x =>
      (A x).opNorm_le_bound (add_nonneg (norm_nonneg (A₁ x)) (norm_nonneg (A₂ x))) fun v =>
        (norm_add_le (A₁ x v) (A₂ x v)).trans ((add_le_add ((A₁ x).le_opNorm v)
          ((A₂ x).le_opNorm v)).trans_eq (add_mul _ _ _).symm))
  have hAr : IsTwistedField A (twistForm q) imaginaryForms (twistForm q) imaginaryForms :=
    ⟨fun x v hv => imaginaryForms.add_mem (hr₁.mem x v hv) (hr₂.mem x v hv), fun g x v => by
      show A₁ (g • x) _ + A₂ (g • x) _ = twistForm q g (A₁ x v + A₂ x v)
      rw [hr₁.smul, hr₂.smul, map_add]⟩
  have hA1 : ∀ x, 1 < τ₁ x → A x = A₁ x := fun x hx => by
    have h1 : A₂ x = 0 := hz₂ x (h.disjoint x (one_pos.trans hx))
    refine ContinuousLinearMap.ext fun v => ?_
    show A₁ x v + A₂ x v = _
    rw [h1, _root_.zero_apply, add_zero]
  have hA2 : ∀ x, 1 < τ₂ x → A x = A₂ x := fun x hx => by
    have h1 : A₁ x = 0 := hz₁ x (h.symm.disjoint x (one_pos.trans hx))
    refine ContinuousLinearMap.ext fun v => ?_
    show A₁ x v + A₂ x v = _
    rw [h1, _root_.zero_apply, zero_add]
  obtain ⟨r, hr⟩ := hs0
  refine ⟨twistedField (frameVolume e) A hAm hAr, h₁.hasSliceLimit_twistedField hf₁ he ht ht₁ hAm
    hAr hk hkm hkr hks fun ε hε => ⟨1, fun x hx => ?_⟩, h₂.hasSliceLimit_twistedField hf₂ he ht ht₂
    hAm hAr hβ.continuous_sliceBracket _ _ (inner_sliceBracket β) fun ε hε => ⟨1, fun x hx => ?_⟩,
    even_index_of_leftCommutator ht hs hs2 hsG hsC hA hAm hAr (hτ.isCompact_le (max 1 r))
      fun x hx v => ?_⟩
  · refine (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v => ?_).trans hε.le
    rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, hA1 x hx, ha₁ x hx, zero_mul,
      norm_le_zero_iff]
    exact sub_self _
  · refine (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v => ?_).trans hε.le
    rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, hA2 x hx, ha₂ x hx, zero_mul,
      norm_le_zero_iff]
    exact sub_self _
  · have hx1 : max 1 r < τ x := not_le.1 hx
    rcases h.pos_or_pos x ((le_max_left _ _).trans_lt hx1) with h1 | h1
    · rw [h.left x h1] at hx1
      have hx2 := (le_max_left _ _).trans_lt hx1
      rw [hA1 x hx2]
      exact h₁.leftCommutator_add_eq_zero hf₁ he hs hc hsc hkc h1 (ha₁ x hx2) v
    · rw [h.right x h1] at hx1
      have hx2 := (le_max_left _ _).trans_lt hx1
      have hR := h₂.turn_mem (j₂.symm x).2
      rw [hr x ((le_max_right _ _).trans_lt hx1), hA2 x hx2, _root_.zero_apply, zero_add,
        ← norm_eq_zero, ← norm_formTurn_valueTurn hR, map_sub, ha₂ x hx2, valueTurn_formLeft hR,
        ha₂ x hx2, formTurn_formLeft hR, sliceBracket, formBracket_formLeft, sub_self, norm_zero]

section Parity

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  [MulAction G N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {u : N → ℍ[ℝ]}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- The index and the flow on the slices of the first end from the operator without terms of the
frame. -/
theorem exists_index_eq (h : IsTimeUnion τ₁ τ₂ τ) (h₁ : IsProductEnd G f.toFun e τ₁ R j)
    (h₂ : IsProductEnd G f₂ e τ₂ R₂ j₂) (hf₂ : IsLocalFrameOn J₂ E₂ ∞ f₂ univ)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht₁ : IsTwist f.toFun q)
    (ht₂ : IsTwist f₂ q) {a b : G} {w w' : N → ℍ[ℝ]} (hw : IsOddPair a b w w')
    (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hc₁ : Continuous τ₁)
    (hc₂ : Continuous τ₂) (hG₁ : ∀ (g : G) (x : M), τ₁ (g • x) = τ₁ x)
    (hG₂ : ∀ (g : G) (x : M), τ₂ (g • x) = τ₂ x)
    {C : ℝ} (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C)
    {hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)}
    {K : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun))} (hK : K ∈ symmOps _)
    (hinj₁ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht₁ f.isFrame) K)) (hβ : IsConnection J₂ q β)
    (hinj₂ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf₂)
      (sliceOperator ht₂ hf₂) (connectionTerm ht₂ hf₂ hβ)))
    {B : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hB₁ : h₁.HasSliceLimit f.isFrame he ht ht₁ B K)
    (hB₂ : h₂.HasSliceLimit hf₂ he ht ht₂ B (connectionTerm ht₂ hf₂ hβ))
    (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs2 : ∀ x, s x * s x = -1)
    (hsG : ∀ (g : G) x, s (g • x) = s x) (hsC : ∃ C, ∀ i x, ‖frameDeriv e i s x‖ ≤ C)
    (hs0 : ∃ r, ∀ x, r < τ₂ x → leftCommutator he s x = 0)
    (hu : u ∈ InstantonFloer.Closed.gaugeGroup N) (huG : ∀ (g : G) y, u (g • y) = u y)
    (hsu : ∀ t y, 0 < t → quaternionTurn (R y) (s (j (t, y))) = u y * ⟨0, 1, 0, 0⟩ * star (u y))
    {ε : ℝ} (hk₀ : MemLp (leftField f.isFrame ε 0) ∞ (frameVolume f.toFun))
    (hr₀ : IsTwistedField (leftField f.isFrame ε 0) (twistForm q) imaginaryForms (twistForm q)
      imaginaryForms)
    (hε : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
        (sliceOperator ht₁ f.isFrame) (twistedField (frameVolume f.toFun) _ hk₀ hr₀))) :
    ∃ k : ℤ, ((deformationOperator ht h0 hm +
      B ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index : ℝ) =
        boundedFlow (twistedValue (twistForm q) imaginaryForms f.isFrame)
          (sliceOperator ht₁ f.isFrame) (twistedField (frameVolume f.toFun) _ hk₀ hr₀) K +
            3 / 4 * gaugeDegree f u + 2 * k := by
  obtain ⟨k, hkm, hkr, hk, hks, hkc, hinj', h3⟩ := exists_leftField ht₁ hw hu huG ⟨0, 1, 0, 0⟩ hk₀
    hr₀ hε
  obtain ⟨B', hB₁', hB₂', hB'⟩ := h.exists_hasSliceLimit_even_index h₁ h₂ f.isFrame hf₂ he ht ht₁
    ht₂ (h0 := h0) (hm := hm) hτ hc₁ hc₂ hG₁ hG₂ hs hs2 hsG hsC hs0
    (contMDiff_mul_const_mul_star hu _) hsu hk hkm hkr hks hkc hβ
  obtain ⟨n, hn⟩ := hB' (h.isFredholm_of_hasSliceLimit h₁ h₂ f.isFrame hf₂ he ht ht₁ ht₂ hτ hτG
    hc₁ hc₂ hG₁ hG₂ hC hB₁' hB₂' hinj' hinj₂)
  have h1 := h.index_sub_index_eq_boundedFlow_add h₁ h₂ f.isFrame hf₂ he ht ht₁ ht₂ (h0 := h0)
    (hm := hm) hτ hτG hc₁ hc₂ hG₁ hG₂ hC hB₁' hB₂' hinj' hinj₂ hB₁ hB₂ hinj₁ hinj₂
  have := completeSpace_frameSobolevJets (V := FormSpace) f.isFrame
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms f.isFrame) :=
    (isClosed_twistedJets f.isFrame imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have := completeSpace_frameSobolevJets (V := FormSpace) hf₂
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms hf₂) :=
    (isClosed_twistedJets hf₂ imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  rw [hn, ← boundedFlow_add (compactResolvent_sliceOperator ht₁ f.isFrame)
    (twistedField_mem_symmOps hkm hkr hks) (twistedField_mem_symmOps hk₀ hr₀ (inner_leftField
      fun _ _ => rfl)) hK, boundedFlow_self (compactResolvent_sliceOperator ht₂ hf₂)
        (connectionTerm_mem_symmOps ht₂ hf₂ hβ), add_zero, sub_eq_iff_eq_add] at h1
  refine ⟨n, ?_⟩
  rw [h1, ← h3]
  push_cast
  ring

/-- **The parity of the index of the linearised equation** at a connection which is near a transform
of `α` on the slices of the first end, where the perturbation is the term `S`. -/
theorem exists_index_eq_of_isLinearization (h : IsTimeUnion τ₁ τ₂ τ)
    (h₁ : IsProductEnd G f.toFun e τ₁ R j) (h₂ : IsProductEnd G f₂ e τ₂ R₂ j₂)
    {hf₂ : IsLocalFrameOn J₂ E₂ ∞ f₂ univ} {he : IsLocalFrameOn I E ∞ e univ} (ht : IsTwist e q)
    (ht₁ : IsTwist f.toFun q) (ht₂ : IsTwist f₂ q) {a b : G} {w w' : N → ℍ[ℝ]}
    (hw : IsOddPair a b w w') (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)
    (hc₁ : Continuous τ₁) (hc₂ : Continuous τ₂) (hG₁ : ∀ (g : G) (x : M), τ₁ (g • x) = τ₁ x)
    (hG₂ : ∀ (g : G) (x : M), τ₂ (g • x) = τ₂ x) {C : ℝ}
    (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C) {C' : ℝ≥0} (hC' : IsEmbedded he q C')
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs2 : ∀ x, s x * s x = -1)
    (hsG : ∀ (g : G) x, s (g • x) = s x) (hsC : ∃ C, ∀ i x, ‖frameDeriv e i s x‖ ≤ C)
    (hs0 : ∃ r, ∀ x, r < τ₂ x → leftCommutator he s x = 0)
    (hu : u ∈ InstantonFloer.Closed.gaugeGroup N) (huG : ∀ (g : G) y, u (g • y) = u y)
    (hsu : ∀ t y, 0 < t → quaternionTurn (R y) (s (j (t, y))) = u y * ⟨0, 1, 0, 0⟩ * star (u y))
    {ε : ℝ} (hk₀ : MemLp (leftField f.isFrame ε 0) ∞ (frameVolume f.toFun))
    (hr₀ : IsTwistedField (leftField f.isFrame ε 0) (twistForm q) imaginaryForms (twistForm q)
      imaginaryForms)
    (hε : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
        (sliceOperator ht₁ f.isFrame) (twistedField (frameVolume f.toFun) _ hk₀ hr₀)))
    {S : SliceTerm f.isFrame q} {P : Perturbation (I := I) e q} {ρ : ℝ → ℝ}
    (hP : P.IsEndTerm S τ₁ R j ρ) (hρ : ∃ T, ∀ t, T < t → ρ t = 1) {r : ℝ}
    (hP' : P.HasDomain {x | τ₂ x ≤ r}) {α : Fin 3 → N → ℍ[ℝ]} (hα : IsConnection (𝓡 3) q α)
    (hinj₁ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht₁ f.isFrame) (connectionTerm ht₁ f.isFrame hα + S.operator hα)))
    (hβ : IsConnection J₂ q β)
    (hinj₂ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf₂)
      (sliceOperator ht₂ hf₂) (connectionTerm ht₂ hf₂ hβ))) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : IsConnection I q A) {g : N → ℍ[ℝ]} (hg : g ∈ gaugeGroup (𝓡 3) q)
    (hlim₁ : HasFormLimit τ₁ R j A (gaugeTransform f.toFun g α)) (hlim₂ : HasFormLimit τ₂ R₂ j₂ A β)
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} (hD : IsLinearization he P A D) :
    ∃ k : ℤ, (D.toLinearMap.index : ℝ) =
        boundedFlow (twistedValue (twistForm q) imaginaryForms f.isFrame)
          (sliceOperator ht₁ f.isFrame) (twistedField (frameVolume f.toFun) _ hk₀ hr₀)
            (connectionTerm ht₁ f.isFrame hα + S.operator hα) + 3 / 4 * gaugeDegree f u +
              2 * k := by
  have h0 := isConnection_zero (q := q) I (M := M) (ι := Fin 4)
  have hm : MemLp (deformationPotential he 0) ∞ (frameVolume e) :=
    memLp_top_deformationPotential (fun _ => continuous_const) hC fun _ _ => norm_zero.le
  have hβ₁ : IsConnection (𝓡 3) q (gaugeTransform f.toFun g α) := hα.gaugeTransform ht₁ f.isFrame hg
  obtain ⟨B, hB₁, hB₂, rfl⟩ := h.exists_hasSliceLimit_of_isLinearization h₁ h₂ ht ht₁ ht₂ hτ hc₁ hc₂
    hG₁ hG₂ hC' hd hC (h0 := h0) (hm0 := hm) hP hρ hP' hA hβ₁ hβ hlim₁ hlim₂ hD
  obtain ⟨n, hn⟩ := S.exists_boundedFlow_eq_add ht₁ hα hβ₁ hg rfl hw
    (twistedField_mem_symmOps hk₀ hr₀ (inner_leftField fun _ _ => rfl))
  obtain ⟨k, hk⟩ := h.exists_index_eq h₁ h₂ hf₂ he ht ht₁ ht₂ hw hτ hτG hc₁ hc₂ hG₁ hG₂ hC
    (h0 := h0) (hm := hm) (S.mem_symmOps ht₁ hβ₁)
      (S.injective_of_eq_gaugeTransform ht₁ hα hβ₁ hg rfl hinj₁) hβ hinj₂ hB₁ hB₂ hs hs2 hsG hsC hs0
        hu huG hsu hk₀ hr₀ hε
  refine ⟨k + n, ?_⟩
  rw [hk, hn]
  push_cast
  ring

end Parity

end IsTimeUnion

end FurtherProofs.PropertyP
