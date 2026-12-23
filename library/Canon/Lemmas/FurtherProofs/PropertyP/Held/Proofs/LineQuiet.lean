/-
Connections on the product of the line with a closed manifold which are close to a model far out.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.QuietPart
import Canon.Lemmas.FurtherProofs.PropertyP.End.SlabChange
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineExhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.ProductGap
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.SlowCutoff

/-!
# Both ends of the product of the line with a closed manifold

On the product of the line with a closed manifold there are cut-off functions with small
derivatives, and the connections which are close to a model at both ends have a common gap, if the
model has no parallel functions there.

## Main results

* `FurtherProofs.PropertyP.IsTimeUnion.isQuiet_singleton`: connections close to a model.
* `FurtherProofs.PropertyP.IsProductPart.exists_isSlowCutoff`: the cut-off functions.
* `FurtherProofs.PropertyP.IsTimeUnion.exists_hasGap`: the gap.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {τ τ₁ τ₂ σ : M → ℝ}

section Quiet

variable {𝓑 : Set (Fin 4 → M → ℍ[ℝ])} {A B : Fin 4 → M → ℍ[ℝ]} {t t' : ℝ} {δ δ₁ δ₂ : ℝ≥0}

/-- Connections close to the models on a set are close to them on a smaller set. -/
theorem IsQuiet.of_lt (h : IsQuiet he q τ 𝓑 A t δ) (hσ : ∀ x, t' < σ x → t < τ x) :
    IsQuiet he q σ 𝓑 A t' δ := by
  obtain ⟨B, hB, w, hw, h1, h2⟩ := h.exists_near
  exact ⟨fun x hx => h.energyDensity_le x (hσ x hx), B, hB, w, hw, fun x hx => h1 x (hσ x hx),
    fun p hp => (eLpNorm_mono_measure _ (Measure.restrict_mono hσ le_rfl)).trans (h2 p hp)⟩

/-- A connection which is close to a model on both parts of the ends is close to it on all ends. -/
theorem IsTimeUnion.isQuiet_singleton (h : IsTimeUnion τ₁ τ₂ σ) (hτ₁ : Continuous τ₁)
    (hτ₂ : Continuous τ₂) (hσ : Continuous σ) (hτG : ∀ (g : G) x, τ₁ (g • x) = τ₁ x) (ht : 1 ≤ t)
    (h₁ : IsQuiet he q τ₁ {B} A t δ₁) (h₂ : IsQuiet he q τ₂ {B} A t δ₂) :
    IsQuiet he q σ {B} A t (δ₁ + δ₂) := by
  have h1 := h.isQuiet hτ₁ hτ₂ hτG ht h₁ h₂
  rw [image2_singleton] at h1
  obtain ⟨_, rfl, w, hw, h2, h3⟩ := h1.exists_near
  have h4 : ∀ x, t < σ x → toForm (gaugeTransform e w A - joinForm τ₁ τ₂ B B) x =
      toForm (gaugeTransform e w A - B) x := fun x hx => by
    ext i : 1
    refine congrArg (gaugeTransform e w A i x - ·) ?_
    rcases h.pos_or_pos x (ht.trans_lt hx) with h5 | h5
    · exact h.joinForm_eq (by linarith [h.left x h5]) i
    · rw [← joinForm_comm]
      exact h.symm.joinForm_eq (by linarith [h.right x h5]) i
  refine ⟨h1.energyDensity_le, B, rfl, w, hw, fun x hx => ?_, fun p hp => ?_⟩
  · rw [← h4 x hx]
    exact h2 x hx
  · rw [← eLpNorm_congr_ae ((ae_restrict_iff' (isOpen_lt continuous_const hσ).measurableSet).2
      (ae_of_all _ h4))]
    exact h3 p hp

end Quiet

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [MulAction G N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {R R' : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j j' : OpenPartialHomeomorph (ℝ × N) M}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold J N]
  [CompactSpace N] in
/-- The product of the line with a connected manifold is connected. -/
theorem IsProductPart.preconnectedSpace [PreconnectedSpace N]
    (h : IsProductPart G f e univ τ R j) : PreconnectedSpace M := by
  have h1 : j '' univ = univ := eq_univ_of_forall fun x => by
    obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
    exact ⟨_, mem_univ _, hy⟩
  exact ⟨h1 ▸ isPreconnected_univ.image j
    (j.continuousOn.mono fun p _ => h.mem_source (mem_univ _))⟩

/-- **Cut-off functions with small derivatives.** -/
theorem IsProductPart.exists_isSlowCutoff [T2Space M] (h : IsProductPart G f e univ τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (hσ : IsExhaustion e σ)
    (hσG : ∀ (g : G) x, σ (g • x) = σ x)
    (hσt : IsTimeUnion (fun x => τ x - 1) (fun x => -τ x - 1) σ) :
    ∃ χ : ℕ → M → ℝ, IsSlowCutoff e G χ := by
  have := isLocallyFiniteMeasure_frameVolume hf
  refine hσ.exists_isSlowCutoff hσG (C := 4 * (frameVolume f univ).toNNReal) fun r hr => ?_
  have h1 : {x | σ x ≤ r} ⊆ τ ⁻¹' Icc (-(r + 1)) (r + 1) := fun x (hx : σ x ≤ r) => by
    refine ⟨?_, ?_⟩ <;> by_contra! h1
    · have h2 := hσt.right x (by linarith [r.coe_nonneg])
      linarith
    · have h2 := hσt.left x (by linarith [r.coe_nonneg])
      linarith
  refine (measure_mono h1).trans ((h.frameVolume_preimage hf he
    h.contMDiff_time.continuous.measurable measurableSet_Icc (subset_univ _)).trans_le ?_)
  rw [Real.volume_Icc]
  push_cast
  rw [ENNReal.coe_toNNReal (measure_ne_top _ _), mul_right_comm]
  refine mul_le_mul_left ((ENNReal.ofReal_le_iff_le_toReal (by finiteness)).2 ?_) _
  have hr' : (1 : ℝ) ≤ r := hr
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.coe_toReal]
  linarith

/-- **Connections which are close to a model at both ends have a gap**, if the model has no parallel
functions on the slices. -/
theorem IsTimeUnion.exists_hasGap [Finite G] [T2Space N] [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I M] [Nonempty N]
    [PreconnectedSpace (MulAction.orbitRel.Quotient G M)]
    (hσt : IsTimeUnion (fun x => τ x - 1) (fun x => -τ x - 1) σ)
    (h : IsProductPart G f e univ τ R j) (h' : IsProductPart G f' e univ (fun x => -τ x) R' j')
    (hf : IsLocalFrameOn J E' ∞ f univ) (hf' : IsLocalFrameOn J E' ∞ f' univ)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q) (ht'' : IsTwist f' q)
    (hσ : IsExhaustion e σ) (hσG : ∀ (g : G) x, σ (g • x) = σ x) {X : Fin 4 → M → ℍ[ℝ]}
    {x x' : Fin 3 → N → ℍ[ℝ]} (hx : IsConnection J q x) (hx' : IsConnection J q x')
    (h0 : ∀ g, IsTwistedTest J q g → (∀ i y, covDeriv f x g i y = 0) → g = 0)
    (h0' : ∀ g, IsTwistedTest J q g → (∀ i y, covDeriv f' x' g i y = 0) → g = 0)
    (hX : ∀ᶠ t in atTop, IsConstantAt R j X x t) (hX' : ∀ᶠ t in atTop, IsConstantAt R' j' X x' t) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t : ℝ, ∃ C : ℝ≥0, ∀ A : Fin 4 → M → ℍ[ℝ], IsConnection I q A →
      IsQuiet he q σ {X} A t δ → HasGap (I := I) e q A C := by
  obtain ⟨j₁, h₁, hj₁⟩ := h.exists_mono (isOpen_Ioi (a := (0 : ℝ))) (subset_univ _)
  obtain ⟨j₂, h₂, hj₂⟩ := h'.exists_mono (isOpen_Ioi (a := (0 : ℝ))) (subset_univ _)
  obtain ⟨δ₁, C₁, hδ₁, H₁⟩ := h₁.isProductEnd.exists_eLpNorm_restrict_le hf he ht ht'
    h.contMDiff_time.continuous.measurable hx h0
  obtain ⟨δ₂, C₂, hδ₂, H₂⟩ := h₂.isProductEnd.exists_eLpNorm_restrict_le hf' he ht ht''
    h'.contMDiff_time.continuous.measurable hx' h0'
  rw [show ⇑j₁ = j from funext hj₁] at H₁
  rw [show ⇑j₂ = j' from funext hj₂] at H₂
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hX.and hX')
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t => ?_⟩
  obtain ⟨s, hst, hs1, hsT⟩ : ∃ s, t ≤ s ∧ 1 ≤ s ∧ T ≤ s :=
    ⟨max t (max 1 T), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨y, hy⟩ : ∃ y, s + 1 < σ y := by
    obtain ⟨y⟩ := ‹Nonempty N›
    refine ⟨j (s + 3, y), ?_⟩
    have h3 := h.height (s + 3, y) (mem_univ _)
    have h4 : τ (j (s + 3, y)) = s + 3 := h3
    rw [hσt.left _ (by rw [h4]; linarith), h4]
    linarith
  obtain ⟨D, hD⟩ := hσ.exists_hasGap hσG he ht ⟨y, hy⟩
  refine ⟨D * (1 + (C₁ + C₂)), fun A hA hq => hD A _ hA fun φ hφ => ?_⟩
  obtain ⟨_, rfl, w, hw, hw1, -⟩ := (hq.mono hst).exists_near
  have h3 : ∀ z, s + 1 < τ z → s < σ z := fun z hz => by
    rw [hσt.left z (by linarith)]
    linarith
  have h4 : ∀ z, s + 1 < -τ z → s < σ z := fun z hz => by
    rw [hσt.right z (by linarith)]
    linarith
  have h5 := H₁ A _ w φ (s + 1) (by linarith) hA (fun i r y hr => ((hT r (by linarith)).1 y).2 i) hw
    (fun z hz => ⟨(hw1 z (h3 z hz)).1, (hw1 z (h3 z hz)).2.1, (hw1 z (h3 z hz)).2.2.trans
      (NNReal.coe_le_coe.2 (min_le_left _ _))⟩) hφ.contMDiff hφ.re_eq_zero hφ.isTwisted
  have h6 := H₂ A _ w φ (s + 1) (by linarith) hA (fun i r y hr => ((hT r (by linarith)).2 y).2 i) hw
    (fun z hz => ⟨(hw1 z (h4 z hz)).1, (hw1 z (h4 z hz)).2.1, (hw1 z (h4 z hz)).2.2.trans
      (NNReal.coe_le_coe.2 (min_le_right _ _))⟩) hφ.contMDiff hφ.re_eq_zero hφ.isTwisted
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono
    (s' := {x | s + 1 < τ x} ∪ {x | s + 1 < -τ x}) (fun x (hx : s < σ x) => ?_) le_rfl)).trans
      ((eLpNorm_restrict_union_le one_le_two ENNReal.ofNat_ne_top _ _ _).trans ?_)
  · refine (hσt.pos_or_pos x (by linarith)).imp (fun h7 => ?_) fun h7 => ?_
    · have h8 := hσt.left x h7
      show s + 1 < τ x
      linarith
    · have h8 := hσt.right x h7
      show s + 1 < -τ x
      linarith
  · rw [ENNReal.coe_add, add_mul]
    exact add_le_add (h5.trans (mul_le_mul' le_rfl (eLpNorm_mono_measure _
      Measure.restrict_le_self))) (h6.trans (mul_le_mul' le_rfl (eLpNorm_mono_measure _
        Measure.restrict_le_self)))

end FurtherProofs.PropertyP
