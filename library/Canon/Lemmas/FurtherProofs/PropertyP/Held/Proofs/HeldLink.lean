/-
Solutions with held ends for small multiples of a perturbation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.EndError
import Canon.Lemmas.FurtherProofs.PropertyP.Held.EndIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Held.ProductEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HeldGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HeldSequence
import Canon.Lemmas.FurtherProofs.PropertyP.Held.SmallMultiples
import Canon.Lemmas.FurtherProofs.PropertyP.Held.TwoEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Number.KaehlerExistence

/-!
# Solutions with held ends for small multiples of a perturbation

On the product of the line with a closed three-manifold let both ends be held by the perturbation
`P`.  For small `κ` the solutions for the perturbation `κ • P` with conditions at points correspond
to those without a perturbation.  Their relative signs are those of the linearised problems without
perturbation and with a weight on the ends.

## Main results

* `FurtherProofs.PropertyP.IsHeldEnd.eventually_isSmallAt`: small multiples are small.
* `FurtherProofs.PropertyP.IsHeldEnd.exists_hasGap`: solutions without perturbation have a gap.
* `FurtherProofs.PropertyP.IsHeldEnd.eventually_exists_isSignedList`: the solutions for `κ • P`.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o o' : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {f' : OrientedFrame o'} [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [Fintype G] [MulAction G N] {q : G → ℍ[ℝ]}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ} {τ σ : M → ℝ}
  {R R' : N → Matrix (Fin 4) (Fin 4) ℝ} {j j' : OpenPartialHomeomorph (ℝ × N) M}
  {P : Perturbation (I := I) e q} {S : SliceTerm f.isFrame q} {S' : SliceTerm f'.isFrame q}
  {ρ ρ' : ℝ → ℝ} {A₀ : Fin 4 → M → ℍ[ℝ]} {γ γ' : Form N} {c d : ℝ}

omit [T2Space N] [Fintype G] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The perturbation vanishes at the connection with which the end is held. -/
theorem IsHeldEnd.exists_toFun_eq_zero (hE : IsHeldEnd P R j S ρ A₀ γ c)
    (h : IsProductPart G f.toFun e univ τ R j) (hA₀ : IsConnection I q A₀) :
    ∃ T, ∀ i x, T < τ x → P.toFun A₀ i x = 0 := by
  obtain ⟨δ, hδ⟩ := hE.exists_isPeak
  obtain ⟨T, hT⟩ := eventually_atTop.1 hE.eventually_isConstantAt
  refine ⟨max T (-c), fun i x hx => ?_⟩
  obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
  have h1 : sliceForm R j A₀ (τ x) = γ := funext fun i => funext fun y =>
    (hT _ ((le_max_left _ _).trans hx.le) y).2 i
  refine congrFun (eq_zero_of_sum_selfDualTurn (h.turn_mem y) (w := fun i => P.toFun A₀ i x)
    fun i => ?_) i
  have h2 := hE.toFun_eq i y hA₀ ((le_max_right T (-c)).trans hx.le)
  rwa [hy, h1, hδ.toFun_eq_zero hE.isConnection, Pi.zero_apply, Pi.zero_apply, smul_zero] at h2

/-- **Small multiples of the perturbation are small** at connections which are exponentially close
to the one with which the ends are held. -/
theorem IsHeldEnd.eventually_isSmallAt [Nonempty N] (h : IsProductPart G f.toFun e univ τ R j)
    (hE : IsHeldEnd P R j S ρ A₀ γ c) (h' : IsProductPart G f'.toFun e univ (fun x => -τ x) R' j')
    (hE' : IsHeldEnd P R' j' S' ρ' A₀ γ' c) (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
    (ht'' : IsTwist f'.toFun q) (hA₀ : IsConnection I q A₀) (hc1 : 1 < c)
    (hP : P.IsEndTerm S (fun x => τ x - 1) R (fun p => j (p.1 + 1, p.2)) fun t => ρ (t + 1))
    (hP' : P.IsEndTerm S' (fun x => -τ x - 1) R' (fun p => j' (p.1 + 1, p.2)) fun t => ρ' (t + 1))
    (hP0 : P.support ⊆ {x | 0 < τ x - 1} ∪ {x | 0 < -τ x - 1})
    (hS : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht' f.isFrame) (connectionTerm ht' f.isFrame hE.isConnection +
        S.operator hE.isConnection)))
    (hS' : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f'.isFrame)
      (sliceOperator ht'' f'.isFrame) (connectionTerm ht'' f'.isFrame hE'.isConnection +
        S'.operator hE'.isConnection)))
    {K₀ : ℝ≥0} (hK₀ : IsEmbedded he q K₀)
    (hdense : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hσ : IsExhaustion e σ)
    (hσT : HasTranslations e σ) (hσt : IsTimeUnion (fun x => τ x - 1) (fun x => -τ x - 1) σ)
    (hσG : ∀ (g : G) (x : M), σ (g • x) = σ x) {m δ : ℝ} (hδ : 0 < δ) (hδm : δ < m)
    (hgap : ∀ s ∈ Ioc 0 δ, Function.Injective (perturbed (twistedValue (twistForm q)
      imaginaryForms f.isFrame) (sliceOperator ht' f.isFrame)
        (connectionTerm ht' f.isFrame hE.isConnection + -s • ContinuousLinearMap.id ℝ _)))
    (hgap' : ∀ s ∈ Ioc 0 δ, Function.Injective (perturbed (twistedValue (twistForm q)
      imaginaryForms f'.isFrame) (sliceOperator ht'' f'.isFrame)
        (connectionTerm ht'' f'.isFrame hE'.isConnection + -s • ContinuousLinearMap.id ℝ _)))
    {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hAm : ∃ D : ℝ, ∀ z, ‖toForm (A - A₀) z‖ ≤ D * Real.exp (-(m * |τ z|))) {r : ℝ≥0}
    (hr : 0 < r) : ∀ᶠ κ : ℝ in 𝓝[>] 0,
      (κ • P).IsSmallAt δ ht hA hm hK₀ hdense hσ hσG (2 * P.majorant.bound) r := by
  obtain ⟨D, hD⟩ := hAm
  have hτ := h.contMDiff_time.continuous
  obtain ⟨N₀, hN₀⟩ := hσT.exists_structureFunction_le he (hσ.isCompact_le 1)
  -- the ends
  obtain ⟨j₁, h₁, hj₁⟩ := h.exists_isProductEnd 1
  obtain ⟨j₂, h₂, hj₂⟩ := h'.exists_isProductEnd 1
  rw [← hj₁] at hP
  rw [← hj₂] at hP'
  have hc₁ : Continuous fun x => τ x - 1 := hτ.sub continuous_const
  have hc₂ : Continuous fun x => -τ x - 1 := hτ.neg.sub continuous_const
  obtain ⟨δ₁, hδ₁⟩ := hE.exists_isPeak
  obtain ⟨δ₂, hδ₂⟩ := hE'.exists_isPeak
  have hrise : ∀ {ρ : ℝ → ℝ}, IsRise ρ → ∃ T, ∀ t, T < t → ρ (t + 1) = 1 := fun hρ => by
    obtain ⟨T, hT⟩ := eventually_atTop.1 hρ.eventually_eq_one
    exact ⟨T, fun t ht => hT _ (by linarith)⟩
  obtain ⟨κ₀, hκ₀, hind⟩ := hσt.exists_forall_index_eq h₁ h₂ ht ht' ht'' hσ hσG hc₁ hc₂
    (fun g x => by rw [h.time_smul_line]) (fun g x => by rw [h.time_smul_line]) hK₀ hdense hN₀
    (hrise hE.isRise) (hrise hE'.isRise) hE.isConnection hE'.isConnection hδ₁ hδ₂ hS hS' hδ hgap
    hgap'
  have hterm : P.IsTermOver σ := hσt.isTermOver h₁ h₂ he hc₁ hc₂ hP hP' hP0 (sub_pos.2 hc1)
    (fun t ht => hE.eq_zero (by linarith)) fun t ht => hE'.eq_zero (by linarith)
  -- the values of the perturbation
  have hPA : MemLp (fun y => Real.exp (δ * σ y) • selfDualForm (P.toFun A) y) 2
      (frameVolume e) := by
    obtain ⟨T₁, hT₁⟩ := hE.exists_toFun_eq_zero h hA₀
    obtain ⟨T₂, hT₂⟩ := hE'.exists_toFun_eq_zero h' hA₀
    refine hterm.exists_isLocalOver.choose_spec.memLp_exp_smul he hσ hδ.le hA₀ hA
      ⟨max 1 (max T₁ T₂), fun i z hz => ?_⟩ (K := Real.nnabs D) (fun z => (hD z).trans ?_) ?_
    · have h1 := (le_max_right 1 (max T₁ T₂)).trans_lt hz
      rcases hσt.pos_or_pos z ((le_max_left _ _).trans_lt hz) with h2 | h2
      · exact hT₁ i z (by linarith [hσt.left z h2, le_max_left T₁ T₂])
      · exact hT₂ i z (by linarith [hσt.right z h2, le_max_right T₁ T₂])
    · exact (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg D) (Real.exp_le_one_iff.2 (by
          have := mul_nonneg (hδ.trans hδm).le (abs_nonneg (τ z))
          linarith)))
    · exact h.memLp_exp_smul f.isFrame he hσt hσ.contMDiff.continuous hδ.le hδm two_ne_zero
        ENNReal.ofNat_ne_top (hA.continuous_toForm_sub hA₀).aestronglyMeasurable hD
  refine hterm.eventually_isSmallAt ht hK₀ hdense hσ hσG hA hm hPA ?_ hr
  filter_upwards [Ioc_mem_nhdsGT hκ₀] with κ hκ
  exact hind κ hκ P hP hP' A hA hm (h.hasFormLimit h₁ hj₁ hE.eventually_isConstantAt
    (hδ.trans hδm) hD) (h'.hasFormLimit h₂ hj₂ hE'.eventually_isConstantAt (hδ.trans hδm)
      fun z => by rw [abs_neg]; exact hD z)

variable [ConnectedSpace N] (h : IsProductPart G f.toFun e univ τ R j)
  (hE : IsHeldEnd P R j S ρ A₀ γ c) (h' : IsProductPart G f'.toFun e univ (fun x => -τ x) R' j')
  (hE' : IsHeldEnd P R' j' S' ρ' A₀ γ' c) (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
  (ht'' : IsTwist f'.toFun q) (hd : 0 < d) (hl : HasFlatLevels f q d) (hl' : HasFlatLevels f' q d)
  (hc : HasCommutingHarmonicForms f q) (hc' : HasCommutingHarmonicForms f' q)
  (hγ : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f.toFun γ g i y = 0) → g = 0)
  (hγ' : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f'.toFun γ' g i y = 0) → g = 0)
  (hA₀ : IsConnection I q A₀)
include h hE h' hE' ht ht' ht'' hd hl hl' hc hc' hγ hγ' hA₀

/-- **Solutions without perturbation have a gap.** -/
theorem IsHeldEnd.exists_hasGap {A : Fin 4 → M → ℍ[ℝ]}
    (hA : A ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀) :
    ∃ C, HasGap (I := I) e q A C := by
  have hτ := h.contMDiff_time.continuous
  obtain ⟨σ, hσ, -, hσt, hσG⟩ := h.exists_isExhaustion_hasTranslations he
  have : PreconnectedSpace (MulAction.orbitRel.Quotient G M) :=
    have := h.preconnectedSpace
    Quotient.mk_surjective.denseRange.preconnectedSpace continuous_quotient_mk'
  obtain ⟨δ, hδ, H⟩ := hσt.exists_hasGap h h' f.isFrame f'.isFrame he ht ht' ht'' hσ hσG
    hE.isConnection hE'.isConnection hγ hγ' hE.eventually_isConstantAt hE'.eventually_isConstantAt
  have hA' : ∀ _ : Unit, A ∈ solutionsNear he ((0 : ℝ) • P) A₀ := fun _ =>
    ⟨hA.1.congr (zero_smul ℝ (P.toFun A)), hA.2⟩
  have hsmall := fun θ (hθ : 0 < θ) => (h.exists_integral_timeEnergy_le he ht ht' hA.1.isConnection
    hA.1.integrable (-c) hθ)
  have hsmall' := fun θ (hθ : 0 < θ) => (h'.exists_integral_timeEnergy_le he ht ht''
    hA.1.isConnection hA.1.integrable (-c) hθ)
  obtain ⟨t₁, h1⟩ := hE.exists_isQuiet (l := pure ()) h ht ht' hd hl hc hA₀ (fun _ => le_rfl)
    tendsto_const_nhds hA' (fun θ hθ => (hsmall θ hθ).imp fun T hT => ⟨hT.1, .of_forall fun _ =>
      hT.2⟩) (half_pos hδ)
  obtain ⟨t₂, h2⟩ := hE'.exists_isQuiet (l := pure ()) h' ht ht'' hd hl' hc' hA₀ (fun _ => le_rfl)
    tendsto_const_nhds hA' (fun θ hθ => (hsmall' θ hθ).imp fun T hT => ⟨hT.1, .of_forall fun _ =>
      hT.2⟩) (half_pos hδ)
  rw [eventually_pure] at h1 h2
  have h3 := hσt.isQuiet_singleton (hτ.sub continuous_const) (hτ.neg.sub continuous_const)
    hσ.contMDiff.continuous (fun g x => by rw [h.time_smul_line]) (le_max_left 1 (max t₁ t₂))
    (h1.of_lt fun x hx => by linarith [(le_max_left t₁ t₂).trans (le_max_right 1 _)])
    (h2.of_lt fun x hx => by linarith [(le_max_right t₁ t₂).trans (le_max_right 1 _)])
  rw [add_halves] at h3
  exact (H _).imp fun C hC => hC A hA.1.isConnection h3

variable {ι K Φ α : Type*} [Fintype ι] [Fintype K] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  [FiniteDimensional ℂ Φ] {C : Insertions e G ι K Φ} [Finite α] {A : α → Fin 4 → M → ℍ[ℝ]}
  {x : α → ι → M} {l : α → TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
  {m δ : ℝ}

/-- **Solutions with held ends** and with conditions at points: for small multiples of the
perturbation they correspond to those without perturbation, with the signs of the linearised
problems with a weight. -/
theorem IsHeldEnd.eventually_exists_isSignedList (hA₀b : ∃ b : ℝ, ∀ i x, ‖A₀ i x‖ ≤ b)
    (hi : Integrable (energyDensity he A₀) (frameVolume e)) (hcd : charge he A₀ ≤ d)
    (hcG : charge he A₀ < Nat.card G) (hC : C.IsAdmissible P)
    (hL : ∀ i, IsCompact {x | x ∈ C.domain i ∧ C.place i x = 0})
    (hR : ∀ i, ∀ x ∈ C.region i, |τ x| < c - 3)
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (hno : ∀ X, IsConnection I q X → ((∀ t, IsConstantAt R j X γ t) ∨
      ∀ t, IsConstantAt R' j' X γ' t) → ∀ x, (∀ i, x i ∈ C.domain i) → C.value q X x ≠ 0)
    (hc1 : 1 < c)
    (hP : P.IsEndTerm S (fun x => τ x - 1) R (fun p => j (p.1 + 1, p.2)) fun t => ρ (t + 1))
    (hP' : P.IsEndTerm S' (fun x => -τ x - 1) R' (fun p => j' (p.1 + 1, p.2)) fun t => ρ' (t + 1))
    (hP0 : P.support ⊆ {x | 0 < τ x - 1} ∪ {x | 0 < -τ x - 1})
    (hS : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht' f.isFrame) (connectionTerm ht' f.isFrame hE.isConnection +
        S.operator hE.isConnection)))
    (hS' : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f'.isFrame)
      (sliceOperator ht'' f'.isFrame) (connectionTerm ht'' f'.isFrame hE'.isConnection +
        S'.operator hE'.isConnection)))
    (hσ : IsExhaustion e σ) (hσT : HasTranslations e σ)
    (hσt : IsTimeUnion (fun x => τ x - 1) (fun x => -τ x - 1) σ)
    (hσG : ∀ (g : G) (x : M), σ (g • x) = σ x) (hδ : 0 < δ) (hδm : δ < m)
    (hgap : ∀ s ∈ Ioc 0 δ, Function.Injective (perturbed (twistedValue (twistForm q)
      imaginaryForms f.isFrame) (sliceOperator ht' f.isFrame)
        (connectionTerm ht' f.isFrame hE.isConnection + -s • ContinuousLinearMap.id ℝ _)))
    (hgap' : ∀ s ∈ Ioc 0 δ, Function.Injective (perturbed (twistedValue (twistForm q)
      imaginaryForms f'.isFrame) (sliceOperator ht'' f'.isFrame)
        (connectionTerm ht'' f'.isFrame hE'.isConnection + -s • ContinuousLinearMap.id ℝ _)))
    {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) (hA : ∀ k, IsConnection I q (A k))
    (hm : ∀ k, MemLp (deformationPotential he (A k)) ∞ (frameVolume e))
    (hAm : ∀ k, ∃ D : ℝ, ∀ z, ‖toForm (A k - A₀) z‖ ≤ D * Real.exp (-(m * |τ z|)))
    (hAx : ∀ k, (A k, x k) ∈ insertionsNear he (0 : Perturbation (I := I) e q) C A₀)
    (hne : ∀ k j, IsGaugeEquivalent e q (A k) (A j) → x k = x j → k = j)
    (hall : ∀ w ∈ insertionsNear he (0 : Perturbation (I := I) e q) C A₀,
      ∃ k, IsGaugeEquivalent e q w.1 (A k) ∧ w.2 = x k)
    (hlin : ∀ k, IsInsertionLinearization 0 C (A k) (x k) (deformationOperator ht (hA k) (hm k))
      (l k))
    (hT : ∀ k, (weightedProblem (l k) (C.derivPoints q (A k) (x k)) ht (hA k) (hm k) hσ hσG
      hδ.le).IsInvertible) :
    ∀ᶠ κ : ℝ in 𝓝[>] 0, ∃ (B : α → Fin 4 → M → ℍ[ℝ]) (y : α → ι → M),
      IsSignedList he (κ • P) C A₀ B y fun k =>
        weightedSign (l k) (C.derivPoints q (A k) (x k)) ht (hA k) (hm k) hσ hσG hδ.le hs := by
  have h4 : Module.finrank ℝ E₄ = 4 := finrank_euclideanSpace_fin
  obtain ⟨S₀, hS₀⟩ := hσT.exists_isSobolevPiece_univ he h4 hσ
  have hK₀ := hσ.isEmbedded he hS₀ q
  have hdense : DenseRange (smoothJet (twistForm q) imaginaryForms he) :=
    denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection hσ
  obtain ⟨χ, hχ⟩ := h.exists_isSlowCutoff f.isFrame he hσ hσG hσt
  obtain ⟨r, hr, H⟩ := exists_isSignedList_smul ht hK₀ hdense hσ hσG hA hm hδ.le h4 hs hσT hS₀ hχ
    hA₀b hC hrun hAx hne (fun k => hE.exists_hasGap h h' hE' ht ht' ht'' hd hl hl' hc hc' hγ hγ' hA₀
      (hAx k).1) hlin hT fun k _ => hE.eventually_isSmallAt h h' hE' ht ht' ht'' hA₀ hc1 hP hP' hP0
        hS hS' hK₀ hdense hσ hσT hσt hσG hδ hδm hgap hgap' (hA k) (hm k) (hAm k)
  obtain ⟨κ₁, hκ₁, hnear⟩ := hE.exists_forall_near h h' hE' ht ht' ht'' hd hl hl' hc hc' hγ hγ' hA₀
    hA₀b hi hcd hcG hC.zero hL hR hno hall hr
  filter_upwards [H, Ioc_mem_nhdsGT hκ₁] with κ hκ hκ'
  exact hκ (hnear κ ⟨hκ'.1.le, hκ'.2⟩)

end FurtherProofs.PropertyP
