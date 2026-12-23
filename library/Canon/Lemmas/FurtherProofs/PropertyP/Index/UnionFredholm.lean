/-
The Fredholm property with two sets of ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.UnionEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SmallFarOut
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Layered
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.TwistedFarChange

/-!
# The Fredholm property with two sets of ends

An operator on a manifold with two disjoint sets of ends is bounded below far out if it is so on
each of them.

## Main results

* `FurtherProofs.PropertyP.IsTimeUnion.isLayeredAbove`: operators which commute with functions of
  the time.
* `FurtherProofs.PropertyP.IsTimeUnion.isCoerciveFarOut`: the lower bound.
* `FurtherProofs.PropertyP.IsTimeUnion.isFredholm_twistedOperator`: the Fredholm property.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Quaternion
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP.IsTimeUnion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {τ₁ τ₂ τ : M → ℝ} {ψ : ℝ → ℝ} (h : IsTimeUnion τ₁ τ₂ τ)
include h

omit [TopologicalSpace M] in
/-- Functions of the time on both sets of ends. -/
theorem apply_eq_add (h0 : ∀ t ≤ 1, ψ t = 0) (x : M) : ψ (τ x) = ψ (τ₁ x) + ψ (τ₂ x) := by
  rcases lt_or_ge 0 (τ₁ x) with h1 | h1
  · rw [h.left x h1, h0 (τ₂ x) ((h.disjoint x h1).trans zero_le_one), add_zero]
  rw [h0 (τ₁ x) (h1.trans zero_le_one), zero_add]
  rcases lt_or_ge 0 (τ₂ x) with h2 | h2
  · rw [h.right x h2]
  · rw [h0 (τ₂ x) (h2.trans zero_le_one), h0 (τ x) (not_lt.1 fun hx =>
      (h.pos_or_pos x hx).elim h1.not_gt h2.not_gt)]

/-- Near each point a function of the time on one set is that of the time on both or zero. -/
private theorem eventuallyEq (hc : Continuous τ₁) (h0 : ∀ t ≤ 1, ψ t = 0) (x : M) :
    (fun x => ψ (τ₁ x)) =ᶠ[𝓝 x] (fun x => ψ (τ x)) ∨ (fun x => ψ (τ₁ x)) =ᶠ[𝓝 x] fun _ => 0 := by
  rcases lt_or_ge 0 (τ₁ x) with h1 | h1
  · refine Or.inl ?_
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h1] with y hy
    rw [h.left y hy]
  · refine Or.inr ?_
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds (h1.trans_lt one_pos)] with y hy
      using h0 _ (le_of_lt hy)

/-- Cut-offs by functions of the time on one set of ends. -/
theorem isBoundedCutoff (hc : Continuous τ₁) (hψ : IsBoundedCutoff e fun x => ψ (τ x))
    (h0 : ∀ t ≤ 1, ψ t = 0) : IsBoundedCutoff e fun x => ψ (τ₁ x) := by
  obtain ⟨C, hC⟩ := hψ.exists_bound
  refine ⟨fun x => ?_, max C 0, fun x => ?_⟩
  · rcases h.eventuallyEq hc h0 x with h1 | h1
    · exact (hψ.contMDiff x).congr_of_eventuallyEq h1
    · exact contMDiffAt_const.congr_of_eventuallyEq h1
  · rcases h.eventuallyEq hc h0 x with h1 | h1
    · refine ⟨(congrArg abs h1.eq_of_nhds).trans_le ((hC x).1.trans (le_max_left _ _)), fun i => ?_⟩
      have h2 : frameDeriv e i (fun x => ψ (τ₁ x)) x = frameDeriv e i (fun x => ψ (τ x)) x := by
        unfold frameDeriv
        rw [h1.mfderiv_eq]
        rfl
      rw [h2]
      exact ((hC x).2 i).trans (le_max_left _ _)
    · refine ⟨(congrArg abs h1.eq_of_nhds).trans_le (abs_zero.trans_le (le_max_right _ _)),
        fun i => ?_⟩
      have h2 : frameDeriv e i (fun x => ψ (τ₁ x)) x = 0 := by
        unfold frameDeriv
        rw [h1.mfderiv_eq, mfderiv_const]
        rfl
      rw [h2, abs_zero]
      exact le_max_right _ _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W}
  {b : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)}

/-- Products with functions of the time. -/
theorem lpSmul_eq_add (h0 : ∀ t ≤ 1, ψ t = 0) (hψ : IsBoundedCutoff e fun x => ψ (τ x))
    (hψ₁ : IsBoundedCutoff e fun x => ψ (τ₁ x)) (hψ₂ : IsBoundedCutoff e fun x => ψ (τ₂ x))
    (g : Lp V 2 (frameVolume e)) : lpSmul V hψ g = lpSmul V hψ₁ g + lpSmul V hψ₂ g := Lp.ext (by
  filter_upwards [coeFn_lpSmul hψ g, coeFn_lpSmul hψ₁ g, coeFn_lpSmul hψ₂ g,
    Lp.coeFn_add (lpSmul V hψ₁ g) (lpSmul V hψ₂ g)] with x a1 a2 a3 a4
  rw [a1, a4, Pi.add_apply, a2, a3, ← add_smul, h.apply_eq_add h0])

variable (hc₁ : Continuous τ₁) (hc₂ : Continuous τ₂) (hG₁ : ∀ (g : G) (x : M), τ₁ (g • x) = τ₁ x)
  (hG₂ : ∀ (g : G) (x : M), τ₂ (g • x) = τ₂ x)
include hc₁ hc₂ hG₁ hG₂

/-- **Operators which commute with functions of the time** on each of two sets of ends. -/
theorem isLayeredAbove (h₁ : IsLayeredAbove 1 τ₁ b) (h₂ : IsLayeredAbove 1 τ₂ b) :
    IsLayeredAbove 1 τ b := fun ψ hψ h0 f f' hf => by
  have hψ₁ := h.isBoundedCutoff hc₁ hψ h0
  have hψ₂ := h.symm.isBoundedCutoff hc₂ hψ h0
  set m₁ : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp r V₀ 2 (frameVolume e) :=
    twistedSmul hψ₁ fun g x => by rw [hG₁]
  set m₂ : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp r V₀ 2 (frameVolume e) :=
    twistedSmul hψ₂ fun g x => by rw [hG₂]
  have h3 : f' = m₁ f + m₂ f := Subtype.ext (hf.trans (h.lpSmul_eq_add h0 hψ hψ₁ hψ₂ f.1))
  rw [h3, map_add, h.lpSmul_eq_add h0 hψ hψ₁ hψ₂, ← h₁ ψ hψ₁ h0 f (m₁ f) rfl,
    ← h₂ ψ hψ₂ h0 f (m₂ f) rfl]
  rfl

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Fintype G] [DecidableEq ι]
  {q : G → ℍ[ℝ]} {γ : ι → V →L[ℝ] W} {he : IsLocalFrameOn I E ∞ e univ}

omit hc₂ hG₂ in
/-- **The part of a jet on one set of ends.** -/
private theorem exists_part (hτ : IsExhaustion e τ) (ht : IsTwist e q)
    (hs : IsTwistedSymbol γ r V₀ s W₀) (h₁ : IsLayeredAbove 1 τ₁ b)
    (hcoer : IsCoerciveFarOut τ₁ (twistedOperator ht hs he b)) :
    ∃ R C : ℝ, ∀ J : TwistedJets r V₀ he, J.1 ∈ supportedJets V he {x | R ≤ τ x} →
      ‖lpSmul V (h.isBoundedCutoff (ψ := fun t => 1 - stepCutoff 1 t) hc₁
        (hτ.isBoundedCutoff_one_sub_step 1) fun t ht => by rw [stepCutoff_eq_one ht, sub_self])
          (jetValue he V J.1)‖ ≤ C * ‖twistedOperator ht hs he b J‖ := by
  have h0 : ∀ t ≤ (1 : ℝ), 1 - stepCutoff 1 t = 0 := fun t ht => by
    rw [stepCutoff_eq_one ht, sub_self]
  have hψ := h.isBoundedCutoff (ψ := fun t => 1 - stepCutoff 1 t) hc₁
    (hτ.isBoundedCutoff_one_sub_step 1) h0
  obtain ⟨R, C, hC⟩ := hcoer
  refine ⟨max R 3, |C|, fun J hJ => ?_⟩
  have hψG : ∀ (g : G) (x : M), 1 - stepCutoff 1 (τ₁ (g • x)) = 1 - stepCutoff 1 (τ₁ x) :=
    fun g x => by rw [hG₁]
  -- on the support of the jet the cut-off is locally constant
  have hloc : ∀ x, max R 3 ≤ τ x → ∀ i, frameDeriv e i (fun x => 1 - stepCutoff 1 (τ₁ x)) x = 0 :=
      fun x hx i => by
    have h5 : (fun x => 1 - stepCutoff 1 (τ₁ x)) =ᶠ[𝓝 x] fun _ => 1 - stepCutoff 1 (τ₁ x) := by
      rcases lt_or_ge 0 (τ₁ x) with h5 | h5
      · have h6 : 2 < τ₁ x := by linarith [h.left x h5, le_max_right R 3]
        filter_upwards [(isOpen_lt continuous_const hc₁).mem_nhds h6] with y hy
        rw [stepCutoff_eq_zero (by linarith), stepCutoff_eq_zero (by linarith [mem_ofPred.1 hy])]
      · filter_upwards [(isOpen_lt hc₁ continuous_const).mem_nhds (h5.trans_lt one_pos)] with y hy
        rw [stepCutoff_eq_one (le_of_lt hy), stepCutoff_eq_one (h5.trans zero_le_one)]
    rw [frameDeriv, h5.mfderiv_eq, mfderiv_const]
    rfl
  have hsymb : twistedSymbol ht hs he hψ hψG (twistedValue r V₀ he J) = 0 := by
    refine Subtype.ext (Lp.ext ?_)
    have h1 : (twistedSymbol ht hs he hψ hψG (twistedValue r V₀ he J)).1 =ᵐ[frameVolume e]
        fun x => symbolAt e γ (fun x => 1 - stepCutoff 1 (τ₁ x)) x (jetValue he V J.1 x) :=
      coeFn_fieldMulL (memLp_top_symbolAt he hψ γ) (jetValue he V J.1)
    filter_upwards [h1, coeFn_jetValue he J.1, mem_supportedJets.1 hJ,
      Lp.coeFn_zero W 2 (frameVolume e)] with x h1 h2 h3 h4
    refine h1.trans (Eq.trans ?_ h4.symm)
    by_cases hx : max R 3 ≤ τ x
    · rw [symbolAt, Finset.sum_eq_zero fun i _ => by rw [hloc x hx, zero_smul]]
      rfl
    · rw [h2, h3 hx]
      exact map_zero _
  have hJ' : (twistedJetSmul ht hs.source he hψ hψG J).1 ∈ supportedJets V he {x | R ≤ τ₁ x} := by
    refine mem_supportedJets.2 ?_
    filter_upwards [coeFn_jetSmul he hψ J.1, mem_supportedJets.1 hJ] with x h1 h2 hx
    refine h1.trans ?_
    by_cases hx' : max R 3 ≤ τ x
    · have h3 : τ₁ x ≤ 0 := not_lt.1 fun h3 => hx (((le_max_left R 3).trans hx').trans_eq
        (h.left x h3))
      simp only [hloc x hx', h0 _ (h3.trans zero_le_one), zero_smul, add_zero]
      rfl
    · rw [h2 hx']
      exact Prod.ext (smul_zero _) (funext fun i => by simp)
  have h1 := hC _ hJ'
  rw [twistedOperator_twistedJetSmul ht hs hψ hψG (Subtype.ext (h₁ _ hψ h0 _ _ rfl)), hsymb,
    add_zero] at h1
  refine (congrArg norm (jetValue_jetSmul hψ J.1).symm).trans_le (h1.trans ?_)
  refine mul_le_mul (le_abs_self C) (Lp.norm_le_norm_of_ae_le ?_) (norm_nonneg _) (abs_nonneg C)
  filter_upwards [coeFn_lpSmul hψ (twistedOperator ht hs he b J).1] with x hx
  refine (congrArg norm hx).trans_le ?_
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
    linarith [stepCutoff_nonneg 1 (τ₁ x), stepCutoff_le_one 1 (τ₁ x)]

/-- **The lower bound far out** on both sets of ends. -/
theorem isCoerciveFarOut (hτ : IsExhaustion e τ) (ht : IsTwist e q)
    (hs : IsTwistedSymbol γ r V₀ s W₀) (h₁ : IsLayeredAbove 1 τ₁ b) (h₂ : IsLayeredAbove 1 τ₂ b)
    (hc₁' : IsCoerciveFarOut τ₁ (twistedOperator ht hs he b))
    (hc₂' : IsCoerciveFarOut τ₂ (twistedOperator ht hs he b)) :
    IsCoerciveFarOut τ (twistedOperator ht hs he b) := by
  have h0 : ∀ t ≤ (1 : ℝ), 1 - stepCutoff 1 t = 0 := fun t ht => by
    rw [stepCutoff_eq_one ht, sub_self]
  have hψ := hτ.isBoundedCutoff_one_sub_step 1
  obtain ⟨R, C, hC⟩ := h.exists_part hc₁ hG₁ hτ ht hs h₁ hc₁'
  obtain ⟨R', C', hC'⟩ := h.symm.exists_part hc₂ hG₂ hτ ht hs h₂ hc₂'
  refine ⟨max 2 (max R R'), C + C', fun J hJ => ?_⟩
  have h1 := hC J (supportedJets_mono (fun x hx => ((le_max_left R R').trans
    (le_max_right 2 _)).trans hx) hJ)
  have h2 := hC' J (supportedJets_mono (fun x hx => ((le_max_right R R').trans
    (le_max_right 2 _)).trans hx) hJ)
  have h3 := h.lpSmul_eq_add (ψ := fun t => 1 - stepCutoff 1 t) h0 hψ
    (h.isBoundedCutoff hc₁ hψ h0) (h.symm.isBoundedCutoff hc₂ hψ h0) (jetValue he V J.1)
  have h4 : lpSmul V hψ (jetValue he V J.1) = jetValue he V J.1 := Lp.ext (by
    filter_upwards [coeFn_lpSmul hψ (jetValue he V J.1), coeFn_jetValue he J.1,
      mem_supportedJets.1 hJ] with x h1 h2 h3
    rw [h1]
    by_cases hx : max 2 (max R R') ≤ τ x
    · rw [stepCutoff_eq_zero (by linarith [le_max_left 2 (max R R')]), sub_zero, one_smul]
    · rw [h2, h3 hx]
      exact smul_zero _)
  rw [h4] at h3
  refine (congrArg norm h3).trans_le ((norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_))
  ring

/-- **The Fredholm property** of an operator on a manifold with two sets of ends. -/
theorem isFredholm_twistedOperator {N : ℝ} (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (ht : IsTwist e q)
    (hs : IsTwistedSymbol γ r V₀ s W₀) (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (h₁ : IsLayeredAbove 1 τ₁ b) (h₂ : IsLayeredAbove 1 τ₂ b)
    (hb₁ : IsCoerciveFarOut τ₁ (twistedOperator ht hs he b))
    (hb₂ : IsCoerciveFarOut τ₂ (twistedOperator ht hs he b))
    (hb₁' : IsCoerciveFarOut τ₁ (twistedAdjoint ht hs hN b))
    (hb₂' : IsCoerciveFarOut τ₂ (twistedAdjoint ht hs hN b)) :
    IsFredholm (twistedOperator ht hs he b) := by
  have hlay := h.isLayeredAbove hc₁ hc₂ hG₁ hG₂ h₁ h₂
  have hadj : ∀ {σ : M → ℝ}, (∀ (g : G) (x : M), σ (g • x) = σ x) → IsLayeredAbove 1 σ b →
      IsLayeredAbove 1 σ (ContinuousLinearMap.adjoint b - twistedField (frameVolume e) _
        (memLp_top_divergence hN _) (isTwistedField_divergence ht hs he)) := fun hσ h1 =>
    (h1.adjoint hσ).sub (isLayeredAbove_twistedField _ _ _ _)
  exact (PropertyP.isFredholm_twistedOperator hτ hτG ht hs hN (hlay.isLayered hτG)
    (h.isCoerciveFarOut hc₁ hc₂ hG₁ hG₂ hτ ht hs h₁ h₂ hb₁ hb₂)
    (h.isCoerciveFarOut hc₁ hc₂ hG₁ hG₂ hτ ht hs.adjoint (hadj hG₁ h₁) (hadj hG₂ h₂) hb₁' hb₂')).1

end FurtherProofs.PropertyP.IsTimeUnion
