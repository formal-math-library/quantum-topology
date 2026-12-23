/-
The flow of a field of isometries which acts on a summand of the values.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.GaugeFlow

/-!
# The flow on a summand of the values

On a closed framed three-manifold let the values of the functions be pairs, and let a Clifford
system act on both components.  A field of isometries which moves the first component alone has
the flow of its part on functions with values in that component, and the flow of a pair of fields
is the sum of the flows.

## Main definitions

* `FurtherProofs.MonopoleKnot.pairLp`: two square integrable functions as one function.
* `FurtherProofs.MonopoleKnot.onLeft`: a linear map of the first component.

## Main results

* `FurtherProofs.MonopoleKnot.gaugeFlow_eq_of_summand`: the flow on a summand.
* `FurtherProofs.MonopoleKnot.gaugeFlow_pair`: the flow of a pair.
-/

open Set MeasureTheory Manifold ContinuousLinearMap
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot

open FarTopology.InstantonClosed SpectralFlow.CompactResolvent

variable {F₁ F₂ F : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

section Values

variable (W : WithLp 2 (F₁ × F₂) ≃ₗᵢ[ℝ] F)

/-- The first component as a value. -/
def inLeft : F₁ →L[ℝ] F :=
  (W.toContinuousLinearEquiv : WithLp 2 (F₁ × F₂) →L[ℝ] F) ∘L
    ((WithLp.prodContinuousLinearEquiv 2 ℝ F₁ F₂).symm : F₁ × F₂ →L[ℝ] WithLp 2 (F₁ × F₂)) ∘L
      ContinuousLinearMap.inl ℝ F₁ F₂

/-- The second component as a value. -/
def inRight : F₂ →L[ℝ] F :=
  (W.toContinuousLinearEquiv : WithLp 2 (F₁ × F₂) →L[ℝ] F) ∘L
    ((WithLp.prodContinuousLinearEquiv 2 ℝ F₁ F₂).symm : F₁ × F₂ →L[ℝ] WithLp 2 (F₁ × F₂)) ∘L
      ContinuousLinearMap.inr ℝ F₁ F₂

/-- The first component of a value. -/
def outLeft : F →L[ℝ] F₁ :=
  WithLp.fstL 2 ℝ F₁ F₂ ∘L (W.symm.toContinuousLinearEquiv : F →L[ℝ] WithLp 2 (F₁ × F₂))

/-- The second component of a value. -/
def outRight : F →L[ℝ] F₂ :=
  WithLp.sndL 2 ℝ F₁ F₂ ∘L (W.symm.toContinuousLinearEquiv : F →L[ℝ] WithLp 2 (F₁ × F₂))

/-- A linear map of the first component, as one of the values. -/
def onLeft (L : F₁ →L[ℝ] F₁) : F →L[ℝ] F :=
  inLeft W ∘L L ∘L outLeft W + inRight W ∘L outRight W

/-- A value is the sum of its parts. -/
theorem inLeft_add_inRight (v : F₁) (w : F₂) :
    inLeft W v + inRight W w = W (WithLp.toLp 2 (v, w)) := by
  simp [inLeft, inRight, ← map_add, ← WithLp.toLp_add]

/-- The first component as a pair. -/
theorem inLeft_apply (v : F₁) : inLeft W v = W (WithLp.toLp 2 (v, 0)) := by
  rw [← inLeft_add_inRight, map_zero, add_zero]

/-- The first component of a pair. -/
theorem outLeft_apply (v : F₁) (w : F₂) : outLeft W (W (WithLp.toLp 2 (v, w))) = v := by
  simp [outLeft]

/-- The second component of a pair. -/
theorem outRight_apply (v : F₁) (w : F₂) : outRight W (W (WithLp.toLp 2 (v, w))) = w := by
  simp [outRight]

/-- Every value is a pair. -/
theorem exists_eq_pair (z : F) : ∃ v w, z = W (WithLp.toLp 2 (v, w)) := by
  obtain ⟨⟨v, w⟩, rfl⟩ := W.surjective z
  exact ⟨v, w, rfl⟩

/-- Every value is the sum of its parts. -/
theorem inLeft_outLeft_add (z : F) : inLeft W (outLeft W z) + inRight W (outRight W z) = z := by
  obtain ⟨v, w, rfl⟩ := exists_eq_pair W z
  rw [outLeft_apply, outRight_apply, inLeft_add_inRight]

/-- The value of a linear map of the first component. -/
theorem onLeft_apply (L : F₁ →L[ℝ] F₁) (v : F₁) (w : F₂) :
    onLeft W L (W (WithLp.toLp 2 (v, w))) = W (WithLp.toLp 2 (L v, w)) := by
  rw [← inLeft_add_inRight W (L v)]
  simp [onLeft, outLeft_apply, outRight_apply]

variable {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)

/-- The two functions as one function with values in pairs. -/
def pairLpMap : WithLp 2 (Lp F₁ 2 μ × Lp F₂ 2 μ) →ₗ[ℝ] Lp F 2 μ where
  toFun z := (inLeft W).compLpL 2 μ (WithLp.ofLp z).1 + (inRight W).compLpL 2 μ (WithLp.ofLp z).2
  map_add' z w := by simp; abel
  map_smul' c z := by simp

/-- The pair of two functions at a point. -/
theorem coeFn_pairLpMap (z : WithLp 2 (Lp F₁ 2 μ × Lp F₂ 2 μ)) :
    pairLpMap W μ z =ᵐ[μ] fun y =>
      W (WithLp.toLp 2 ((WithLp.ofLp z).1 y, (WithLp.ofLp z).2 y)) := by
  filter_upwards [Lp.coeFn_add ((inLeft W).compLpL 2 μ (WithLp.ofLp z).1)
      ((inRight W).compLpL 2 μ (WithLp.ofLp z).2),
    coeFn_compLpL (p := 2) (inLeft W) (WithLp.ofLp z).1,
    coeFn_compLpL (p := 2) (inRight W) (WithLp.ofLp z).2] with y h1 h2 h3
  rw [← inLeft_add_inRight, ← h2, ← h3]
  exact h1

/-- Two square integrable functions with values in the components as one function. -/
def pairLp : WithLp 2 (Lp F₁ 2 μ × Lp F₂ 2 μ) ≃ₗᵢ[ℝ] Lp F 2 μ where
  toLinearEquiv := LinearEquiv.ofLinearMap (pairLpMap W μ)
    ((WithLp.linearEquiv 2 ℝ (Lp F₁ 2 μ × Lp F₂ 2 μ)).symm.toLinearMap ∘ₗ
      ((outLeft W).compLpL 2 μ).toLinearMap.prod ((outRight W).compLpL 2 μ).toLinearMap)
    (LinearMap.ext fun f => Lp.ext <| by
      filter_upwards [coeFn_pairLpMap W μ (WithLp.toLp 2
          ((outLeft W).compLpL 2 μ f, (outRight W).compLpL 2 μ f)),
        coeFn_compLpL (p := 2) (outLeft W) f, coeFn_compLpL (p := 2) (outRight W) f] with y h1 h2 h3
      refine h1.trans ?_
      rw [← inLeft_add_inRight, h2, h3]
      exact inLeft_outLeft_add W (f y))
    (LinearMap.ext fun z => (WithLp.ofLp_injective 2) (Prod.ext (Lp.ext <| by
      filter_upwards [coeFn_pairLpMap W μ z, coeFn_compLpL (p := 2) (outLeft W) (pairLpMap W μ z)]
        with y h1 h2
      exact h2.trans (by rw [h1, outLeft_apply]; rfl)) (Lp.ext <| by
      filter_upwards [coeFn_pairLpMap W μ z, coeFn_compLpL (p := 2) (outRight W) (pairLpMap W μ z)]
        with y h1 h2
      exact h2.trans (by rw [h1, outRight_apply]; rfl))))
  norm_map' z := by
    show ‖pairLpMap W μ z‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      L2.inner_def, L2.inner_def, L2.inner_def,
      ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_pairLpMap W μ z] with y hy
    rw [hy, W.inner_map_map, WithLp.prod_inner_apply]
    rfl

/-- The pair of two functions at a point. -/
theorem coeFn_pairLp (z : WithLp 2 (Lp F₁ 2 μ × Lp F₂ 2 μ)) :
    pairLp W μ z =ᵐ[μ] fun y => W (WithLp.toLp 2 ((WithLp.ofLp z).1 y, (WithLp.ofLp z).2 y)) :=
  coeFn_pairLpMap W μ z

end Values

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {e : Fin 3 → (x : M) → TangentSpace I x}
  {A : M → Matrix (Fin 3) (Fin 3) ℝ} {σ₁ : Fin 3 → F₁ →L[ℝ] F₁} {σ₂ : Fin 3 → F₂ →L[ℝ] F₂}
  {σ : Fin 3 → F →L[ℝ] F} {W : WithLp 2 (F₁ × F₂) ≃ₗᵢ[ℝ] F}
  (hW : ∀ a v w, σ a (W (WithLp.toLp 2 (v, w))) = W (WithLp.toLp 2 (σ₁ a v, σ₂ a w)))

section Pointwise

include hW

/-- A field of isometries of the first component as one of the values. -/
theorem isGaugeField_onLeft {G₁ G₁' : M → F₁ →L[ℝ] F₁} (h₁ : IsGaugeField (I := I) σ₁ G₁ G₁') :
    IsGaugeField (I := I) σ (fun x => onLeft W (G₁ x)) (fun x => onLeft W (G₁' x)) := by
  refine ⟨?_, ?_, fun x z => ?_, fun x z => ?_, fun x a z => ?_⟩
  · exact (contMDiff_const.clm_comp (h₁.smooth.clm_comp contMDiff_const)).add contMDiff_const
  · exact (contMDiff_const.clm_comp (h₁.smooth'.clm_comp contMDiff_const)).add contMDiff_const
  · obtain ⟨v, w, rfl⟩ := exists_eq_pair W z
    rw [onLeft_apply, W.norm_map, W.norm_map, WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    simp [h₁.norm_map]
  · obtain ⟨v, w, rfl⟩ := exists_eq_pair W z
    rw [onLeft_apply, onLeft_apply, h₁.apply_inv]
  · obtain ⟨v, w, rfl⟩ := exists_eq_pair W z
    rw [hW, onLeft_apply, onLeft_apply, hW, h₁.comm]

/-- The term of a field of isometries which moves the first component alone. -/
theorem gaugeTermAt_pair {G₁ G₁' : M → F₁ →L[ℝ] F₁} (h₁ : IsGaugeField (I := I) σ₁ G₁ G₁')
    {G G' : M → F →L[ℝ] F} (h : IsGaugeField (I := I) σ G G')
    (hG : ∀ x v w, G x (W (WithLp.toLp 2 (v, w))) = W (WithLp.toLp 2 (G₁ x v, w)))
    (x : M) (v : F₁) (w : F₂) :
    gaugeTermAt σ e A G G' x (W (WithLp.toLp 2 (v, w))) =
      inLeft W (gaugeTermAt σ₁ e A G₁ G₁' x v) := by
  have hinj : Function.Injective (G x) := (injective_iff_map_eq_zero _).2 fun z hz => by
    rw [← norm_eq_zero, ← h.norm_map x, hz, norm_zero]
  have hG' : ∀ v, G' x (inLeft W v) = inLeft W (G₁' x v) := fun v =>
    hinj (by rw [h.apply_inv, inLeft_apply, inLeft_apply, hG, h₁.apply_inv])
  have hσ : ∀ a v, σ a (inLeft W v) = inLeft W (σ₁ a v) := fun a v => by
    rw [inLeft_apply, inLeft_apply, hW, map_zero]
  have hd : ∀ b, frameDeriv e b G x (W (WithLp.toLp 2 (v, w))) =
      inLeft W (frameDeriv e b G₁ x v) := fun b => by
    have e₁ := frameDeriv_clm_apply e b (ContinuousLinearMap.apply ℝ F (W (WithLp.toLp 2 (v, w))))
      (h.smooth.mdifferentiableAt (x := x) (by simp))
    have e₂ := frameDeriv_clm_apply e b (inLeft W ∘L ContinuousLinearMap.apply ℝ F₁ v)
      (h₁.smooth.mdifferentiableAt (x := x) (by simp))
    have e₃ := frameDeriv_fun_add e b (f := fun y => (inLeft W ∘L ContinuousLinearMap.apply ℝ F₁ v)
      (G₁ y)) (g := fun _ => inRight W w) (((inLeft W ∘L ContinuousLinearMap.apply ℝ F₁
        v).contMDiff.comp h₁.smooth).mdifferentiableAt (x := x) (by simp)) mdifferentiableAt_const
    have hf : (fun y => ContinuousLinearMap.apply ℝ F (W (WithLp.toLp 2 (v, w))) (G y)) =
        fun y => (inLeft W ∘L ContinuousLinearMap.apply ℝ F₁ v) (G₁ y) + inRight W w :=
      funext fun y => (hG y v w).trans (inLeft_add_inRight W _ _).symm
    rw [hf, e₃, e₂, frameDeriv_fun_const, add_zero] at e₁
    exact e₁.symm
  simp only [gaugeTermAt, ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    _root_.smul_apply, hd, hσ, map_sum, map_smul, hG']

variable [IsManifold I ∞ M]

/-- The operator on a pair of smooth functions. -/
theorem diracFun_pair (he : IsLocalFrameOn I E ∞ e univ) {φ₁ : M → F₁} {φ₂ : M → F₂}
    (h₁ : ContMDiff I 𝓘(ℝ, F₁) ∞ φ₁) (h₂ : ContMDiff I 𝓘(ℝ, F₂) ∞ φ₂) (x : M) :
    diracFun he σ A (fun y => inLeft W (φ₁ y) + inRight W (φ₂ y)) x =
      W (WithLp.toLp 2 (diracFun he σ₁ A φ₁ x, diracFun he σ₂ A φ₂ x)) := by
  have hσ₁ : ∀ a v, σ a (inLeft W v) = inLeft W (σ₁ a v) := fun a v => by
    rw [inLeft_apply, inLeft_apply, hW, map_zero]
  have hσ₂ : ∀ a w, σ a (inRight W w) = inRight W (σ₂ a w) := fun a w => by
    simpa [← inLeft_add_inRight] using hW a 0 w
  have hd : ∀ i, frameDeriv e i (fun y => inLeft W (φ₁ y) + inRight W (φ₂ y)) x =
      inLeft W (frameDeriv e i φ₁ x) + inRight W (frameDeriv e i φ₂ x) := fun i => by
    rw [← frameDeriv_clm_apply e i (inLeft W) (h₁.mdifferentiableAt (by simp)),
      ← frameDeriv_clm_apply e i (inRight W) (h₂.mdifferentiableAt (by simp))]
    exact frameDeriv_fun_add e i (((inLeft W).contMDiff.comp h₁).mdifferentiableAt (by simp))
      (((inRight W).contMDiff.comp h₂).mdifferentiableAt (by simp))
  rw [← inLeft_add_inRight]
  simp only [diracFun, diracAt_apply, hd, hσ₁, hσ₂, halfDivergence, map_add, map_sum, map_smul,
    _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_add, Finset.sum_add_distrib]
  abel

end Pointwise

variable [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] [FiniteDimensional ℝ F]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  (he : IsLocalFrameOn I E ∞ e univ)

/-- The jet of zero. -/
theorem smoothJet_zero : smoothJet he (⟨fun _ => 0, contMDiff_const⟩ : SmoothFun F I M) = 0 := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [(exists_jet_of_smooth he
    (contMDiff_const : ContMDiff I 𝓘(ℝ, F) ∞ fun _ : M => (0 : F))).choose_spec.1,
    Lp.coeFn_zero (F × (Fin 3 → F)) 2 (frameVolume e)] with x h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  simp [frameDeriv_fun_const]
  rfl

include hW

/-- The operator on jets of pairs of smooth functions. -/
theorem pairLp_smoothJet (hA : IsFrameChange (I := I) A) (φ₁ : SmoothFun F₁ I M)
    (φ₂ : SmoothFun F₂ I M) (φ : SmoothFun F I M)
    (hφ : ∀ x, φ.1 x = inLeft W (φ₁.1 x) + inRight W (φ₂.1 x)) :
    pairLp W (frameVolume e) (pairOp (SeibergWitten.jetValue he F₁) (SeibergWitten.jetValue he F₂)
        (smoothJet he φ₁, smoothJet he φ₂)) = SeibergWitten.jetValue he F (smoothJet he φ) ∧
      pairLp W (frameVolume e) (pairOp (diracL he σ₁ A hA) (diracL he σ₂ A hA)
        (smoothJet he φ₁, smoothJet he φ₂)) = diracL he σ A hA (smoothJet he φ) := by
  refine ⟨Lp.ext ?_, Lp.ext ?_⟩
  · filter_upwards [coeFn_pairLp W (frameVolume e) (pairOp (SeibergWitten.jetValue he F₁)
        (SeibergWitten.jetValue he F₂) (smoothJet he φ₁, smoothJet he φ₂)),
      coeFn_smoothJet he φ₁, coeFn_smoothJet he φ₂, coeFn_smoothJet he φ] with x h1 h2 h3 h4
    rw [h1, h4, hφ, inLeft_add_inRight]
    exact congrArg₂ (fun v w => W (WithLp.toLp 2 (v, w))) h2 h3
  · filter_upwards [coeFn_pairLp W (frameVolume e) (pairOp (diracL he σ₁ A hA)
        (diracL he σ₂ A hA) (smoothJet he φ₁, smoothJet he φ₂)),
      coeFn_diracL_smoothJet (σ := σ₁) he hA φ₁, coeFn_diracL_smoothJet (σ := σ₂) he hA φ₂,
      coeFn_diracL_smoothJet (σ := σ) he hA φ] with x h1 h2 h3 h4
    rw [h1, h4, show φ.1 = fun x => inLeft W (φ₁.1 x) + inRight W (φ₂.1 x) from funext hφ,
      diracFun_pair hW he φ₁.2 φ₂.2]
    exact congrArg₂ (fun v w => W (WithLp.toLp 2 (v, w))) h2 h3

variable (hσ₁ : IsCliffordSystem σ₁) (hσ₂ : IsCliffordSystem σ₂) (hσ : IsCliffordSystem σ)
  (hA : IsFrameChange (I := I) A)

include hσ₁ hσ₂ hσ

/-- **The operator on pairs** is the pair of the operators. -/
theorem intertwines_pairLp :
    Intertwines (pairOp (SeibergWitten.jetValue he F₁) (SeibergWitten.jetValue he F₂))
      (pairOp (diracL he σ₁ A hA) (diracL he σ₂ A hA)) (SeibergWitten.jetValue he F)
      (diracL he σ A hA) (pairLp W (frameVolume e)) 0 := by
  have := completeSpace_frameSobolevJets (V := F₁) he
  have := completeSpace_frameSobolevJets (V := F₂) he
  have := completeSpace_frameSobolevJets (V := F) he
  have hp := compactResolvent_pairOp (compactResolvent_diracL hσ₁ he hA)
    (compactResolvent_diracL hσ₂ he hA)
  have h₀ := compactResolvent_diracL hσ he hA
  have hc := hasCore_pairOp (hasCore_smoothJet hσ₁ he hA) (hasCore_smoothJet hσ₂ he hA)
  have hc' := hasCore_smoothJet hσ he hA
  have hz : ∀ u v : WithLp 2 (Lp F₁ 2 (frameVolume e) × Lp F₂ 2 (frameVolume e)),
      u + (0 : WithLp 2 (Lp F₁ 2 (frameVolume e) × Lp F₂ 2 (frameVolume e)) →L[ℝ]
        WithLp 2 (Lp F₁ 2 (frameVolume e) × Lp F₂ 2 (frameVolume e))) v = u := fun u v => add_zero u
  refine intertwines_of_hasCore hp h₀ hc hc' (pairLp W (frameVolume e)) 0 (fun φ => ?_) ?_
  · obtain ⟨h1, h2⟩ := pairLp_smoothJet hW he hA
      ⟨fun x => outLeft W (φ.1 x), (outLeft W).contMDiff.comp φ.2⟩
      ⟨fun x => outRight W (φ.1 x), (outRight W).contMDiff.comp φ.2⟩ φ fun x =>
        (inLeft_outLeft_add W _).symm
    exact ⟨_, h1, (congrArg _ (hz _ _)).trans h2⟩
  · rintro (φ | φ)
    · obtain ⟨h1, h2⟩ := pairLp_smoothJet hW he hA φ ⟨fun _ => 0, contMDiff_const⟩
        ⟨fun x => inLeft W (φ.1 x), (inLeft W).contMDiff.comp φ.2⟩ fun x => by simp
      rw [smoothJet_zero] at h1 h2
      exact ⟨_, h1.symm, h2.symm.trans (congrArg _ (hz _ _)).symm⟩
    · obtain ⟨h1, h2⟩ := pairLp_smoothJet hW he hA ⟨fun _ => 0, contMDiff_const⟩ φ
        ⟨fun x => inRight W (φ.1 x), (inRight W).contMDiff.comp φ.2⟩ fun x => by simp
      rw [smoothJet_zero] at h1 h2
      exact ⟨_, h1.symm, h2.symm.trans (congrArg _ (hz _ _)).symm⟩

/-- **The flow on a summand**: a field of isometries which moves the first component alone has the
flow of its part there. -/
theorem gaugeFlow_eq_of_summand {G₁ G₁' : M → F₁ →L[ℝ] F₁} (h₁ : IsGaugeField (I := I) σ₁ G₁ G₁')
    {G G' : M → F →L[ℝ] F} (h : IsGaugeField (I := I) σ G G')
    (hG : ∀ x v w, G x (W (WithLp.toLp 2 (v, w))) = W (WithLp.toLp 2 (G₁ x v, w))) :
    gaugeFlow he hA h = gaugeFlow he hA h₁ := by
  have := completeSpace_frameSobolevJets (V := F₁) he
  have := completeSpace_frameSobolevJets (V := F₂) he
  have := completeSpace_frameSobolevJets (V := F) he
  have c₁ := compactResolvent_diracL hσ₁ he hA
  have c₂ := compactResolvent_diracL hσ₂ he hA
  have c := compactResolvent_diracL hσ he hA
  have hi := intertwines_pairLp hW he hσ₁ hσ₂ hσ hA
  have hK := (intertwines_fieldIsometry hσ he hA h).mem_symmOps c c
  have hK₁ := (intertwines_fieldIsometry hσ₁ he hA h₁).mem_symmOps c₁ c₁
  have hconj : conjOp (pairLp W (frameVolume e)) (gaugeTerm he hA h) =
      pairBounded (gaugeTerm he hA h₁) 0 := by
    refine ContinuousLinearMap.ext fun z => ?_
    rw [conjOp_apply, LinearIsometryEquiv.symm_apply_eq]
    refine Lp.ext ?_
    filter_upwards [coeFn_gaugeTerm he hA h (pairLp W (frameVolume e) z),
      coeFn_pairLp W (frameVolume e) z, coeFn_gaugeTerm he hA h₁ (WithLp.ofLp z).1,
      coeFn_pairLp W (frameVolume e) (pairBounded (gaugeTerm he hA h₁) 0 z),
      Lp.coeFn_zero F₂ 2 (frameVolume e)] with x a1 a2 a3 a4 a5
    rw [a1, a2, a4, gaugeTermAt_pair hW h₁ h hG, inLeft_apply]
    exact congrArg₂ (fun v w => W (WithLp.toLp 2 (v, w))) a3.symm a5.symm
  have hm := hi.boundedFlow_map (compactResolvent_pairOp c₁ c₂) c zero_mem_symmOps hK
  rw [gaugeFlow, gaugeFlow, ← hm, hconj, ← boundedFlow_pair_left c₁ c₂ hK₁]
  congr 1
  · exact ContinuousLinearMap.ext fun z => by simp
  · exact zero_add _

/-- **The flow of a pair** is the sum of the flows. -/
theorem gaugeFlow_pair {G₁ G₁' : M → F₁ →L[ℝ] F₁} (h₁ : IsGaugeField (I := I) σ₁ G₁ G₁')
    {G₂ G₂' : M → F₂ →L[ℝ] F₂} (h₂ : IsGaugeField (I := I) σ₂ G₂ G₂')
    {G G' : M → F →L[ℝ] F} (h : IsGaugeField (I := I) σ G G')
    (hG : ∀ x v w, G x (W (WithLp.toLp 2 (v, w))) = W (WithLp.toLp 2 (G₁ x v, G₂ x w))) :
    gaugeFlow he hA h = gaugeFlow he hA h₁ + gaugeFlow he hA h₂ := by
  let W' := (LinearIsometryEquiv.withLpProdComm 2 ℝ F₂ F₁).trans W
  have hW' : ∀ a w v, σ a (W' (WithLp.toLp 2 (w, v))) = W' (WithLp.toLp 2 (σ₂ a w, σ₁ a v)) :=
    fun a w v => hW a v w
  have i₁ := isGaugeField_onLeft hW h₁
  have i₂ := isGaugeField_onLeft hW' h₂
  rw [← gaugeFlow_eq_of_summand hW he hσ₁ hσ₂ hσ hA h₁ i₁ fun x v w => onLeft_apply W _ v w,
    ← gaugeFlow_eq_of_summand hW' he hσ₂ hσ₁ hσ hA h₂ i₂ fun x w v => onLeft_apply W' _ w v,
    ← gaugeFlow_comp hσ he hA i₁ i₂]
  refine gaugeFlow_congr hσ he hA _ _ fun x z => ?_
  obtain ⟨v, w, rfl⟩ := exists_eq_pair W z
  exact (hG x v w).trans (((congrArg _ (onLeft_apply W' _ w v)).trans (onLeft_apply W _ _ _)).symm)

end FurtherProofs.MonopoleKnot

end
