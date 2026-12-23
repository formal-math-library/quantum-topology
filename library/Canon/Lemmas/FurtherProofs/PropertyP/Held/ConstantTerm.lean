/-
The deformation operator with a constant term on the product of the line with a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineEquation
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ConnectionIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.GapOperator

/-!
# A constant term on the product with the line

On the product of the line with a closed three-manifold the symbol of the differential of the time,
multiplied by a number `c`, is a term of order zero which is the number `c` on each slice.  If `-c`
is not an eigenvalue of the operator on the slices, then the deformation operator of the connection
zero with this term is an isomorphism.

## Main definition

* `FurtherProofs.PropertyP.IsProductPart.constantTerm`: the term of order zero.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.hasSliceLimit_constantTerm`: its limit on an end.
* `FurtherProofs.PropertyP.IsProductPart.bijective_constantTerm`: the isomorphism.
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FarTopology.InstantonClosed (perturbed symmOps smul_mem_symmOps compactResolvent_perturbed)

noncomputable section

namespace FurtherProofs.PropertyP

section Isometry

variable {𝓗 X 𝓔 𝓔' F F' : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup 𝓔]
  [NormedSpace ℝ 𝓔] [CompleteSpace 𝓔] [NormedAddCommGroup 𝓔'] [NormedSpace ℝ 𝓔']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {j T : X →L[ℝ] 𝓗} {i : 𝓔 →L[ℝ] F} {D : 𝓔 →L[ℝ] F'} {B : F →L[ℝ] F'}
  {i' D' : 𝓔' →L[ℝ] Lp 𝓗 2 (volume : Measure ℝ)} {c C : ℝ}

/-- Operators of the form `∂ₜ + T + c` in the coordinates `Φ` and `Ψ`. -/
theorem IsLineOperator.bijective_add_smul (Φ : F ≃ₗᵢ[ℝ] Lp 𝓗 2 (volume : Measure ℝ))
    (Ψ : F' ≃ₗᵢ[ℝ] Lp 𝓗 2 (volume : Measure ℝ)) (hT : SpectralFlow.CompactResolvent j T)
    (h : IsLineOperator j T 1 (Φ.toContinuousLinearEquiv.toContinuousLinearMap ∘L i)
      (Ψ.toContinuousLinearEquiv.toContinuousLinearMap ∘L D))
    (h' : IsLineOperator j T (-1) i' D')
    (hD : IsAdjointPair (Φ.toContinuousLinearEquiv.toContinuousLinearMap ∘L i)
      (Ψ.toContinuousLinearEquiv.toContinuousLinearMap ∘L D) i' D')
    (hC : ∀ x, ‖x‖ ≤ C * (‖D x‖ + ‖i x‖)) (hB : ∀ x, Ψ (B (i x)) = c • Φ (i x))
    (hinj : Function.Injective (perturbed j T (c • ContinuousLinearMap.id ℝ 𝓗))) :
    Function.Bijective (D + B ∘L i) := by
  have hK : c • ContinuousLinearMap.id ℝ 𝓗 ∈ symmOps 𝓗 := smul_mem_symmOps (fun _ _ => rfl) c
  obtain ⟨δ, hδ, hδT⟩ := exists_le_norm_of_injective (compactResolvent_perturbed hT hK) hinj
  have hone : IsGap 0 fun _ => 1 := ⟨memLp_top_const 1, fun _ => rfl, fun _ => by simp⟩
  have h1 := h.bijective_of_gap h' hD hone hK (inv_nonneg.2 hδ.le) (fun a => by
    rw [le_inv_mul_iff₀ hδ]
    exact hδT a) le_rfl (by simp) (C := C) fun x => by
      have h1 := hC x
      rwa [← Φ.norm_map, ← Ψ.norm_map] at h1
  refine (Function.Bijective.of_comp_iff' Ψ.bijective _).1 (Eq.subst (funext fun x => ?_) h1)
  have h2 : timeOperator hone.memLp (c • ContinuousLinearMap.id ℝ 𝓗) (Φ (i x)) = c • Φ (i x) :=
    Lp.ext (by
      filter_upwards [coeFn_timeOperator hone.memLp (c • ContinuousLinearMap.id ℝ 𝓗)
        (ae_eq_refl (Φ (i x))), Lp.coeFn_smul c (Φ (i x))] with t h2 h3
      rw [h2, h3, one_smul]
      rfl)
  exact (congrArg (Ψ (D x) + ·) (h2.trans (hB x).symm)).trans (map_add Ψ _ _).symm

end Isometry

section Symbol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductPart

variable (h : IsProductPart G f e univ τ R j) (c : ℝ)
include h

/-- The symbol of the differential of the time is the identity on each slice. -/
theorem formTurn_symbolAt_time (t : ℝ) (y : N) (v : FormSpace) :
    formTurn (valueTurn (R y)) (symbolAt e deformationSymbol τ (j (t, y)) v) =
      formTurn (R y) v := by
  have h1 : ∀ k, frameDeriv e k τ (j (t, y)) = R y 0 k := fun k =>
    h.frameDeriv_time (p := (t, y)) (mem_univ t) k
  simp only [symbolAt, FunLike.coe_sum, _root_.smul_apply, Finset.sum_apply, map_smul, map_sum, h1,
    formTurn_deformationSymbol (h.turn_mem y)]
  simp only [Finset.smul_sum (r := R y 0 _), smul_smul (R y 0 _)]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_row_mul_row (h.turn_mem y), ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, deformationSymbol_zero]

theorem isTwistedField_symbolAt_time (ht : IsTwist e q) :
    IsTwistedField (fun x => c • symbolAt e deformationSymbol τ x) (twistForm q) imaginaryForms
      (twistForm q) imaginaryForms := by
  have h1 := isTwistedField_symbolAt ht ht.isTwistedSymbol_deformationSymbol h.contMDiff_time
    h.time_smul_line
  exact ⟨fun x v hv => imaginaryForms.smul_mem c (h1.mem x v hv), fun g x v => by
    rw [_root_.smul_apply, _root_.smul_apply, map_smul, h1.smul]⟩

theorem memLp_top_symbolAt_time [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] (he : IsLocalFrameOn I E ∞ e univ) :
    MemLp (fun x => c • symbolAt e deformationSymbol τ x) ∞ (frameVolume e) := by
  have h1 : ContMDiff I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ (symbolAt e deformationSymbol τ) :=
    ContMDiff.sum fun k _ => (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k))
      h.contMDiff_time).smul contMDiff_const
  refine (memLp_top_of_bound h1.continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x => ?_)).const_smul c
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => le_of_eq ?_
  obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
  rw [one_mul, ← norm_formTurn_valueTurn (h.turn_mem y), ← hy, h.formTurn_symbolAt_time,
    norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1]

end IsProductPart

end Symbol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f f' : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R R' : N → Matrix (Fin 4) (Fin 4) ℝ} {j j' : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductPart

variable (h : IsProductPart G f e univ τ R j) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
  (c : ℝ)

/-- The term of order zero which is the number `c` on each slice. -/
def constantTerm : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  twistedField (frameVolume e) _ (h.memLp_top_symbolAt_time c he)
    (h.isTwistedField_symbolAt_time c ht)

/-- With the opposite time the term has the opposite number. -/
theorem constantTerm_neg (h' : IsProductPart G f' e univ (fun x => -τ x) R' j') :
    h'.constantTerm he ht (-c) = h.constantTerm he ht c := by
  have h1 : (fun x => -c • symbolAt e deformationSymbol (fun x => -τ x) x) =
      fun x => c • symbolAt e deformationSymbol τ x := funext fun x => by
    have h1 : ∀ k, frameDeriv e k (fun x => -τ x) x = -frameDeriv e k τ x := fun k =>
      frameDeriv_clm_apply e k (-ContinuousLinearMap.id ℝ ℝ)
        (h.contMDiff_time.mdifferentiableAt (by simp))
    ext1 v
    simp [symbolAt, h1]
  unfold constantTerm
  congr 1

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold J N] [CompactSpace N] [T2Space N] [Fintype G]
  (hf : IsLocalFrameOn J E' ∞ f univ) (ht' : IsTwist f q)

/-- **The limit on an end** is the number `c`. -/
theorem hasSliceLimit_constantTerm {b : ℝ} {j₁ : OpenPartialHomeomorph (ℝ × N) M}
    (h₁ : IsProductEnd G f e (fun x => τ x - b) R j₁) (hj₁ : ⇑j₁ = fun p => j (p.1 + b, p.2)) :
    h₁.HasSliceLimit hf he ht ht' (h.constantTerm he ht c) (c • ContinuousLinearMap.id ℝ _) := by
  have hk : MemLp (fun _ : N => c • ContinuousLinearMap.id ℝ FormSpace) ∞ (frameVolume f) :=
    memLp_top_const (c • ContinuousLinearMap.id ℝ FormSpace)
  have hkr : IsTwistedField (fun _ : N => c • ContinuousLinearMap.id ℝ FormSpace)
      (twistForm q) imaginaryForms (twistForm q) imaginaryForms :=
    ⟨fun y v hv => imaginaryForms.smul_mem c hv, fun g y v => (map_smul (twistForm q g) c v).symm⟩
  have h1 := h₁.hasSliceLimit_twistedField hf he ht ht' (h.memLp_top_symbolAt_time c he)
    (h.isTwistedField_symbolAt_time c ht) continuous_const hk hkr (fun y v w => by
      simp [real_inner_smul_left, real_inner_smul_right]) fun ε hε => ⟨0, fun x hx => ?_⟩
  · have h2 : twistedField (frameVolume f) _ hk hkr = c • ContinuousLinearMap.id ℝ _ := by
      ext1 v
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [coeFn_twistedField hk hkr v, Lp.coeFn_smul c v.1] with y h2 h3
      exact h2.trans h3.symm
    rwa [h2] at h1
  · obtain ⟨y, hy⟩ := h₁.exists_eq hx
    have h2 : j₁.symm x = (τ x - b, y) := by
      conv_lhs => rw [← hy, j₁.left_inv (h₁.mem_source (p := (τ x - b, y)) hx)]
    have h3 : j (τ x, y) = x := by
      rw [hj₁] at hy
      simpa using hy
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
    refine (le_of_eq ?_).trans (mul_nonneg hε.le (norm_nonneg v))
    rw [norm_eq_zero, _root_.sub_apply, sub_eq_zero, h2]
    show formTurn (valueTurn (R y)) (c • symbolAt e deformationSymbol τ x v) = c • formTurn (R y) v
    rw [map_smul, ← h3, h.formTurn_symbolAt_time]

include hf ht' in
/-- The term on the slices. -/
theorem apply_constantTerm {Φ Ψ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) ≃ₗᵢ[ℝ]
      Lp (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) 2 (volume : Measure ℝ)}
    (hΦ : IsSliceIsometry (fun y => formTurn (R y)) j Φ)
    (hΨ : IsSliceIsometry (fun y => formTurn (valueTurn (R y))) j Ψ)
    (L : TwistedJets (twistForm q) imaginaryForms he) :
    Ψ (h.constantTerm he ht c (twistedValue (twistForm q) imaginaryForms he L)) =
      c • Φ (twistedValue (twistForm q) imaginaryForms he L) := by
  refine induction_on_twisted ht ht.isIsometricAction_twistForm.isTwistedProjection h.isExhaustion
    (Q := fun L : TwistedJets (twistForm q) imaginaryForms he =>
      Ψ (h.constantTerm he ht c (twistedValue (twistForm q) imaginaryForms he L)) =
        c • Φ (twistedValue (twistForm q) imaginaryForms he L))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun L w hw hwc hwr hL => ?_) L
  have hL : IsSmoothJet L w := ⟨hw, hwr, hL⟩
  obtain ⟨u, u', v, hu, h1, -⟩ := h.exists_isLinePath hf ht' (isConnection_zero J)
    (h.isTurnField_line he ht ht').1 hw hwr hwc
  have hm := hu.continuous.memLp_of_hasCompactSupport hu.hasCompactSupport (μ := volume) (p := 2)
  have h2 := hΦ _ _ _ hL.coeFn_twistedValue h1 hm
  have h3 := hΨ (h.constantTerm he ht c (twistedValue (twistForm q) imaginaryForms he L))
    (fun x => c • symbolAt e deformationSymbol τ x (w x)) (fun t => c • u t) (by
      filter_upwards [coeFn_twistedField (h.memLp_top_symbolAt_time c he)
        (h.isTwistedField_symbolAt_time c ht) (twistedValue (twistForm q) imaginaryForms he L),
        hL.coeFn_twistedValue] with x h3 h4
      exact h3.trans (by rw [h4]; rfl)) (fun t => by
      filter_upwards [h1 t, Lp.coeFn_smul c (u t).1] with y h3 h4
      refine h4.trans ?_
      rw [Pi.smul_apply, h3, map_smul, h.formTurn_symbolAt_time]) (hm.const_smul c)
  refine Lp.ext (h3.trans ?_)
  filter_upwards [h2, Lp.coeFn_smul c (Φ (twistedValue (twistForm q) imaginaryForms he L))]
    with t h4 h5
  rw [h5, Pi.smul_apply, h4]

/-- **The isomorphism.** -/
theorem bijective_constantTerm {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
    {hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)} {σ : M → ℝ} (hσ : IsExhaustion e σ)
    {C : ℝ} (hC : ∀ x i k l, |structureFunction he i k l x| ≤ C)
    (hinj : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf)
      (sliceOperator ht' hf) (c • ContinuousLinearMap.id ℝ _))) :
    Function.Bijective (deformationOperator ht h0 hm +
      h.constantTerm he ht c ∘L twistedValue (twistForm q) imaginaryForms he) := by
  have := completeSpace_frameSobolevJets (V := FormSpace) hf
  have := completeSpace_frameSobolevJets (V := FormSpace) he
  have : CompleteSpace (TwistedJets (twistForm q) imaginaryForms hf) :=
    (isClosed_twistedJets hf imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have : CompleteSpace (TwistedJets (twistForm q) imaginaryForms he) :=
    (isClosed_twistedJets he imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  obtain ⟨Φ, Ψ, hΦ, hΨ⟩ := h.exists_isSliceIsometry_line hf he ht ht'
  have hB : IsConnection J q (0 : Fin 3 → N → ℍ[ℝ]) := isConnection_zero J
  have hT := compactResolvent_connectionOperator ht' hf hB
  have hT0 : connectionOperator ht' hf hB = sliceOperator ht' hf :=
    perturbed_connectionTerm_zero ht' hf
  set b := twistedField (frameVolume e) _ hm (ht.isTwistedField_deformationPotential h0)
  have h1 := (isAdjointPair_twistedOperator hσ ht ht.isTwistedSymbol_deformationSymbol hC
    b).isometry Φ Ψ
  have h2 := isLineOperator_deformationOperator hΦ hΨ h hf he ht ht' hB h0
    (fun t y => by simp [productForm]) (fun t => by ext i y <;> simp [sliceForm, productForm]) hm
  have h3 := h2.adjoint (Φ.surjective.denseRange.comp
    (denseRange_twistedValue ht ht.isIsometricAction_twistForm) Φ.continuous) hT.symm h1
      (dense_setOf_isLinePath hΨ h hf he ht ht' hB)
  obtain ⟨c', -, h4⟩ := exists_norm_le_twistedOperator he ht hσ
    ht.isTwistedSymbol_deformationSymbol hC b
  rw [← hT0] at hinj
  exact h2.bijective_add_smul Φ Ψ hT h3 h1 h4 (h.apply_constantTerm he ht c hf ht' hΦ hΨ) hinj

end IsProductPart

end FurtherProofs.PropertyP
