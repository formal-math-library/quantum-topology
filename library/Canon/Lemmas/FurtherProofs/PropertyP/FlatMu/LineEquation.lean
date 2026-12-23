/-
The linearised equation on the product of the line with a three-manifold is onto.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineCompact
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineDeformation
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineIndex
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.TwistedFarChange

/-!
# The linearised equation on a product with the line

At a constant path of connections, the linearised equation on the product of the line with a closed
three-manifold is the derivative in the time plus the operator on the slices plus the derivative of
the perturbation, which is multiplied by a function of the time that falls from `1` to `-1`.  If
this derivative is small and negative, and if the operator on the slices with it has no kernel, then
the linearised equation is onto, and its kernel is not smaller than that on the slices.

## Main results

* `FurtherProofs.PropertyP.isLineOperator_deformationOperator`: the deformation operator.
* `FurtherProofs.PropertyP.IsLinearization.apply_line`: the linearised equation.
* `FurtherProofs.PropertyP.IsLinearization.surjective_and_finrank_le`: onto, and the dimension of
  the kernel.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace ENNReal
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

section Isometry

variable {X F F' Y Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] (Φ : F ≃ₗᵢ[ℝ] F') (Ψ : Y ≃ₗᵢ[ℝ] Y')
  {i : X →L[ℝ] F} {D : X →L[ℝ] Y}

/-- Estimates and isometries. -/
private theorem norm_le_of_isometry {c C : ℝ} (hC : c ≤ C)
    (h : ∀ x, ‖x‖ ≤ c * (‖D x‖ + ‖i x‖)) (x : X) :
    ‖x‖ ≤ C * (‖(Ψ.toContinuousLinearEquiv.toContinuousLinearMap ∘L D) x‖ +
      ‖(Φ.toContinuousLinearEquiv.toContinuousLinearMap ∘L i) x‖) := by
  have h1 := h x
  rw [← Φ.norm_map, ← Ψ.norm_map] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hC (by positivity))

variable {Ψ}

/-- Surjectivity, kernels and isometries. -/
private theorem surjective_and_of_isometry {T : X →L[ℝ] Y'} (h : ∀ x, Ψ (D x) = T x) {n : ℕ}
    (hT : Function.Surjective T ∧ n ≤ finrank ℝ T.ker) :
    Function.Surjective D ∧ n ≤ finrank ℝ D.ker := by
  refine ⟨fun y => ?_, hT.2.trans_eq (congrArg (fun V : Submodule ℝ X => finrank ℝ V) ?_)⟩
  · obtain ⟨x, hx⟩ := hT.1 (Ψ y)
    exact ⟨x, Ψ.injective ((h x).trans hx)⟩
  · ext x
    exact ⟨fun hx => Ψ.injective ((h x).trans (hx.trans Ψ.map_zero.symm)), fun hx =>
      (h x).symm.trans ((congrArg Ψ hx).trans Ψ.map_zero)⟩

end Isometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [Fintype G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

variable {Φ Ψ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) ≃ₗᵢ[ℝ]
    Lp (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) 2 (volume : Measure ℝ)}
  {ρ : ℝ → ℝ} {P : Perturbation (I := I) e q} {A₀ : Fin 4 → M → ℍ[ℝ]} {B : Fin 3 → N → ℍ[ℝ]}
  (hΦ : IsSliceIsometry (fun y => formTurn (R y)) j Φ)
  (hΨ : IsSliceIsometry (fun y => formTurn (valueTurn (R y))) j Ψ)
  (h : IsProductPart G f e univ τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)
  (hB : IsConnection J q B) (hA₀ : IsConnection I q A₀)
  (hA₀0 : ∀ t y, productForm R j A₀ 0 (t, y) = 0) (hA₀B : ∀ t, sliceForm R j A₀ t = B)
  (hm : MemLp (deformationPotential he A₀) ∞ (frameVolume e))

include hΦ hΨ h hA₀0 hA₀B in
/-- **The deformation operator** is the derivative in the time plus the operator on the slices. -/
theorem isLineOperator_deformationOperator : IsLineOperator
    (twistedValue (twistForm q) imaginaryForms hf) (connectionOperator ht' hf hB) 1
      (Φ.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        twistedValue (twistForm q) imaginaryForms he)
      (Ψ.toContinuousLinearEquiv.toContinuousLinearMap ∘L deformationOperator ht hA₀ hm) :=
    fun L => by
  refine induction_on_twisted ht ht.isIsometricAction_twistForm.isTwistedProjection h.isExhaustion
    isClosed_closure (fun L w hw hwc hwr hL => subset_closure ?_) L
  have hL : IsSmoothJet L w := ⟨hw, hwr, hL⟩
  obtain ⟨u, u', v, hu, h1, h2⟩ := h.exists_isLinePath_deformation hf he ht ht' hB hA₀0 hA₀B hL hwc
  refine ⟨u, u', v, hu, hΦ _ _ _ hL.coeFn_twistedValue h1
    (hu.continuous.memLp_of_hasCompactSupport hu.hasCompactSupport), ?_⟩
  have h3 : (fun t => (1 : ℝ) • u' t + v t) = fun t => u' t + v t :=
    funext fun t => congrArg (· + v t) (one_smul ℝ (u' t))
  rw [h3]
  refine hΨ _ _ _ ?_ h2 ((hu.continuous_deriv.add hu.continuous_image).memLp_of_hasCompactSupport
    (hu.hasCompactSupport_deriv.add hu.hasCompactSupport_image))
  filter_upwards [coeFn_deformationOperator ht hA₀ hm L, hL.ae_eq] with x h1 h2
  exact h1.trans (by rw [h2])

include hΨ h hf ht in
/-- Smooth forms are dense among the values of the deformation operator. -/
theorem dense_setOf_isLinePath : Dense {L : TwistedJets (twistForm q) imaginaryForms he |
    ∃ u u' v, IsLinePath (twistedValue (twistForm q) imaginaryForms hf)
      (connectionOperator ht' hf hB) u u' v ∧
        (Ψ.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          twistedValue (twistForm q) imaginaryForms he) L =ᵐ[volume] u} := fun L => by
  refine induction_on_twisted ht ht.isIsometricAction_twistForm.isTwistedProjection h.isExhaustion
    isClosed_closure (fun L w hw hwc hwr hL => subset_closure ?_) L
  have hL : IsSmoothJet L w := ⟨hw, hwr, hL⟩
  obtain ⟨u, u', v, hu, h1, -⟩ := h.exists_isLinePath hf ht' hB (h.isTurnField_line he ht ht').2
    hw hwr hwc
  exact ⟨u, u', v, hu, hΨ _ _ _ hL.coeFn_twistedValue h1
    (hu.continuous.memLp_of_hasCompactSupport hu.hasCompactSupport)⟩

variable {S : SliceTerm hf q} (hρ : IsTurn ρ) (hP : P.IsProductTerm S R j ρ)
  {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} (hD : IsLinearization he P A₀ D)

include hΦ hΨ h hA₀0 hA₀B hP hD ht' in
/-- **The linearised equation** on the slices. -/
theorem IsLinearization.apply_line (L : TwistedJets (twistForm q) imaginaryForms he) :
    Ψ (D L) = Ψ (deformationOperator ht hA₀ hm L) + timeOperator hρ.memLp (S.formOperator hB)
      (Φ (twistedValue (twistForm q) imaginaryForms he L)) := by
  refine induction_on_twisted ht ht.isIsometricAction_twistForm.isTwistedProjection h.isExhaustion
    (Q := fun L : TwistedJets (twistForm q) imaginaryForms he => Ψ (D L) =
      Ψ (deformationOperator ht hA₀ hm L) + timeOperator hρ.memLp (S.formOperator hB)
        (Φ (twistedValue (twistForm q) imaginaryForms he L)))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun L w hw hwc hwr hL => ?_) L
  have hL : IsSmoothJet L w := ⟨hw, hwr, hL⟩
  obtain ⟨u, u', v, hu, h1, h2⟩ := h.exists_isLinePath_deformation hf he ht ht' hB hA₀0 hA₀B hL hwc
  have h3 := hΦ _ _ _ hL.coeFn_twistedValue h1
    (hu.continuous.memLp_of_hasCompactSupport hu.hasCompactSupport)
  have h4 := hΨ (deformationOperator ht hA₀ hm L) _ _ (by
    filter_upwards [coeFn_deformationOperator ht hA₀ hm L, hL.ae_eq] with x h1 h2
    exact h1.trans (by rw [h2])) h2
      ((hu.continuous_deriv.add hu.continuous_image).memLp_of_hasCompactSupport
        (hu.hasCompactSupport_deriv.add hu.hasCompactSupport_image))
  have h5 := hP.isSlicePath_linearization h he ht ht' hB hA₀ hA₀B hL h1 h2
  have h6 := coeFn_timeOperator hρ.memLp (S.formOperator hB) h3
  have h7 := (Lp.coeFn_add (Ψ (deformationOperator ht hA₀ hm L)) (timeOperator hρ.memLp
    (S.formOperator hB) (Φ (twistedValue (twistForm q) imaginaryForms he L)))).trans (h4.add h6)
  exact Lp.ext ((hΨ _ _ _ (hD L w hL) h5 ((Lp.memLp _).ae_eq h7)).trans h7.symm)

/-- The elliptic estimate on twisted functions. -/
theorem exists_norm_le_twistedOperator {γ : Fin 4 → FormSpace →L[ℝ] FormSpace} {σ : M → ℝ}
    (hσ : IsExhaustion e σ)
    (hγ : IsTwistedSymbol γ (twistForm q) imaginaryForms (twistForm q) imaginaryForms) {C : ℝ}
    (hC : ∀ x i k l, |structureFunction he i k l x| ≤ C)
    (b : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) :
    ∃ c, 0 ≤ c ∧ ∀ L, ‖L‖ ≤ c * (‖twistedOperator ht hγ he b L‖ +
      ‖twistedValue (twistForm q) imaginaryForms he L‖) :=
  ⟨_, by have := diracConstant_pos γ C; positivity, fun L =>
    norm_le_diracOperator hσ hγ.isDiracSymbol hC (extendTwisted b) L.1⟩

include hΦ hΨ h ht hA₀ hA₀0 hA₀B hP hD hρ in
/-- **The linearised equation is onto**, and its kernel is not smaller than that on the slices. -/
theorem IsLinearization.surjective_and_finrank_le {σ : M → ℝ} (hσ : IsExhaustion e σ) {C : ℝ}
    (hC : ∀ x i k l, |structureFunction he i k l x| ≤ C) {κ : ℝ} (hκ : 0 < κ)
    (hκT : ∀ K : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f) →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f), IsSmallNegative κ K →
        ∀ (a : TwistedJets (twistForm q) imaginaryForms hf) (r : ℝ), r ^ 2 = 1 →
          connectionOperator ht' hf hB a = r • K (twistedValue (twistForm q) imaginaryForms hf a) →
            connectionOperator ht' hf hB a = 0)
    (hK : IsSmallNegative κ (S.formOperator hB))
    (hinj : ∀ a, connectionOperator ht' hf hB a +
      S.formOperator hB (twistedValue (twistForm q) imaginaryForms hf a) = 0 → a = 0) :
    Function.Surjective D ∧ finrank ℝ (connectionOperator ht' hf hB).ker ≤ finrank ℝ D.ker := by
  have hm := h.memLp_deformationPotential_line he hB hA₀ hA₀0 hA₀B hC
  have hT := compactResolvent_connectionOperator ht' hf hB
  have := completeSpace_frameSobolevJets (V := FormSpace) hf
  have := completeSpace_frameSobolevJets (V := FormSpace) he
  have : CompleteSpace (TwistedJets (twistForm q) imaginaryForms hf) :=
    (isClosed_twistedJets hf imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have : CompleteSpace (TwistedJets (twistForm q) imaginaryForms he) :=
    (isClosed_twistedJets he imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  set b := twistedField (frameVolume e) _ hm (ht.isTwistedField_deformationPotential hA₀)
  have h1 := (isAdjointPair_twistedOperator hσ ht ht.isTwistedSymbol_deformationSymbol hC
    b).isometry Φ Ψ
  have h2 := isLineOperator_deformationOperator hΦ hΨ h hf he ht ht' hB hA₀ hA₀0 hA₀B hm
  have h3 := h2.adjoint (Φ.surjective.denseRange.comp
    (denseRange_twistedValue ht ht.isIsometricAction_twistForm) Φ.continuous) hT.symm h1
      (dense_setOf_isLinePath hΨ h hf he ht ht' hB)
  obtain ⟨c, hc, h4⟩ := exists_norm_le_twistedOperator he ht hσ
    ht.isTwistedSymbol_deformationSymbol hC b
  obtain ⟨c', hc', h5⟩ := exists_norm_le_twistedOperator he ht hσ
    ht.isTwistedSymbol_deformationSymbol.adjoint hC (ContinuousLinearMap.adjoint b -
      twistedField (frameVolume e) _ (memLp_top_divergence hC deformationSymbol)
        (isTwistedField_divergence ht ht.isTwistedSymbol_deformationSymbol he))
  exact surjective_and_of_isometry
    (hD.apply_line hΦ hΨ h hf he ht ht' hB hA₀ hA₀0 hA₀B hm hρ hP)
    (h2.surjective_and_finrank_le h3 hT h1 hρ (add_nonneg hc hc')
      (norm_le_of_isometry Φ Ψ (le_add_of_nonneg_right hc') h4)
      (norm_le_of_isometry Ψ Φ (le_add_of_nonneg_left hc) h5)
      (hΦ.isCompactOperator h hf he ht ht' (h.isTurnField_line he ht ht').1
        (contDiff_infty_iff_deriv.1 hρ.contDiff).2
          (HasCompactSupport.intro isCompact_Icc fun t ht => hρ.deriv_eq_zero ht) hρ.memLp_deriv)
      hκ hκT hK hinj)

end FurtherProofs.PropertyP
