/-
The linearised equation on a tube with a short gap.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineEquation
import Canon.Lemmas.FurtherProofs.PropertyP.Index.FarBound
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.GapOperator

/-!
# The linearised equation on a tube with a short gap

On the product of the line with a closed three-manifold the perturbation is a term of the
connections on the slices, which is switched off in a short interval of times.  At a constant path
of connections at which the operator on the slices has no kernel, the linearised equation is an
isomorphism.

## Main result

* `FurtherProofs.PropertyP.IsProductPart.exists_forall_bijective_of_gap`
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
private theorem norm_le_of_isometry {C : ℝ} (h : ∀ x, ‖x‖ ≤ C * (‖D x‖ + ‖i x‖)) (x : X) :
    ‖x‖ ≤ C * (‖(Ψ.toContinuousLinearEquiv.toContinuousLinearMap ∘L D) x‖ +
      ‖(Φ.toContinuousLinearEquiv.toContinuousLinearMap ∘L i) x‖) := by
  have h1 := h x
  rwa [← Φ.norm_map, ← Ψ.norm_map] at h1

variable {Ψ}

/-- Bijectivity and isometries. -/
private theorem bijective_of_isometry {T : X →L[ℝ] Y'} (h : ∀ x, Ψ (D x) = T x)
    (hT : Function.Bijective T) : Function.Bijective D := by
  refine ⟨fun x y hxy => hT.1 ((h x).symm.trans ((congrArg Ψ hxy).trans (h y))), fun y => ?_⟩
  obtain ⟨x, hx⟩ := hT.2 (Ψ y)
  exact ⟨x, Ψ.injective ((h x).trans hx)⟩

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
  {Φ Ψ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) ≃ₗᵢ[ℝ]
    Lp (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) 2 (volume : Measure ℝ)}
  {ρ : ℝ → ℝ} {P : Perturbation (I := I) e q} {A₀ : Fin 4 → M → ℍ[ℝ]} {B : Fin 3 → N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {S : SliceTerm hf q} {he : IsLocalFrameOn I E ∞ e univ}

/-- **The linearised equation** on the slices. -/
theorem IsLinearization.apply_line_of_memLp
    (hΦ : IsSliceIsometry (fun y => formTurn (R y)) j Φ)
    (hΨ : IsSliceIsometry (fun y => formTurn (valueTurn (R y))) j Ψ)
    (h : IsProductPart G f e univ τ R j) (ht : IsTwist e q) (ht' : IsTwist f q)
    (hB : IsConnection J q B) (hA₀ : IsConnection I q A₀)
    (hA₀0 : ∀ t y, productForm R j A₀ 0 (t, y) = 0) (hA₀B : ∀ t, sliceForm R j A₀ t = B)
    (hm : MemLp (deformationPotential he A₀) ∞ (frameVolume e)) (hρ : MemLp ρ ∞ volume)
    (hP : P.IsProductTerm S R j ρ)
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} (hD : IsLinearization he P A₀ D)
    (L : TwistedJets (twistForm q) imaginaryForms he) :
    Ψ (D L) = Ψ (deformationOperator ht hA₀ hm L) + timeOperator hρ (S.formOperator hB)
      (Φ (twistedValue (twistForm q) imaginaryForms he L)) := by
  refine induction_on_twisted ht ht.isIsometricAction_twistForm.isTwistedProjection h.isExhaustion
    (Q := fun L : TwistedJets (twistForm q) imaginaryForms he => Ψ (D L) =
      Ψ (deformationOperator ht hA₀ hm L) + timeOperator hρ (S.formOperator hB)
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
  have h6 := coeFn_timeOperator hρ (S.formOperator hB) h3
  have h7 := (Lp.coeFn_add (Ψ (deformationOperator ht hA₀ hm L)) (timeOperator hρ
    (S.formOperator hB) (Φ (twistedValue (twistForm q) imaginaryForms he L)))).trans (h4.add h6)
  exact Lp.ext ((hΨ _ _ _ (hD L w hL) h5 ((Lp.memLp _).ae_eq h7)).trans h7.symm)

/-- **The linearised equation is an isomorphism** at constant paths without kernel on the slices, if
the gap is short. -/
theorem IsProductPart.exists_forall_bijective_of_gap [Nonempty N]
    (h : IsProductPart G f e univ τ R j) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hB : IsConnection J q B)
    (hinj : ∀ a, connectionOperator ht' hf hB a +
      S.formOperator hB (twistedValue (twistForm q) imaginaryForms hf a) = 0 → a = 0) :
    ∃ a > 0, ∀ (ρ : ℝ → ℝ) (P : Perturbation (I := I) e q) (A₀ : Fin 4 → M → ℍ[ℝ])
      (D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)), IsGap a ρ →
      P.IsProductTerm S R j ρ → IsConnection I q A₀ → (∀ t y, productForm R j A₀ 0 (t, y) = 0) →
      (∀ t, sliceForm R j A₀ t = B) → IsLinearization he P A₀ D → Function.Bijective D := by
  have := completeSpace_frameSobolevJets (V := FormSpace) hf
  have := completeSpace_frameSobolevJets (V := FormSpace) he
  have : CompleteSpace (TwistedJets (twistForm q) imaginaryForms hf) :=
    (isClosed_twistedJets hf imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have : CompleteSpace (TwistedJets (twistForm q) imaginaryForms he) :=
    (isClosed_twistedJets he imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  obtain ⟨σ, hσ, hσt, -, -⟩ := h.exists_isExhaustion_hasTranslations he
  obtain ⟨C, hC⟩ := hσt.exists_structureFunction_le he (hσ.isCompact_le 1)
  obtain ⟨Φ, Ψ, hΦ, hΨ⟩ := h.exists_isSliceIsometry_line hf he ht ht'
  have hT := compactResolvent_connectionOperator ht' hf hB
  have hK : S.formOperator hB ∈ FarTopology.InstantonClosed.symmOps _ :=
    SliceTerm.operator_mem_symmOps ht' hB
  obtain ⟨δ, hδ, hδT⟩ := exists_le_norm_of_injective
    (FarTopology.InstantonClosed.compactResolvent_perturbed hT hK)
    ((injective_iff_map_eq_zero _).2 fun a ha => hinj a
      ((FarTopology.InstantonClosed.perturbed_apply _ _ _ a).symm.trans ha))
  set k := ‖S.formOperator hB‖
  have hk : 0 ≤ k := norm_nonneg _
  refine ⟨1 / (8 * (1 + δ⁻¹ ^ 2) * (k ^ 2 + 1)), by positivity,
    fun ρ P A₀ D hρ hP hA₀ hA₀0 hA₀B hD => ?_⟩
  have hm := h.memLp_deformationPotential_line he hB hA₀ hA₀0 hA₀B hC
  set b := twistedField (frameVolume e) _ hm (ht.isTwistedField_deformationPotential hA₀)
  have h1 := (isAdjointPair_twistedOperator hσ ht ht.isTwistedSymbol_deformationSymbol hC
    b).isometry Φ Ψ
  have h2 := isLineOperator_deformationOperator hΦ hΨ h hf he ht ht' hB hA₀ hA₀0 hA₀B hm
  have h3 := h2.adjoint (Φ.surjective.denseRange.comp
    (denseRange_twistedValue ht ht.isIsometricAction_twistForm) Φ.continuous) hT.symm h1
      (dense_setOf_isLinePath hΨ h hf he ht ht' hB)
  obtain ⟨c, hc, h4⟩ := exists_norm_le_twistedOperator he ht hσ
    ht.isTwistedSymbol_deformationSymbol hC b
  refine bijective_of_isometry
    (hD.apply_line_of_memLp hΦ hΨ h ht ht' hB hA₀ hA₀0 hA₀B hm hρ.memLp hP)
    (h2.bijective_of_gap h3 h1 hρ hK (inv_nonneg.2 hδ.le) (fun a => ?_) (by positivity) ?_
      (norm_le_of_isometry Φ Ψ h4))
  · rw [le_inv_mul_iff₀ hδ]
    exact hδT a
  · have h5 : 0 < 1 + δ⁻¹ ^ 2 := by positivity
    rw [mul_one_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith [sq_nonneg k]

end FurtherProofs.PropertyP
