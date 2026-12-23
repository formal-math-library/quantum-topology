/-
The deformation operator on a product end in the weak sense.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndAdjoint
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndDeformation
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndFredholm
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The deformation operator on a product end

The deformation operator of the zero connection is `d/dt + T` on a product end, in the weak sense,
where `T` is the operator on the slices.  Its formal adjoint is `-d/dt + T`.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.isEndOperator_deformationOperator`: the weak form.
-/

open scoped Manifold ContDiff ENNReal Matrix Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)
  {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
  {hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)}
include h

/-- The deformation operator on products with smooth forms. -/
theorem exists_jet_deformation (k : halfLineTests)
    {A : TwistedJets (twistForm q) imaginaryForms hf} {a : N → FormSpace} (ha : IsSmoothJet A a) :
    ∃ K : TwistedJets (twistForm q) imaginaryForms he,
      twistedValue (twistForm q) imaginaryForms he K = h.formProduct hf he ht ht'
        (twistedValue (twistForm q) imaginaryForms hf A) (halfLineToLp k) ∧
      deformationOperator ht h0 hm K = h.valueProduct hf he ht ht'
        (twistedValue (twistForm q) imaginaryForms hf A) (halfLineToLp (halfLineDeriv k)) +
          h.valueProduct hf he ht ht' (sliceOperator ht' hf A) (halfLineToLp k) := by
  have hr := ht.isIsometricAction_twistForm
  obtain ⟨hS, -, -⟩ := h.isTurnField he ht ht'
  obtain ⟨K, hK⟩ := h.exists_isSmoothJet_endFunction he ht hr hS k ha.contMDiff ha.isCarried
  refine ⟨K, Subtype.ext (Lp.ext ?_), Subtype.ext (Lp.ext ?_)⟩
  · exact hK.coeFn_twistedValue.trans
      (h.coeFn_formProduct hf he ht ht' ha.coeFn_twistedValue k).symm
  · have h1 := h.coeFn_valueProduct hf he ht ht' ha.coeFn_twistedValue (halfLineDeriv k)
    have h2 := h.coeFn_valueProduct hf he ht ht' (coeFn_sliceOperator ht' hf ha) k
    filter_upwards [coeFn_deformationOperator ht h0 hm K, hK.ae_eq, h1, h2, Lp.coeFn_add
      (h.valueProduct hf he ht ht' (twistedValue (twistForm q) imaginaryForms hf A)
        (halfLineToLp (halfLineDeriv k))).1
      (h.valueProduct hf he ht ht' (sliceOperator ht' hf A) (halfLineToLp k)).1]
      with x h3 h4 h5 h6 h7
    refine (h3.trans ?_).trans h7.symm
    rw [h4]
    exact (h.deformation_endFunction hf he ht ht' k ha.contMDiff x).trans
      (congrArg₂ (· + ·) h5 h6).symm

omit [T2Space N] in
/-- The formal adjoint on products with smooth forms is a form on the end. -/
theorem exists_jet_deformationAdjoint {C : ℝ} (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C)
    (k : halfLineTests) {A : TwistedJets (twistForm q) imaginaryForms hf} {a : N → FormSpace}
    (ha : IsSmoothJet A a) :
    ∃ K : TwistedJets (twistForm q) imaginaryForms he,
      twistedValue (twistForm q) imaginaryForms he K = h.valueProduct hf he ht ht'
        (twistedValue (twistForm q) imaginaryForms hf A) (halfLineToLp k) ∧
      ∀ᵐ x ∂frameVolume e, ¬ 0 < τ x → (deformationAdjoint ht h0 hC hm K).1 x = 0 := by
  have hr := ht.isIsometricAction_twistForm
  obtain ⟨hS, -, -⟩ := h.isTurnField_value he ht ht'
  obtain ⟨K, hK⟩ := h.exists_isSmoothJet_endFunction he ht hr hS k ha.contMDiff ha.isCarried
  refine ⟨K, Subtype.ext (Lp.ext ?_), ?_⟩
  · exact hK.coeFn_twistedValue.trans
      (h.coeFn_valueProduct hf he ht ht' ha.coeFn_twistedValue k).symm
  · obtain ⟨L, hL, hLτ, hL0⟩ := h.exists_isCompact_endFunction (V := FormSpace) k
    filter_upwards [coeFn_twistedAdjoint ht ht.isTwistedSymbol_deformationSymbol hC hm
      (ht.isTwistedField_deformationPotential h0) adjoint_deformationPotential_mem K, hK.ae_eq]
      with x h1 h2 hx
    refine h1.trans ?_
    have h3 : tsupport (endFunction τ j (fun y => formTurn (valueTurn (R y))ᵀ) k.1 a) ⊆ L :=
      closure_minimal (fun y hy => by_contra fun hyL => hy (hL0 _ _ y hyL)) hL.isClosed
    have h4 := fun h4 => hx (hLτ (h3 h4))
    rw [h2]
    simp only [frameDeriv_eq_zero_of_notMem_tsupport e _ h4, image_eq_zero_of_notMem_tsupport h4,
      map_zero, neg_zero, Finset.sum_const_zero, add_zero]

/-- **The deformation operator on a product end** is the derivative in time plus the operator on the
slices. -/
theorem isEndOperator_deformationOperator {τ' : M → ℝ} (hτ : IsExhaustion e τ') {C : ℝ}
    (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C) :
    IsEndOperator (h.formProduct hf he ht ht') (h.valueProduct hf he ht ht')
        (twistedValue (twistForm q) imaginaryForms hf) (sliceOperator ht' hf)
        (twistedValue (twistForm q) imaginaryForms he) (deformationOperator ht h0 hm) ∧
      IsEndOperator (h.valueProduct hf he ht ht') (h.formProduct hf he ht ht')
        (twistedValue (twistForm q) imaginaryForms hf) (-sliceOperator ht' hf)
        (twistedValue (twistForm q) imaginaryForms he) (-deformationAdjoint ht h0 hC hm) := by
  have hr := ht.isIsometricAction_twistForm
  have hτN : IsExhaustion f (fun _ : N => (0 : ℝ)) :=
    ⟨contMDiff_const, fun r => (isClosed_le continuous_const continuous_const).isCompact,
      ⟨0, fun y i => by rw [frameDeriv_fun_const, abs_zero]⟩⟩
  refine isEndOperator_of_products (compactResolvent_sliceOperator ht' hf)
    (h.isProductMap_twistedProduct hf he _) (h.isProductMap_twistedProduct hf he _)
    (denseRange_smoothJet (r := twistForm q) (V₀ := imaginaryForms) (he := hf) ht'
      hr.isTwistedProjection hτN)
    (inner_twistedOperator hτ ht ht.isTwistedSymbol_deformationSymbol hC) ?_ ?_
  · rintro _ ⟨a, rfl⟩ k
    exact h.exists_jet_deformation hf he ht ht' k (isSmoothJet_smoothJet a)
  · rintro _ ⟨a, rfl⟩ k
    obtain ⟨K, hK, hK0⟩ := h.exists_jet_deformationAdjoint hf he ht ht' (h0 := h0) (hm := hm) hC k
      (isSmoothJet_smoothJet a)
    exact ⟨K, hK, fun z hz => (real_inner_comm _ _).trans
      (h.inner_eq_zero_of_twistedProduct hf he _ ht ht' hr hz hK0)⟩

end IsProductEnd

end FurtherProofs.PropertyP
