/-
The deformation operator on products on an end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndCoercive

/-!
# The deformation operator on products

On a product end let a form be the product of a function of the time with a form on the slices.
The deformation operator of the zero connection differentiates the function of the time and applies
an operator on the slices, which is symmetric and has compact resolvent.

## Main definitions

* `FurtherProofs.PropertyP.sliceOperator`: the operator on the slices.
* `FurtherProofs.PropertyP.IsProductEnd.formProduct`,
  `FurtherProofs.PropertyP.IsProductEnd.valueProduct`: the products in the frame of the manifold.

## Main results

* `FurtherProofs.PropertyP.compactResolvent_sliceOperator`: compact resolvent.
* `FurtherProofs.PropertyP.IsProductEnd.deformation_endFunction`: the deformation operator.
-/

open scoped Manifold ContDiff ENNReal Matrix Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

omit [T2Space M] in
/-- The value of a smooth jet. -/
theorem IsSmoothJet.coeFn_twistedValue {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] [BoundarylessManifold I M] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}
    {A : TwistedJets r V₀ he} {a : M → V} (ha : IsSmoothJet A a) :
    (twistedValue r V₀ he A).1 =ᵐ[frameVolume e] a := by
  filter_upwards [coeFn_jetValue he A.1, ha.ae_eq] with x h1 h2
  exact h1.trans (by rw [h2])

/-- The operator on the slices of a product, on smooth functions. -/
def sliceAt (hf : IsLocalFrameOn J E' ∞ f univ) (a : N → FormSpace) (y : N) : FormSpace :=
  ∑ l, sliceSymbol l (frameDeriv f l a y) + (halfField hf sliceSymbol y + sliceField hf y) (a y)

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)
include h he ht ht'

/-- **The deformation operator on products** with test functions. -/
theorem deformation_endFunction (k : halfLineTests) {a : N → FormSpace}
    (ha : ContMDiff J 𝓘(ℝ, FormSpace) ∞ a) (x : M) :
    deformationAt he 0 (endFunction τ j (fun y => formTurn (R y)ᵀ) k.1 a) x =
      endFunction τ j (fun y => formTurn (valueTurn (R y))ᵀ) (halfLineDeriv k).1 a x +
        endFunction τ j (fun y => formTurn (valueTurn (R y))ᵀ) k.1 (sliceAt hf a) x := by
  obtain ⟨hS, hS1, -⟩ := h.isTurnField he ht ht'
  obtain ⟨-, -, hS2⟩ := h.isTurnField_value he ht ht'
  have hw := h.contMDiff_endFunction k hS.contMDiff ha
  set w := endFunction τ j (fun y => formTurn (R y)ᵀ) k.1 a with hw_def
  have hd : deformationAt he 0 w x =
      WithLp.toLp 2 fun i => deformation he 0 (components w) i x := by
    rw [toLp_deformation]
    refine congrArg (· + _) (Finset.sum_congr rfl fun l _ => congrArg _ ?_)
    ext i : 1
    exact (frameDeriv_clm_apply e l (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)
      (hw.mdifferentiableAt (by simp))).symm
  by_cases hx : 0 < τ x
  · obtain ⟨p, hp, rfl⟩ : ∃ p : ℝ × N, 0 < p.1 ∧ j p = x := by
      have h1 : x ∈ j.target := h.target_eq ▸ hx
      exact ⟨j.symm x, (h.source_eq ▸ j.map_target h1 : j.symm x ∈ Ioi 0 ×ˢ univ).1, j.right_inv h1⟩
    have hwp : ∀ p : ℝ × N, 0 < p.1 → formTurn (R p.2) (w (j p)) = k.1 p.1 • a p.2 := fun p hp => by
      rw [hw_def, h.endFunction_coord hp, map_smul, hS1]
    have hk : DifferentiableAt ℝ k.1 p.1 := (k.2.1.differentiable (by simp)) _
    have h1 := h.formTurn_deformation hf he hp 0 hw
    have h2 : deriv (fun t => formTurn (R p.2) (w (j (t, p.2)))) p.1 = deriv k.1 p.1 • a p.2 := by
      rw [← deriv_smul_const hk]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [lt_mem_nhds hp] with t ht using hwp (t, p.2) ht
    have h3 : ∀ l, frameDeriv f l (fun y => formTurn (R y) (w (j (p.1, y)))) p.2 =
        k.1 p.1 • frameDeriv f l a p.2 := fun l => by
      have h4 : (fun y => formTurn (R y) (w (j (p.1, y)))) =
          fun y => (k.1 p.1 • ContinuousLinearMap.id ℝ FormSpace) (a y) :=
        funext fun y => hwp (p.1, y) hp
      rw [h4]
      exact frameDeriv_clm_apply f l (k.1 p.1 • ContinuousLinearMap.id ℝ FormSpace)
        (ha.mdifferentiableAt (by simp))
    rw [hd, h.endFunction_coord hp, h.endFunction_coord hp, ← map_smul, ← map_smul, ← map_add,
      ← hS2 p.2 (WithLp.toLp 2 _), h1, h2]
    congr 1
    have h4 : WithLp.toLp 2 (fun i => (0 : Fin 4 → M → ℍ[ℝ]) i (j p)) = 0 := rfl
    simp only [h3, hwp p hp, sliceAt, map_smul, smul_add, Finset.smul_sum, h4, map_zero, add_zero]
    exact add_assoc _ _ _
  · obtain ⟨C, hC, hCτ, hC0⟩ := h.exists_isCompact_endFunction (V := FormSpace) k
    have h0 : ∀ y ∉ C, w y = 0 := hC0 _ _
    have h2 : tsupport w ⊆ C :=
      closure_minimal (fun y hy => by_contra fun hyC => hy (h0 y hyC)) hC.isClosed
    have h1 : x ∉ tsupport w := fun hx' => hx (hCτ (h2 hx'))
    rw [endFunction_of_nonpos hx, endFunction_of_nonpos hx, add_zero, deformationAt,
      image_eq_zero_of_notMem_tsupport h1, map_zero, add_zero]
    exact Finset.sum_eq_zero fun l _ => by
      rw [frameDeriv_eq_zero_of_notMem_tsupport e l h1, map_zero]

end IsProductEnd

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] [Fintype G]

/-- **The operator on the slices** of a product end. -/
def sliceOperator (ht' : IsTwist f q) (hf : IsLocalFrameOn J E' ∞ f univ) :
    ↥(twistedJets (twistForm q) imaginaryForms hf) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) :=
  perturbed (twistedValue (twistForm q) imaginaryForms hf)
    (twistedDirac ht' (isTwistedSymbol_sliceSymbol ht') hf)
    (twistedField (frameVolume f) (sliceField hf) (memLp_top_sliceField hf)
      (isTwistedField_sliceField ht' hf))

/-- The operator on the slices has compact resolvent. -/
theorem compactResolvent_sliceOperator (ht' : IsTwist f q) (hf : IsLocalFrameOn J E' ∞ f univ) :
    SpectralFlow.CompactResolvent (twistedValue (twistForm q) imaginaryForms hf)
      (sliceOperator ht' hf) := by
  have := completeSpace_frameSobolevJets (V := FormSpace) hf
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms hf) :=
    (isClosed_twistedJets hf imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  exact compactResolvent_perturbed (compactResolvent_twistedDirac ht'
    (isTwistedSymbol_sliceSymbol ht') isCliffordSystem_sliceSymbol hf)
    (twistedField_mem_symmOps _ _ (inner_sliceField hf))

/-- Its values on smooth functions. -/
theorem coeFn_sliceOperator (ht' : IsTwist f q) (hf : IsLocalFrameOn J E' ∞ f univ)
    {A : TwistedJets (twistForm q) imaginaryForms hf} {a : N → FormSpace} (ha : IsSmoothJet A a) :
    (sliceOperator ht' hf A).1 =ᵐ[frameVolume f] sliceAt hf a := by
  have h1 := coeFn_twistedOperator ht' (isTwistedSymbol_sliceSymbol ht')
    (memLp_top_halfField hf sliceSymbol)
    (isTwistedField_halfField ht' (isTwistedSymbol_sliceSymbol ht') hf) A
  filter_upwards [Lp.coeFn_add (twistedDirac ht' (isTwistedSymbol_sliceSymbol ht') hf A).1
    (fieldMulL (frameVolume f) (sliceField hf) (memLp_top_sliceField hf)
      (jetValue hf FormSpace A.1)), h1,
    coeFn_fieldMulL (memLp_top_sliceField hf) (jetValue hf FormSpace A.1),
    coeFn_jetValue hf A.1, ha.ae_eq] with y h2 h3 h4 h5 h6
  refine h2.trans ?_
  rw [Pi.add_apply, h4, h5, h6]
  refine (congrArg (· + _) h3).trans ?_
  rw [h6, sliceAt, add_apply, add_assoc]

namespace IsProductEnd

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]
  (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)

/-- Forms on the end as products. -/
def formProduct : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) →ₗ[ℝ]
    HalfLineL2 →ₗ[ℝ] TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  h.twistedProduct hf he (h.isTurnField he ht ht').1

/-- Values of the deformation operator on the end as products. -/
def valueProduct : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) →ₗ[ℝ]
    HalfLineL2 →ₗ[ℝ] TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  h.twistedProduct hf he (h.isTurnField_value he ht ht').1

variable {v : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f))} {a : N → FormSpace}

omit [T2Space M] [T2Space N] [Fintype G] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Products with test functions. -/
theorem coeFn_formProduct (hv : v.1 =ᵐ[frameVolume f] a) (k : halfLineTests) :
    (h.formProduct hf he ht ht' v (halfLineToLp k)).1 =ᵐ[frameVolume e]
      endFunction τ j (fun y => formTurn (R y)ᵀ) k.1 a :=
  h.coeFn_twistedProduct hf he (h.isTurnField he ht ht').1 hv k

omit [T2Space M] [T2Space N] [Fintype G] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem coeFn_valueProduct (hv : v.1 =ᵐ[frameVolume f] a) (k : halfLineTests) :
    (h.valueProduct hf he ht ht' v (halfLineToLp k)).1 =ᵐ[frameVolume e]
      endFunction τ j (fun y => formTurn (valueTurn (R y))ᵀ) k.1 a :=
  h.coeFn_twistedProduct hf he (h.isTurnField_value he ht ht').1 hv k

end IsProductEnd

end FurtherProofs.PropertyP
