/-
The index of the deformation operator and the limit of the connection on a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceGauge

/-!
# The index and the limit

On a framed four-manifold with a product end let a connection have a limit on the slices whose
operator has no kernel.  Then the deformation operator is Fredholm, and its index changes by the
spectral flow between the limits.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.isFredholm_deformationOperator`: the Fredholm property.
* `FurtherProofs.PropertyP.IsProductEnd.index_deformationOperator_sub`: the flow of the limits.
-/

open scoped Manifold ContDiff ENNReal Matrix Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow InstantonFloer.Closed

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold J N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {β β' : Fin 3 → N → ℍ[ℝ]}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [MulAction G M] [Fintype G] {e : Fin 4 → (x : M) → TangentSpace I x}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  {he : IsLocalFrameOn I E ∞ e univ} {ht : IsTwist e q} (ht' : IsTwist f q)
  (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {C : ℝ}
  (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C)
  {A A' : Fin 4 → M → ℍ[ℝ]} {hA : IsConnection I q A} {hA' : IsConnection I q A'}
  {hm : MemLp (deformationPotential he A) ∞ (frameVolume e)}
  {hm' : MemLp (deformationPotential he A') ∞ (frameVolume e)}
  (hβ : IsConnection J q β) (hlim : HasFormLimit τ R j A β)
  (hinj : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf)
    (sliceOperator ht' hf) (connectionTerm ht' hf hβ)))
include h hτ hτG hC hlim hinj

/-- **The Fredholm property of the deformation operator** at a connection with a limit. -/
theorem isFredholm_deformationOperator : IsFredholm (deformationOperator ht hA hm) := by
  obtain ⟨B, hB, h1⟩ := h.exists_hasSliceLimit hf he ht ht' (h0 := isConnection_zero I)
    (hm0 := memLp_top_deformationPotential (fun _ => continuous_const) hC (K := 0)
      fun i x => by simp) (hA := hA) (hm := hm) hβ hlim
  rw [h1]
  exact h.isFredholm_of_hasSliceLimit hf he ht ht' hτ hτG hC hB hinj

/-- **The index and the flow between the limits.** -/
theorem index_deformationOperator_sub (hβ' : IsConnection J q β') (hlim' : HasFormLimit τ R j A' β')
    (hinj' : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf)
      (sliceOperator ht' hf) (connectionTerm ht' hf hβ'))) :
    (deformationOperator ht hA' hm').toLinearMap.index -
      (deformationOperator ht hA hm).toLinearMap.index =
        boundedFlow (twistedValue (twistForm q) imaginaryForms hf) (sliceOperator ht' hf)
          (connectionTerm ht' hf hβ) (connectionTerm ht' hf hβ') := by
  have hm0 := memLp_top_deformationPotential (he := he) (fun _ => continuous_const) hC (K := 0)
    (A := 0) fun i x => by simp
  obtain ⟨B, hB, h1⟩ := h.exists_hasSliceLimit hf he ht ht' (h0 := isConnection_zero I)
    (hm0 := hm0) (hA := hA) (hm := hm) hβ hlim
  obtain ⟨B', hB', h1'⟩ := h.exists_hasSliceLimit hf he ht ht' (h0 := isConnection_zero I)
    (hm0 := hm0) (hA := hA') (hm := hm') hβ' hlim'
  rw [h1, h1']
  exact h.index_sub_index_eq_boundedFlow hf he ht ht' hτ hτG hC hB hB' hinj hinj'

end IsProductEnd

/-- The bracket with the zero connection. -/
theorem sliceBracket_zero {N : Type*} (y : N) : sliceBracket (0 : Fin 3 → N → ℍ[ℝ]) y = 0 := by
  have h1 : toForm (Fin.cons 0 (0 : Fin 3 → N → ℍ[ℝ])) y = 0 := by
    ext i : 1
    exact Fin.cases rfl (fun _ => rfl) i
  rw [sliceBracket, h1, map_zero]

omit [BoundarylessManifold J N] [T2Space N] [Fintype G] in
/-- The term of the zero connection. -/
theorem connectionTerm_zero (ht' : IsTwist f q) (hf : IsLocalFrameOn J E' ∞ f univ) :
    connectionTerm ht' hf (isConnection_zero J) = 0 := by
  have hc : IsConnection J q (0 : Fin 3 → N → ℍ[ℝ]) := isConnection_zero J
  refine ContinuousLinearMap.ext fun w => Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_twistedField (hc.memLp_top_sliceBracket hf)
    (hc.isTwistedField_sliceBracket ht'.ne_zero) w,
    Lp.coeFn_zero FormSpace 2 (frameVolume f)] with y h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [sliceBracket_zero]
  rfl

/-- The operator on the slices with the zero connection. -/
theorem perturbed_connectionTerm_zero (ht' : IsTwist f q) (hf : IsLocalFrameOn J E' ∞ f univ) :
    perturbed (twistedValue (twistForm q) imaginaryForms hf) (sliceOperator ht' hf)
      (connectionTerm ht' hf (isConnection_zero J)) = sliceOperator ht' hf := by
  rw [connectionTerm_zero]
  exact perturbed_zero _ _

end FurtherProofs.PropertyP
