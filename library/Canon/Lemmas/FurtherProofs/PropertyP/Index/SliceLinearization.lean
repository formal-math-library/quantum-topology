/-
The linearised equation on a product end and the flow on the slices.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Count
import Canon.Lemmas.FurtherProofs.PropertyP.Index.PerturbationLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TermOperator

/-!
# The linearised equation on a product end

On a product end let the perturbation be a term of the connections on the slices, and let a
connection be near a connection `β` on the slices far out.  Then the linearised equation is the
deformation operator of the zero connection with a term whose limit on the slices is the bracket
with `β` and the derivative of the slice term at `β`.  So it is Fredholm if the operator on the
slices has no kernel, and the index changes by the flow on the slices.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_hasSliceLimit_of_isLinearization`: the term.
* `FurtherProofs.PropertyP.IsProductEnd.isFredholm_of_isLinearization`: the Fredholm property.
* `FurtherProofs.PropertyP.IsProductEnd.index_sub_index_of_isLinearization`: the index.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow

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
  {hf : IsLocalFrameOn J E' ∞ f univ} {he : IsLocalFrameOn I E ∞ e univ}
  {P P' : Perturbation (I := I) e q} {S S' : SliceTerm hf q} {ρ ρ' : ℝ → ℝ}
  {A A' : Fin 4 → M → ℍ[ℝ]} {β β' : Fin 3 → N → ℍ[ℝ]} {C : ℝ≥0}
  {D D' : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}

namespace IsProductEnd

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [T2Space N] [MeasurableSpace N] [BorelSpace N] [Fintype G] in
/-- Connections with a limit on the slices are bounded far out. -/
theorem exists_forall_norm_le (h : IsProductEnd G f e τ R j) (hβ : IsConnection J q β)
    (hlim : HasFormLimit τ R j A β) : ∃ T K, ∀ x, T < τ x → ∀ i, ‖A i x‖ ≤ K := by
  obtain ⟨T, hT⟩ := hlim 1 one_pos
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_pi fun l => (hβ l).1.continuous).continuousOn
  refine ⟨T, 1 + 3 * L, fun x hx i => ?_⟩
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (hT x hx i) ((norm_sum_le_of_le
    (n := fun _ => L) _ fun l _ => ?_).trans_eq (by simp)))
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (entry_norm_bound_of_unitary
    (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem _)).1 _ _)).trans
      ((norm_le_pi_norm (fun l => β l (j.symm x).2) l).trans (hL _ (mem_univ _)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [T2Space N] [MeasurableSpace N] [BorelSpace N] [Fintype G] in
/-- Connections with a limit on the slices are bounded. -/
theorem exists_norm_le_of_hasFormLimit (h : IsProductEnd G f e τ R j) (hτ : IsExhaustion e τ)
    (hA : IsConnection I q A) (hβ : IsConnection J q β) (hlim : HasFormLimit τ R j A β) :
    ∃ K, ∀ i x, ‖A i x‖ ≤ K := by
  obtain ⟨T, L, hL⟩ := h.exists_forall_norm_le hβ hlim
  obtain ⟨K, hK⟩ := (hτ.isCompact_le T).exists_bound_of_continuousOn
    (continuous_pi fun i => (hA i).1.continuous).continuousOn
  refine ⟨max K L, fun i x => ?_⟩
  rcases le_or_gt (τ x) T with hx | hx
  · exact ((norm_le_pi_norm (fun i => A i x) i).trans (hK x hx)).trans (le_max_left _ _)
  · exact (hL x hx i).trans (le_max_right _ _)

variable (h : IsProductEnd G f e τ R j) (ht : IsTwist e q) (ht' : IsTwist f q)
  (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) {K : ℝ}
  (hK : ∀ x i j k, |structureFunction he i j k x| ≤ K)
  {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
  {hm0 : MemLp (deformationPotential he 0) ∞ (frameVolume e)}
include hτ hτG hC hd hK

/-- **The linearised equation on a product end.**  The perturbation `P` is the term `S` on the
slices, and the connection `A` is near `β` far out. -/
theorem exists_hasSliceLimit_of_isLinearization (hP : P.IsEndTerm S τ R j ρ)
    (hρ : ∃ T, ∀ t, T < t → ρ t = 1) (hA : IsConnection I q A) (hβ : IsConnection J q β)
    (hlim : HasFormLimit τ R j A β) (hD : IsLinearization he P A D) :
    ∃ B, h.HasSliceLimit hf he ht ht' B (connectionTerm ht' hf hβ + S.operator hβ) ∧
      D = deformationOperator ht h0 hm0 + B ∘L twistedValue (twistForm q) imaginaryForms he := by
  obtain ⟨L, hL⟩ := h.exists_norm_le_of_hasFormLimit hτ hA hβ hlim
  have hm := memLp_top_deformationPotential (fun i => (hA i).1.continuous) hK hL
  obtain ⟨B, hB, hAB⟩ := h.exists_hasSliceLimit hf he ht ht' (h0 := h0) (hm0 := hm0) (hA := hA)
    (hm := hm) hβ hlim
  have hP := h.hasSliceLimit_perturbationTerm ht ht' hτ.contMDiff.continuous hτG hP hρ hA hβ hlim
    hC hd (SliceTerm.operator_mem_symmOps ht' hβ) fun _ _ =>
      SliceTerm.coeFn_operator_twistedValue ht' hβ
  refine ⟨_, HasSliceLimit.add h hf he ht ht' hB hP, ?_⟩
  rw [hD.eq hd (isLinearization_sliceDeriv ht hA hm hC hd), ContinuousLinearMap.add_comp,
    ← perturbationDeriv_eq_comp, ← add_assoc, ← hAB]
  simp [sliceDeriv]

variable (hP : P.IsEndTerm S τ R j ρ) (hρ : ∃ T, ∀ t, T < t → ρ t = 1)
  (hA : IsConnection I q A) (hβ : IsConnection J q β) (hlim : HasFormLimit τ R j A β)
  (hD : IsLinearization he P A D)
  (hinj : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf)
    (sliceOperator ht' hf) (connectionTerm ht' hf hβ + S.operator hβ)))
include h ht hP hρ hA hlim hD hinj

/-- **The linearised equation is Fredholm** if the operator on the slices has no kernel. -/
theorem isFredholm_of_isLinearization : IsFredholm D := by
  obtain ⟨B, hB, rfl⟩ := h.exists_hasSliceLimit_of_isLinearization ht ht' hτ hτG hC hd hK
    (h0 := isConnection_zero I) (hm0 := memLp_top_deformationPotential (fun _ => continuous_const)
      hK (K := 0) fun i x => by simp) hP hρ hA hβ hlim hD
  exact h.isFredholm_of_hasSliceLimit hf he ht ht' hτ hτG hK hB hinj

/-- **The index of the linearised equation and the flow on the slices.** -/
theorem index_sub_index_of_isLinearization (hP' : P'.IsEndTerm S' τ R j ρ')
    (hρ' : ∃ T, ∀ t, T < t → ρ' t = 1) (hA' : IsConnection I q A') (hβ' : IsConnection J q β')
    (hlim' : HasFormLimit τ R j A' β') (hD' : IsLinearization he P' A' D')
    (hinj' : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf)
      (sliceOperator ht' hf) (connectionTerm ht' hf hβ' + S'.operator hβ'))) :
    D'.toLinearMap.index - D.toLinearMap.index =
      boundedFlow (twistedValue (twistForm q) imaginaryForms hf) (sliceOperator ht' hf)
        (connectionTerm ht' hf hβ + S.operator hβ)
        (connectionTerm ht' hf hβ' + S'.operator hβ') := by
  have hm0 := memLp_top_deformationPotential (he := he) (fun _ => continuous_const) hK (K := 0)
    (A := 0) fun i x => by simp
  obtain ⟨B, hB, rfl⟩ := h.exists_hasSliceLimit_of_isLinearization ht ht' hτ hτG hC hd hK
    (h0 := isConnection_zero I) (hm0 := hm0) hP hρ hA hβ hlim hD
  obtain ⟨B', hB', rfl⟩ := h.exists_hasSliceLimit_of_isLinearization ht ht' hτ hτG hC hd hK
    (h0 := isConnection_zero I) (hm0 := hm0) hP' hρ' hA' hβ' hlim' hD'
  exact h.index_sub_index_eq_boundedFlow hf he ht ht' hτ hτG hK hB hB' hinj hinj'

end IsProductEnd

end FurtherProofs.PropertyP
