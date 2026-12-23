/-
The linearised equation with two product ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceLinearization
import Canon.Lemmas.FurtherProofs.PropertyP.Index.UnionIndex

/-!
# The linearised equation with two product ends

On a framed four-manifold with two disjoint product ends let the perturbation be a term of the
connections on the slices of the first end, and let it not see the second end far out.  Then the
linearised equation at a connection with limits on the slices of both ends is the deformation
operator of the zero connection with a term which has limits on the slices of both ends.

## Main results

* `FurtherProofs.PropertyP.Perturbation.HasDomain.isSmallFarOut`: perturbations which do not see
  an end.
* `FurtherProofs.PropertyP.IsProductEnd.exists_hasSliceLimit_pair`: connections.
* `FurtherProofs.PropertyP.IsTimeUnion.exists_hasSliceLimit_of_isLinearization`: the linearised
  equation.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow

section Domain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {τ : M → ℝ}
  {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]} {C : ℝ≥0} {r : ℝ}

omit [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M] [Fintype G] in
/-- The derivative in the direction of forms outside of the domain. -/
theorem Perturbation.HasDomain.deriv_eq_zero {L : Set M} (hP : P.HasDomain L)
    (hA : IsConnection I q A) {a : Fin 4 → M → ℍ[ℝ]} (ha : IsConnection I q a)
    (h0 : ∀ x ∈ L, ∀ i, a i x = 0) : P.deriv A a = 0 := by
  funext i x
  have h1 := P.formSize_deriv_le x hA ha
  rw [hP (formSize a) 0 fun x hx => by simp [formSize, h0 x hx], P.majorant.toFun_zero,
    Pi.zero_apply, nonpos_iff_eq_zero, formSize, Finset.sum_eq_zero_iff] at h1
  simpa using h1 i (Finset.mem_univ i)

/-- **Perturbations which do not see an end** have no limit there. -/
theorem Perturbation.HasDomain.isSmallFarOut (hP : P.HasDomain {x | τ x ≤ r})
    (hτ : ∀ T > 0, IsBoundedCutoff e fun x => 1 - stepCutoff T (τ x))
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hA : IsConnection I q A) (hC : IsEmbedded he q C)
    (ht : IsTwist e q) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) :
    IsSmallFarOut τ (perturbationTerm P hA hC ht hd 0) := fun ε hε => by
  have hr := ht.isIsometricAction_twistForm
  set T := max r 1
  have hθ := hτ T (one_pos.trans_le (le_max_right _ _))
  have hθG : ∀ (g : G) (x : M), 1 - stepCutoff T (τ (g • x)) = 1 - stepCutoff T (τ x) :=
    fun g x => by rw [hτG]
  set m : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) := twistedSmul hθ hθG
  set B := perturbationTerm P hA hC ht hd 0
  have h2 : ∀ J w, IsSmoothJet J w →
      B (m (twistedValue (twistForm q) imaginaryForms he J)) = 0 := fun J w hJ => by
    have h3 := hJ.twistedJetSmul ht hr hθ hθG
    set w' : M → FormSpace := fun x => (1 - stepCutoff T (τ x)) • w x
    have h4 : m (twistedValue (twistForm q) imaginaryForms he J) = twistedValue (twistForm q)
      imaginaryForms he (twistedJetSmul ht hr he hθ hθG J) :=
        Subtype.ext (jetValue_jetSmul hθ J.1).symm
    rw [h4]
    have h5 := hP.deriv_eq_zero hA h3.isConnection fun x hx i => by
      show ((1 - stepCutoff T (τ x)) • w x) i = 0
      rw [stepCutoff_eq_one (le_max_of_le_left hx), sub_self, zero_smul]
      rfl
    refine Subtype.ext (Lp.ext ((coeFn_perturbationTerm_zero P hA hC ht hd h3).trans ?_))
    rw [h5]
    filter_upwards [Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x hx
    refine Eq.trans ?_ hx.symm
    ext i : 1
    exact Fin.cases rfl (fun _ => rfl) i
  refine ⟨T + 1, fun u hu => ?_⟩
  have h3 : B (m u) = 0 :=
    ((denseRange_twistedValue ht hr).comp hd (twistedValue _ _ he).continuous).induction_on
      (p := fun u => B (m u) = 0) u (isClosed_eq (B ∘L m).continuous continuous_const)
        fun w => h2 _ _ (isSmoothJet_smoothJet w)
  rw [twistedSmul_eq_self hθ hθG hu] at h3
  rw [h3, norm_zero]
  positivity

end Domain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ E₁ H₁}
  {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold J₁ ∞ N₁]
  [BoundarylessManifold J₁ N₁] [CompactSpace N₁] [T2Space N₁] [MeasurableSpace N₁] [BorelSpace N₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {J₂ : ModelWithCorners ℝ E₂ H₂}
  {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold J₂ ∞ N₂]
  [BoundarylessManifold J₂ N₂] [CompactSpace N₂] [T2Space N₂] [MeasurableSpace N₂] [BorelSpace N₂]
  {G : Type*} [Group G] [MulAction G N₁] [MulAction G N₂] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f₁ : Fin 3 → (y : N₁) → TangentSpace J₁ y}
  {f₂ : Fin 3 → (y : N₂) → TangentSpace J₂ y}
  {τ₁ τ₂ τ : M → ℝ} {R₁ : N₁ → Matrix (Fin 4) (Fin 4) ℝ} {R₂ : N₂ → Matrix (Fin 4) (Fin 4) ℝ}
  {j₁ : OpenPartialHomeomorph (ℝ × N₁) M} {j₂ : OpenPartialHomeomorph (ℝ × N₂) M}
  {hf₁ : IsLocalFrameOn J₁ E₁ ∞ f₁ univ} {hf₂ : IsLocalFrameOn J₂ E₂ ∞ f₂ univ}
  {he : IsLocalFrameOn I E ∞ e univ} {P : Perturbation (I := I) e q} {S : SliceTerm hf₁ q}
  {ρ : ℝ → ℝ} {A : Fin 4 → M → ℍ[ℝ]} {β₁ : Fin 3 → N₁ → ℍ[ℝ]} {β₂ : Fin 3 → N₂ → ℍ[ℝ]} {C : ℝ≥0}
  {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}

/-- **The deformation operator of a connection with limits on the slices of two ends.** -/
theorem IsProductEnd.exists_hasSliceLimit_pair (h₁ : IsProductEnd G f₁ e τ₁ R₁ j₁)
    (h₂ : IsProductEnd G f₂ e τ₂ R₂ j₂) (ht : IsTwist e q) (ht₁ : IsTwist f₁ q) (ht₂ : IsTwist f₂ q)
    {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
    {hm0 : MemLp (deformationPotential he 0) ∞ (frameVolume e)} (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hβ₁ : IsConnection J₁ q β₁)
    (hβ₂ : IsConnection J₂ q β₂) (hlim₁ : HasFormLimit τ₁ R₁ j₁ A β₁)
    (hlim₂ : HasFormLimit τ₂ R₂ j₂ A β₂) :
    ∃ B, h₁.HasSliceLimit hf₁ he ht ht₁ B (connectionTerm ht₁ hf₁ hβ₁) ∧
      h₂.HasSliceLimit hf₂ he ht ht₂ B (connectionTerm ht₂ hf₂ hβ₂) ∧
      deformationOperator ht hA hm =
        deformationOperator ht h0 hm0 + B ∘L twistedValue (twistForm q) imaginaryForms he := by
  obtain ⟨B, hB, hAB⟩ := h₁.exists_hasSliceLimit hf₁ he ht ht₁ (h0 := h0) (hm0 := hm0) (hA := hA)
    (hm := hm) hβ₁ hlim₁
  obtain ⟨B', hB', hAB'⟩ := h₂.exists_hasSliceLimit hf₂ he ht ht₂ (h0 := h0) (hm0 := hm0)
    (hA := hA) (hm := hm) hβ₂ hlim₂
  obtain rfl : B = B' := by
    have h3 := add_left_cancel (hAB.symm.trans hAB')
    exact DFunLike.coe_injective ((denseRange_twistedValue ht
      ht.isIsometricAction_twistForm).equalizer B.continuous B'.continuous
        (congrArg DFunLike.coe h3))
  exact ⟨B, hB, hB', hAB⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [IsManifold J₁ ∞ N₁]
  [BoundarylessManifold J₁ N₁] [T2Space N₁] [MeasurableSpace N₁] [BorelSpace N₁]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [IsManifold J₂ ∞ N₂]
  [BoundarylessManifold J₂ N₂] [T2Space N₂] [MeasurableSpace N₂] [BorelSpace N₂] [Fintype G] in
/-- Connections with limits on the slices of both ends are bounded. -/
theorem IsTimeUnion.exists_norm_le_of_hasFormLimit (h : IsTimeUnion τ₁ τ₂ τ)
    (h₁ : IsProductEnd G f₁ e τ₁ R₁ j₁) (h₂ : IsProductEnd G f₂ e τ₂ R₂ j₂) (hτ : IsExhaustion e τ)
    (hA : IsConnection I q A) (hβ₁ : IsConnection J₁ q β₁) (hβ₂ : IsConnection J₂ q β₂)
    (hlim₁ : HasFormLimit τ₁ R₁ j₁ A β₁) (hlim₂ : HasFormLimit τ₂ R₂ j₂ A β₂) :
    ∃ L, ∀ i x, ‖A i x‖ ≤ L := by
  obtain ⟨T₁, L₁, hL₁⟩ := h₁.exists_forall_norm_le hβ₁ hlim₁
  obtain ⟨T₂, L₂, hL₂⟩ := h₂.exists_forall_norm_le hβ₂ hlim₂
  obtain ⟨K, hK⟩ := (hτ.isCompact_le (max 1 (max T₁ T₂))).exists_bound_of_continuousOn
    (continuous_pi fun i => (hA i).1.continuous).continuousOn
  refine ⟨max K (max L₁ L₂), fun i x => ?_⟩
  rcases le_or_gt (τ x) (max 1 (max T₁ T₂)) with hx | hx
  · exact ((norm_le_pi_norm (fun i => A i x) i).trans (hK x hx)).trans (le_max_left _ _)
  obtain ⟨hx1, hx2⟩ := max_lt_iff.1 hx
  obtain ⟨hx2, hx3⟩ := max_lt_iff.1 hx2
  refine le_trans ?_ (le_max_right _ _)
  rcases h.pos_or_pos x hx1 with h3 | h3
  · exact (hL₁ x (hx2.trans_eq (h.left x h3)) i).trans (le_max_left _ _)
  · exact (hL₂ x (hx3.trans_eq (h.right x h3)) i).trans (le_max_right _ _)

/-- **The linearised equation with two product ends.**  The perturbation `P` is the term `S` on the
slices of the first end and does not see the second end far out, and the connection `A` is near `β₁`
and `β₂` on the slices. -/
theorem IsTimeUnion.exists_hasSliceLimit_of_isLinearization (h : IsTimeUnion τ₁ τ₂ τ)
    (h₁ : IsProductEnd G f₁ e τ₁ R₁ j₁) (h₂ : IsProductEnd G f₂ e τ₂ R₂ j₂) (ht : IsTwist e q)
    (ht₁ : IsTwist f₁ q) (ht₂ : IsTwist f₂ q) (hτ : IsExhaustion e τ) (hc₁ : Continuous τ₁)
    (hc₂ : Continuous τ₂) (hG₁ : ∀ (g : G) (x : M), τ₁ (g • x) = τ₁ x)
    (hG₂ : ∀ (g : G) (x : M), τ₂ (g • x) = τ₂ x) (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) {K : ℝ}
    (hK : ∀ x i j k, |structureFunction he i j k x| ≤ K)
    {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
    {hm0 : MemLp (deformationPotential he 0) ∞ (frameVolume e)} (hP : P.IsEndTerm S τ₁ R₁ j₁ ρ)
    (hρ : ∃ T, ∀ t, T < t → ρ t = 1) {r : ℝ} (hP' : P.HasDomain {x | τ₂ x ≤ r})
    (hA : IsConnection I q A) (hβ₁ : IsConnection J₁ q β₁) (hβ₂ : IsConnection J₂ q β₂)
    (hlim₁ : HasFormLimit τ₁ R₁ j₁ A β₁) (hlim₂ : HasFormLimit τ₂ R₂ j₂ A β₂)
    (hD : IsLinearization he P A D) :
    ∃ B, h₁.HasSliceLimit hf₁ he ht ht₁ B (connectionTerm ht₁ hf₁ hβ₁ + S.operator hβ₁) ∧
      h₂.HasSliceLimit hf₂ he ht ht₂ B (connectionTerm ht₂ hf₂ hβ₂) ∧
      D = deformationOperator ht h0 hm0 + B ∘L twistedValue (twistForm q) imaginaryForms he := by
  obtain ⟨L, hL⟩ := h.exists_norm_le_of_hasFormLimit h₁ h₂ hτ hA hβ₁ hβ₂ hlim₁ hlim₂
  have hm := memLp_top_deformationPotential (fun i => (hA i).1.continuous) hK hL
  obtain ⟨B, hB, hB', hAB⟩ := h₁.exists_hasSliceLimit_pair (hf₁ := hf₁) (hf₂ := hf₂) h₂ ht ht₁ ht₂
    (h0 := h0) (hm0 := hm0) hA hm hβ₁ hβ₂ hlim₁ hlim₂
  have hP₁ := h₁.hasSliceLimit_perturbationTerm ht ht₁ hc₁ hG₁ hP hρ hA hβ₁ hlim₁ hC hd
    (SliceTerm.operator_mem_symmOps ht₁ hβ₁) fun _ _ =>
      SliceTerm.coeFn_operator_twistedValue ht₁ hβ₁
  have hP₂ : h₂.HasSliceLimit hf₂ he ht ht₂ (perturbationTerm P hA hC ht hd 0) 0 :=
    ⟨0, ⟨zero_mem_symmOps, fun v f u => by simp, fun z u _ => by simp⟩, by
      rw [sub_zero]
      exact hP'.isSmallFarOut (fun T hT => h₂.isBoundedCutoff_one_sub_step hc₂ hT) hG₂ hA hC ht hd⟩
  have h4 := IsProductEnd.HasSliceLimit.add h₂ hf₂ he ht ht₂ hB' hP₂
  rw [add_zero] at h4
  refine ⟨_, IsProductEnd.HasSliceLimit.add h₁ hf₁ he ht ht₁ hB hP₁, h4, ?_⟩
  rw [hD.eq hd (isLinearization_sliceDeriv ht hA hm hC hd), ContinuousLinearMap.add_comp,
    ← perturbationDeriv_eq_comp, ← add_assoc, ← hAB]
  simp [sliceDeriv]

end FurtherProofs.PropertyP
