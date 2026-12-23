/-
The spectral flow between a connection on a framed three-manifold and its transform.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceGauge

/-!
# The flow of a gauge transformation with a weight

On a closed framed three-manifold conjugation by a gauge transformation `g` carries the operator on
the slices with a connection to that with the transformed connection, also with a number added to
both, which removes their kernels.  The spectral flow between them is eight times the degree of `g`.

## Main definitions

* `FurtherProofs.PropertyP.weightedTerm`: the term of a connection with a number added.

## Main results

* `FurtherProofs.PropertyP.injective_weightedTerm`: operators without kernel.
* `FurtherProofs.PropertyP.boundedFlow_weightedTerm`: the flow.
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow InstantonFloer.Closed

/-- An operator has no kernel if an isometry carries it to an operator without kernel. -/
private theorem injective_of_intertwines_image {X 𝓗 : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {j T T' : X →L[ℝ] 𝓗}
    {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗}
    (h : Intertwines j T j T' U 0) (hj : Function.Injective j) (hT' : Function.Injective T') :
    Function.Injective T := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨a', h1, h2⟩ := h.map a
  rw [ha, _root_.zero_apply, add_zero, map_zero] at h2
  rw [(injective_iff_map_eq_zero _).1 hT' a' h2, map_zero] at h1
  exact hj ((U.injective (h1.symm.trans (map_zero U).symm)).trans (map_zero j).symm)

/-- Every function is twisted for a trivial group. -/
theorem IsTwist.apply_smul_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {G : Type*} [Group G] [Subsingleton G]
    [MulAction G M] {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {q : G → ℍ[ℝ]}
    (ht : IsTwist e q) (u : M → ℍ[ℝ]) (c : G) (x : M) : u (c • x) * q c = q c * u x := by
  obtain rfl : c = 1 := Subsingleton.elim _ _
  have h0 : q 1 ≠ 0 := ht.ne_zero 1
  have h1 : q 1 = 1 ∨ q 1 = -1 := by
    have h := ht.mul 1 1
    rw [mul_one] at h
    rcases h with h | h
    · exact .inl (mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm))
    · exact .inr (mul_left_cancel₀ h0 (by rw [mul_neg, mul_one, ← neg_eq_iff_eq_neg.2 h]))
  rw [one_smul]
  rcases h1 with h1 | h1 <;> simp [h1]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  {G : Type*} [Group G] [Subsingleton G] [MulAction G N] [Fintype G] {q : G → ℍ[ℝ]}
  {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o} {g : N → ℍ[ℝ]}
  {β β' : Fin 3 → N → ℍ[ℝ]}

/-- The term of a connection in the operator on the slices, with a number added. -/
def weightedTerm (ht : IsTwist e.toFun q) (hβ : IsConnection (𝓡 3) q β) (δ : ℝ) :
    ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)) :=
  connectionTerm ht e.isFrame hβ + δ • ContinuousLinearMap.id ℝ _

omit [T2Space N] [Subsingleton G] [Fintype G] in
theorem coeFn_weightedTerm (ht : IsTwist e.toFun q) (hβ : IsConnection (𝓡 3) q β) (δ : ℝ)
    (w : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun))) :
    (weightedTerm ht hβ δ w).1 =ᵐ[frameVolume e.toFun] fun y =>
      (sliceBracket β y + δ • ContinuousLinearMap.id ℝ FormSpace) (w.1 y) := by
  filter_upwards [coeFn_connectionTerm ht e.isFrame hβ w, Lp.coeFn_smul δ w.1,
    Lp.coeFn_add (connectionTerm ht e.isFrame hβ w).1 (δ • w.1)] with y h1 h2 h3
  refine h3.trans ?_
  rw [Pi.add_apply, h1, h2]
  rfl

/-- **The conjugation with a number added to the operators.** -/
theorem exists_intertwines_weightedTerm (ht : IsTwist e.toFun q)
    (hg : g ∈ InstantonFloer.Closed.gaugeGroup N)
    (hβ : IsConnection (𝓡 3) q β) (hβ' : IsConnection (𝓡 3) q β')
    (hββ' : β = gaugeTransform e.toFun g β') (δ : ℝ) :
    ∃ U : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)) ≃ₗᵢ[ℝ]
        ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)),
      (∀ w, (U w : Lp FormSpace 2 (frameVolume e.toFun)) =ᵐ[frameVolume e.toFun] fun x =>
        componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g x) (star (g x))) (w.1 x)) ∧
      Intertwines (twistedValue (twistForm q) imaginaryForms e.isFrame)
        (perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame)
          (sliceOperator ht e.isFrame) (weightedTerm ht hβ δ))
        (twistedValue (twistForm q) imaginaryForms e.isFrame)
        (perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame)
          (sliceOperator ht e.isFrame) (weightedTerm ht hβ' δ)) U 0 := by
  have h1 := coeFn_weightedTerm ht hβ δ
  have h2 := coeFn_weightedTerm ht hβ' δ
  have h3 := isTwistedField_conjugation hg fun c x => .inl (ht.apply_smul_mul g c x)
  refine exists_intertwines_field (K := weightedTerm ht hβ δ) (K' := weightedTerm ht hβ' δ) 
    ht (isGaugeField_slice hg) h3.1 h3.2 h1 h2 fun y v w => ?_
  have h4 : ∀ (B : FormSpace →L[ℝ] FormSpace) (v : FormSpace),
      (B + δ • ContinuousLinearMap.id ℝ FormSpace) v = B v + δ • v := fun B v => rfl
  rw [h4, h4, ← add_assoc, ← add_assoc, conjugation_jet e hg hββ']
  generalize componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y))) = F
  simp only [map_add, map_smul]

/-- The operator with the transformed connection has no kernel if the other has none. -/
theorem injective_weightedTerm (ht : IsTwist e.toFun q)
    (hg : g ∈ InstantonFloer.Closed.gaugeGroup N)
    (hβ : IsConnection (𝓡 3) q β) (hβ' : IsConnection (𝓡 3) q β')
    (hββ' : β = gaugeTransform e.toFun g β') {δ : ℝ}
    (h : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame)
      (sliceOperator ht e.isFrame) (weightedTerm ht hβ' δ))) :
    Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame)
      (sliceOperator ht e.isFrame) (weightedTerm ht hβ δ)) := by
  obtain ⟨U, -, hU⟩ := exists_intertwines_weightedTerm ht hg hβ hβ' hββ' δ
  exact injective_of_intertwines_image hU (compactResolvent_sliceOperator ht e.isFrame).injective h

/-- The flow on functions with imaginary values. -/
theorem boundedFlow_twistedDirac_of_subsingleton (ht : IsTwist e.toFun q)
    (hg : g ∈ InstantonFloer.Closed.gaugeGroup N)
    {K K' : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun))}
    (hK : K ∈ symmOps _) (hK' : K' ∈ symmOps _)
    {U : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)) ≃ₗᵢ[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun))}
    (hU : ∀ w, (U w : Lp FormSpace 2 (frameVolume e.toFun)) =ᵐ[frameVolume e.toFun] fun x =>
      componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g x) (star (g x))) (w.1 x))
    (hi : Intertwines (twistedValue (twistForm q) imaginaryForms e.isFrame)
      (perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame)
        (twistedDirac ht (isTwistedSymbol_sliceSymbol ht) e.isFrame) K)
      (twistedValue (twistForm q) imaginaryForms e.isFrame)
      (perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame)
        (twistedDirac ht (isTwistedSymbol_sliceSymbol ht) e.isFrame) K') U 0) :
    (boundedFlow (twistedValue (twistForm q) imaginaryForms e.isFrame)
      (twistedDirac ht (isTwistedSymbol_sliceSymbol ht) e.isFrame) K' K : ℝ) =
        8 * gaugeDegree e g := by
  rw [boundedFlow_twistedDirac_eq ht (isGaugeField_slice hg) (fun x v => forall_congr' fun i => by
    rw [componentMap_apply, ContinuousLinearMap.mulLeftRight_apply, re_mul_comm, ← mul_assoc,
      star_mul_of_mem_gaugeGroup hg, one_mul])
    (conjugation_smul hg fun c x => .inl (ht.apply_smul_mul g c x)) hK hK' hU hi,
    ← gaugeFlow_slice e hg, gaugeFlow]
  congr 2
  refine ContinuousLinearMap.ext fun v => ?_
  refine Submodule.starProjection_eq_self_iff.2 ((mem_twistedLp_iff fun c =>
    (ht.measurePreserving c).quasiMeasurePreserving).2 ⟨gaugeTerm_slice_mem hg v, fun c =>
      ae_of_all _ fun x => ?_⟩)
  obtain rfl : c = 1 := Subsingleton.elim _ _
  have hr := (isTwistedSymbol_sliceSymbol ht).source
  have h1 : ∀ w, twistForm q 1 w = w := fun w => by
    have h1 := hr.inv_apply_apply 1 w
    rwa [inv_one, ← hr.map_mul, mul_one] at h1
  rw [one_smul]
  exact (h1 _).symm

/-- **The flow from a connection to its transform** is eight times the degree. -/
theorem boundedFlow_weightedTerm (ht : IsTwist e.toFun q)
    (hg : g ∈ InstantonFloer.Closed.gaugeGroup N)
    (hβ : IsConnection (𝓡 3) q β) (hβ' : IsConnection (𝓡 3) q β')
    (hββ' : β = gaugeTransform e.toFun g β') (δ : ℝ) :
    (boundedFlow (twistedValue (twistForm q) imaginaryForms e.isFrame) (sliceOperator ht e.isFrame)
      (weightedTerm ht hβ' δ) (weightedTerm ht hβ δ) : ℝ) = 8 * gaugeDegree e g := by
  obtain ⟨U, hU, hi⟩ := exists_intertwines_weightedTerm ht hg hβ hβ' hββ' δ
  have hL := twistedField_mem_symmOps (memLp_top_sliceField e.isFrame)
    (isTwistedField_sliceField ht e.isFrame) (inner_sliceField e.isFrame)
  have hw : ∀ {γ : Fin 3 → N → ℍ[ℝ]} (hγ : IsConnection (𝓡 3) q γ),
      weightedTerm ht hγ δ ∈ symmOps _ := fun hγ =>
    add_mem_symmOps (connectionTerm_mem_symmOps ht e.isFrame hγ) fun v w =>
      (real_inner_smul_left v w δ).trans (real_inner_smul_right v w δ).symm
  exact boundedFlow_perturbed hi (boundedFlow_twistedDirac_of_subsingleton ht hg
    (add_mem_symmOps hL (hw hβ)) (add_mem_symmOps hL (hw hβ')) hU)

end FurtherProofs.PropertyP
