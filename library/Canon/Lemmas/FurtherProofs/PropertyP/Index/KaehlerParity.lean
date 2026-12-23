/-
The parity of the flow on the slices of a product end with half a turn.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.HalfTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceLeft

/-!
# The parity of the flow for slices with half a turn

Replace the terms of the operator on the slices of a product end which depend on the frame by a
number.  The parity of the flow from the result to the operator itself plus a number is computed for
slices with half a turn, like a circle times a surface: together with three fourths of the degree
of the function `u` of the half turn it is even.

The forms with imaginary values are the sum of three parts.  On the parts which are odd under the
square of the half turn the latter is a complex structure.  On the others half a turn and left
multiplication by the parallel function are one for the operator itself and for the transform by `u`
of the operator without the terms of the frame, and the flow to this transform is one fourth of the
degree.

## Main results

* `FurtherProofs.PropertyP.IsHalfTurn.exists_boundedFlow_add_eq`: the parity.
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow FarTopology.InstantonClosed InstantonFloer.Closed
open SeibergWitten (jetValue)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o} {n u f f' : N → ℍ[ℝ]}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {a b : G}
  {Z : Type*} [Group Z] [MulAction Z N] {q' : Z → ℍ[ℝ]} {z : Z}
  {L : FormSpace →L[ℝ] FormSpace} {p p' d : ℍ[ℝ]} {s t r r' : ℝ}
  (ht : IsTwist e.toFun q) (hz : IsTwist e.toFun q')

theorem part_sliceMul (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    (valuePart ht p p' s t ∘L groupPart ht a b r r') (sliceMul e v) =
      sliceMul e ((valuePart ht p p' s t ∘L groupPart ht a b r r') v) :=
  valuePart_groupPart_map ht (sliceMul e) (fun _ => translateMap_sliceMul ht fun y v =>
    (sliceField_componentMap _ y v).symm) (fun _ => translateMap_sliceMul ht fun _ _ => rfl) v

/-- The projections in the other order. -/
theorem groupPart_valuePart_sliceMul (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    groupPart ht a b r r' (valuePart ht p p' s t (sliceMul e v)) =
      sliceMul e (groupPart ht a b r r' (valuePart ht p p' s t v)) := by
  have h := part_sliceMul ht v (p := p) (p' := p') (s := s) (t := t) (a := a) (b := b) (r := r)
    (r' := r')
  rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, valuePart_groupPart,
    valuePart_groupPart] at h

/-- The flow on a sum of common eigenspaces. -/
theorem boundedFlow_eq_sum_part (hf : IsOddPair a b f f') (hp : p * p = -1) (hp' : p' * p' = -1)
    (hpp' : p' * p = -(p * p')) {s t r r' : Fin 3 → ℝ}
    (hsq : ∀ i, s i * s i = 1 ∧ t i * t i = 1 ∧ r i * r i = 1 ∧ r' i * r' i = 1)
    (horth : ∀ i k, i ≠ k → s i * s k = -1 ∨ t i * t k = -1)
    {P : Lp FormSpace 2 (frameVolume e.toFun) →L[ℝ] Lp FormSpace 2 (frameVolume e.toFun)}
    (hsum : ∀ w, P w = ∑ i, groupPart ht a b (r i) (r' i) (valuePart ht p p' (s i) (t i) w))
    {B B' : Lp FormSpace 2 (frameVolume e.toFun) →L[ℝ] Lp FormSpace 2 (frameVolume e.toFun)}
    (hB : B ∈ symmOps _) (hB' : B' ∈ symmOps _)
    (hQB : ∀ i v, (valuePart ht p p' (s i) (t i) ∘L groupPart ht a b (r i) (r' i)) (B v) =
      B ((valuePart ht p p' (s i) (t i) ∘L groupPart ht a b (r i) (r' i)) v))
    (hQB' : ∀ i v, (valuePart ht p p' (s i) (t i) ∘L groupPart ht a b (r i) (r' i)) (B' v) =
      B' ((valuePart ht p p' (s i) (t i) ∘L groupPart ht a b (r i) (r' i)) v)) :
    boundedFlow (jetValue e.isFrame FormSpace) (diracL e.isFrame sliceSymbol _ isFrameChange_one) 0
        (P ∘L B') -
      boundedFlow (jetValue e.isFrame FormSpace)
        (diracL e.isFrame sliceSymbol _ isFrameChange_one) 0 (P ∘L B) =
      ∑ i, boundedFlow (jetValue e.isFrame FormSpace)
        (diracL e.isFrame sliceSymbol _ isFrameChange_one)
          ((valuePart ht p p' (s i) (t i) ∘L groupPart ht a b (r i) (r' i)) ∘L B)
            ((valuePart ht p p' (s i) (t i) ∘L groupPart ht a b (r i) (r' i)) ∘L B') := by
  have := completeSpace_frameSobolevJets (V := FormSpace) e.isFrame
  refine boundedFlow_sub_eq_sum (Q := fun i => valuePart ht p p' (s i) (t i) ∘L
    groupPart ht a b (r i) (r' i)) (fun i => (reduces_valuePart ht hp hp' hpp' (hsq i).1
      (hsq i).2.1).comp (reduces_groupPart ht hf (hsq i).2.2.1 (hsq i).2.2.2)
        (valuePart_groupPart ht)) (fun i k hik v => ?_) (fun v => (hsum v).trans
          (Finset.sum_congr rfl fun i _ => (valuePart_groupPart ht _).symm))
    (compactResolvent_diracL isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one) hB hB' hQB
    hQB'
  have h2 := translateMap_valuePart ht hp hp' hpp' (hsq k).1 (hsq k).2.1
    (groupPart ht a b (r k) (r' k) v)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, valuePart_groupPart,
    valuePart_eq_zero ht h2.1 h2.2 (horth i k hik), map_zero]

/-- Integers with the parities of the flows on the three eigenspaces. -/
private theorem exists_sum_add_eq {F m : Fin 3 → ℤ} {r : Fin 3 → ℝ} {d : ℝ}
    (hr : ∀ i, r i = 1 ∨ r i = -1) (hrr : r 0 * r 1 = r 2) (hm : ∀ i, 4 * (m i : ℝ) = -d)
    (h1 : ∀ i, r i = -1 → Even (F i)) (h2 : ∀ i, r i = 1 → Even (F i + m i)) :
    ∃ k : ℤ, ((∑ i, F i : ℤ) : ℝ) + 3 / 4 * d = 2 * k := by
  have h3 : ∀ i, m i = m 0 := fun i => by
    have h4 := (hm i).trans (hm 0).symm
    exact_mod_cast mul_left_cancel₀ four_ne_zero h4
  have h4 : Even (F 0 + F 1 + F 2 - 3 * m 0) := by
    have h5 := h2 0
    have h6 := h2 1
    have h7 := h2 2
    rw [h3 1] at h6
    rw [h3 2] at h7
    rcases hr 0 with a0 | a0 <;> rcases hr 1 with a1 | a1 <;> rw [a0, a1] at hrr <;> norm_num at hrr
    · have e0 := h5 a0
      have e1 := h6 a1
      have e2 := h7 hrr.symm
      grind
    · have e0 := h5 a0
      have e1 := h1 1 a1
      have e2 := h1 2 hrr.symm
      grind
    · have e0 := h1 0 a0
      have e1 := h6 a1
      have e2 := h1 2 hrr.symm
      grind
    · have e0 := h1 0 a0
      have e1 := h1 1 a1
      have e2 := h7 hrr.symm
      grind
  obtain ⟨k, hk⟩ := h4
  refine ⟨k, ?_⟩
  have h5 := congrArg (Int.cast : ℤ → ℝ) hk
  have h6 := hm 0
  rw [Fin.sum_univ_three]
  push_cast at h5 ⊢
  linarith

section Twisted

variable [Fintype G]

/-- The flow on the twisted forms of a term on all forms. -/
theorem boundedFlow_twistedDirac_zero
    {K : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun))}
    {B : Lp FormSpace 2 (frameVolume e.toFun) →L[ℝ] Lp FormSpace 2 (frameVolume e.toFun)}
    (hB : B ∈ symmOps _) (hKB : ∀ v, (K v).1 = B v.1)
    (hPB : ∀ v, (twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection
      (B v) =
        B ((twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection v)) :
    boundedFlow (twistedValue (twistForm q) imaginaryForms e.isFrame)
      (twistedDirac ht (isTwistedSymbol_sliceSymbol ht) e.isFrame) 0 K =
        boundedFlow (jetValue e.isFrame FormSpace)
          (diracL e.isFrame sliceSymbol _ isFrameChange_one) 0
          ((twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection ∘L
            B) := by
  have := completeSpace_frameSobolevJets (V := FormSpace) e.isFrame
  have hs := isTwistedSymbol_sliceSymbol (q := q) ht
  exact (isReducing_diracL ht hs isCliffordSystem_sliceSymbol e.isFrame).boundedFlow_eq
    (compactResolvent_diracL isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one)
    (mem_twistedJets_iff ht hs.source) (fun _ => rfl) (coe_twistedDirac ht hs e.isFrame) hB hPB hKB

/-- The flow on the slices from the flows of terms on all forms. -/
theorem boundedFlow_sliceOperator_eq
    {K K' : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun))}
    (hK : K ∈ symmOps _) (hK' : K' ∈ symmOps _)
    {B B' : Lp FormSpace 2 (frameVolume e.toFun) →L[ℝ] Lp FormSpace 2 (frameVolume e.toFun)}
    (hB : B ∈ symmOps _) (hB' : B' ∈ symmOps _)
    (hKB : ∀ v, sliceMul e v.1 + (K v).1 = B v.1) (hKB' : ∀ v, sliceMul e v.1 + (K' v).1 = B' v.1)
    (hPB : ∀ v, (twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection
      (B v) = B ((twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection v))
    (hPB' : ∀ v, (twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection
      (B' v) =
        B' ((twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection v)) :
    boundedFlow (twistedValue (twistForm q) imaginaryForms e.isFrame) (sliceOperator ht e.isFrame)
      K K' =
        boundedFlow (jetValue e.isFrame FormSpace)
          (diracL e.isFrame sliceSymbol _ isFrameChange_one) 0
          ((twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection ∘L B') -
        boundedFlow (jetValue e.isFrame FormSpace)
          (diracL e.isFrame sliceSymbol _ isFrameChange_one) 0
          ((twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection ∘L
            B) := by
  have := completeSpace_frameSobolevJets (V := FormSpace) e.isFrame
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms e.isFrame) :=
    (isClosed_twistedJets e.isFrame imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  let L : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)) :=
    twistedField (frameVolume e.toFun) (sliceField e.isFrame) (memLp_top_sliceField e.isFrame)
      (isTwistedField_sliceField ht e.isFrame)
  have hL : L ∈ symmOps _ := twistedField_mem_symmOps (memLp_top_sliceField e.isFrame)
    (isTwistedField_sliceField ht e.isFrame) (inner_sliceField e.isFrame)
  rw [← boundedFlow_twistedDirac_zero ht (K := L + K) hB hKB hPB,
    ← boundedFlow_twistedDirac_zero ht (K := L + K') hB' hKB' hPB']
  exact (boundedFlow_perturbed_eq _ _ L K K').trans (eq_sub_of_add_eq' (boundedFlow_add
    (compactResolvent_twistedDirac ht (isTwistedSymbol_sliceSymbol ht) isCliffordSystem_sliceSymbol
      e.isFrame) zero_mem_symmOps (add_mem_symmOps hL hK) (add_mem_symmOps hL hK')))

omit [T2Space N] [Fintype G] in
/-- Without the terms of the frame a number is left. -/
theorem sliceMul_add_leftField (ε : ℝ)
    (hk : MemLp (leftField e.isFrame ε 0) ∞ (frameVolume e.toFun))
    (hkr : IsTwistedField (leftField e.isFrame ε 0) (twistForm q) imaginaryForms (twistForm q)
      imaginaryForms) (v : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun))) :
    sliceMul e v.1 + (twistedField (frameVolume e.toFun) _ hk hkr v).1 =
      (ε • ContinuousLinearMap.id ℝ (Lp FormSpace 2 (frameVolume e.toFun))) v.1 := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (sliceMul e v.1) (twistedField (frameVolume e.toFun) _ hk hkr v).1,
    coeFn_sliceMul e v.1, coeFn_twistedField hk hkr v, Lp.coeFn_smul ε v.1] with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h4.symm)
  rw [Pi.add_apply, h2, h3, leftField_apply, Pi.smul_apply]
  simp [isBoundedLinearMap_formLeft.toIsLinearMap.map_zero]

/-- The flow on the slices to a number. -/
theorem boundedFlow_leftField_eq (ε δ : ℝ)
    (hk : MemLp (leftField e.isFrame ε 0) ∞ (frameVolume e.toFun))
    (hkr : IsTwistedField (leftField e.isFrame ε 0) (twistForm q) imaginaryForms (twistForm q)
      imaginaryForms)
    (hS : ∀ v, (twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection
      (sliceMul e v) = sliceMul e ((twistedLp (twistForm q) imaginaryForms 2
        (frameVolume e.toFun)).starProjection v)) :
    boundedFlow (twistedValue (twistForm q) imaginaryForms e.isFrame)
      (sliceOperator ht e.isFrame) (twistedField (frameVolume e.toFun) _ hk hkr)
        (δ • .id ℝ ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun))) =
        boundedFlow (jetValue e.isFrame FormSpace)
          (diracL e.isFrame sliceSymbol _ isFrameChange_one) 0
          ((twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection ∘L
            (sliceMul e + δ • .id ℝ _)) -
        boundedFlow (jetValue e.isFrame FormSpace)
          (diracL e.isFrame sliceSymbol _ isFrameChange_one) 0
          ((twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection ∘L
            (ε • .id ℝ _)) := by
  have h1 := smul_id_mem_symmOps
    (𝓗 := ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun))) δ
  have h2 := add_mem_symmOps (sliceMul_mem_symmOps e) (smul_id_mem_symmOps δ)
  exact boundedFlow_sliceOperator_eq ht (twistedField_mem_symmOps hk hkr (inner_leftField
    fun _ _ => rfl)) h1 (smul_id_mem_symmOps ε) h2 (sliceMul_add_leftField ε hk hkr)
        (fun _ => rfl) (map_smul_id _ ε) (map_add_smul_id hS δ)

end Twisted

namespace IsHalfTurn

variable (h : IsHalfTurn e a z n u d)
include h

omit [T2Space N] in
theorem part_translateMap (hL : ∀ p v, turnValues p (L v) = L (turnValues p v))
    (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    (valuePart ht p p' s t ∘L groupPart ht a b r r') (translateMap hz L z v) =
      translateMap hz L z ((valuePart ht p p' s t ∘L groupPart ht a b r r') v) :=
  valuePart_groupPart_map ht (translateMap hz L z) (fun p => translateMap_comm_of_smul ht hz
    (fun y => by rw [one_smul, one_smul]) (hL p))
      (fun g => translateMap_comm_of_smul ht hz (h.comm g) fun _ => rfl) v

omit [T2Space N] in
theorem part_gaugeIsometry (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    (valuePart ht p p' s t ∘L groupPart ht a b r r')
      (gaugeIsometry e.isFrame (isGaugeField_formLeft (star_mem_gaugeGroup h.mem)) v) =
        gaugeIsometry e.isFrame (isGaugeField_formLeft (star_mem_gaugeGroup h.mem))
          ((valuePart ht p p' s t ∘L groupPart ht a b r r') v) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    groupPart_gaugeIsometry ht (star_mem_gaugeGroup h.mem) fun g y => by rw [h.smul],
    valuePart_gaugeIsometry ht (star_mem_gaugeGroup h.mem)]

section Part

variable (hf : IsOddPair a b f f') (hp : p * p = -1) (hp' : p' * p' = -1)
  (hpp' : p' * p = -(p * p')) (hs : s * s = 1) (ht1 : t * t = 1) (hr' : r' * r' = 1)
include hz hf hp hp' hpp' hs ht1 hr'

/-- **The flow on the odd parts** is even. -/
theorem even_boundedFlow_odd (hr : r = -1) (ε δ : ℝ) :
    Even (boundedFlow (jetValue e.isFrame FormSpace)
      (diracL e.isFrame sliceSymbol _ isFrameChange_one)
        ((valuePart ht p p' s t ∘L groupPart ht a b r r') ∘L (ε • .id ℝ _))
          ((valuePart ht p p' s t ∘L groupPart ht a b r r') ∘L (sliceMul e + δ • .id ℝ _))) :=
  even_boundedFlow_part ht hf hp hp' hpp' hs ht1 (by rw [hr]; norm_num) hr' (c := 1)
    (by rw [hr]; norm_num) (smul_id_mem_symmOps ε)
    (add_mem_symmOps (sliceMul_mem_symmOps e) (smul_id_mem_symmOps δ))
    (map_smul_id _ ε) (map_add_smul_id (part_sliceMul ht) δ)
    (h.part_translateMap ht hz fun _ _ => rfl)
    (translateMap_half ht hz h.smul_smul (L := .id ℝ _) fun v => (one_smul ℝ v).symm)
    (exists_diracL_translateMap hz (L := .id ℝ _) (fun _ _ => rfl) fun v =>
      (map_smul_id _ ε v).symm)
    (exists_diracL_translateMap hz (L := .id ℝ _) (fun _ _ => rfl) fun v =>
      (map_add_smul_id (translateMap_sliceMul hz fun _ _ => rfl) δ v).symm)

/-- The flow between numbers on the even parts is even. -/
theorem even_boundedFlow_smul (hr : r = 1) (ε : ℝ) :
    Even (boundedFlow (jetValue e.isFrame FormSpace)
      (diracL e.isFrame sliceSymbol _ isFrameChange_one)
        ((valuePart ht p p' s t ∘L groupPart ht a b r r') ∘L (ε • .id ℝ _)) 0) := by
  have h0 : (valuePart ht p p' s t ∘L groupPart ht a b r r') ∘L ((0 : ℝ) • .id ℝ _) = 0 := by
    rw [zero_smul, ContinuousLinearMap.comp_zero]
  rw [← h0]
  exact even_boundedFlow_part ht hf hp hp' hpp' hs ht1 (by rw [hr]; norm_num) hr' (c := -1)
    (by rw [hr]; norm_num) (smul_id_mem_symmOps ε) (smul_id_mem_symmOps 0) (map_smul_id _ ε)
    (map_smul_id _ 0) (h.part_translateMap ht hz fun _ _ => componentMap_formLeft _ _ _)
    (translateMap_half ht hz h.smul_smul h.formLeft_formLeft_self)
    (exists_diracL_translateMap hz (fun k v => deformationSymbol_formLeft d k.succ v) fun v =>
      (map_smul_id _ ε v).symm)
    (exists_diracL_translateMap hz (fun k v => deformationSymbol_formLeft d k.succ v) fun v =>
      (map_smul_id _ 0 v).symm)

/-- The flow from the transform by `u` on the even parts is even. -/
theorem even_boundedFlow_gaugeTerm (hr : r = 1) (δ : ℝ) :
    Even (boundedFlow (jetValue e.isFrame FormSpace)
      (diracL e.isFrame sliceSymbol _ isFrameChange_one)
        ((valuePart ht p p' s t ∘L groupPart ht a b r r') ∘L
          gaugeTerm e.isFrame isFrameChange_one (isGaugeField_formLeft (star_mem_gaugeGroup h.mem)))
          ((valuePart ht p p' s t ∘L groupPart ht a b r r') ∘L (sliceMul e + δ • .id ℝ _))) := by
  have := completeSpace_frameSobolevJets (V := FormSpace) e.isFrame
  have hrr : r * r = 1 := by rw [hr]; norm_num
  refine ((reduces_valuePart ht hp hp' hpp' hs ht1).comp (reduces_groupPart ht hf hrr hr')
    (valuePart_groupPart ht)).even_boundedFlow_of_conj (compactResolvent_diracL
      isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one) (intertwines_fieldIsometry
        isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one _) (h.part_gaugeIsometry ht)
    (add_mem_symmOps (sliceMul_mem_symmOps e) (smul_id_mem_symmOps δ))
    (map_add_smul_id (part_sliceMul ht) δ) (S := translateMap hz (formLeft d) z)
    (R := (gaugeIsometry e.isFrame
      (isGaugeField_formLeft h.left_mem)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        translateMap hz (.id ℝ _) z) (h.gaugeIsometry_star hz)
    (exists_diracL_groupMap hz (r := fun _ => formLeft d)
      (fun k _ v => deformationSymbol_formLeft d k.succ v) z)
    (h.part_translateMap ht hz fun _ _ => componentMap_formLeft _ _ _)
    (fun v => (translateMap_half ht hz h.smul_smul h.formLeft_formLeft_self v).trans
      (neg_one_smul ℝ _))
    (isValueInvolution_id.isInvolution ht hf.mul_self_left).apply_apply
    (translateMap_gaugeIsometry_comm ht _ (L := .id ℝ _) (g := a) fun x v => by rw [h.smul]; rfl)
    (fun v => ?_) (h.exists_diracL hz δ)
  rw [ContinuousLinearMap.comp_apply, valuePart_groupPart, translateMap_groupPart ht hf hrr, hr,
    one_smul]

/-- **The flow on the even parts** has the parity of that to the transform by `u`. -/
theorem even_boundedFlow_even (hr : r = 1) (ε δ : ℝ) :
    Even (boundedFlow (jetValue e.isFrame FormSpace)
      (diracL e.isFrame sliceSymbol _ isFrameChange_one)
        ((valuePart ht p p' s t ∘L groupPart ht a b r r') ∘L (ε • .id ℝ _))
          ((valuePart ht p p' s t ∘L groupPart ht a b r r') ∘L (sliceMul e + δ • .id ℝ _)) +
      boundedFlow (jetValue e.isFrame FormSpace)
        (diracL e.isFrame sliceSymbol _ isFrameChange_one) 0
          ((valuePart ht p p' s t ∘L groupPart ht a b r r') ∘L gaugeTerm e.isFrame isFrameChange_one
            (isGaugeField_formLeft (star_mem_gaugeGroup h.mem)))) := by
  have := completeSpace_frameSobolevJets (V := FormSpace) e.isFrame
  exact ((reduces_valuePart ht hp hp' hpp' hs ht1).comp (reduces_groupPart ht hf
    (by rw [hr]; norm_num) hr') (valuePart_groupPart ht)).even_boundedFlow_add
      (compactResolvent_diracL isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one)
    (intertwines_fieldIsometry isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one _)
    (h.part_gaugeIsometry ht) (smul_id_mem_symmOps ε) (map_smul_id _ ε)
    (add_mem_symmOps (sliceMul_mem_symmOps e) (smul_id_mem_symmOps δ))
    (map_add_smul_id (part_sliceMul ht) δ)
    (h.even_boundedFlow_smul ht hz hf hp hp' hpp' hs ht1 hr' hr ε)
    (h.even_boundedFlow_gaugeTerm ht hz hf hp hp' hpp' hs ht1 hr' hr δ)

omit hz in
/-- The flow on each part to the transform by `u` is one fourth of the degree. -/
theorem four_mul_boundedFlow_part (hr : r * r = 1) :
    4 * (boundedFlow (jetValue e.isFrame FormSpace)
      (diracL e.isFrame sliceSymbol _ isFrameChange_one) 0
        ((valuePart ht p p' s t ∘L groupPart ht a b r r') ∘L gaugeTerm e.isFrame isFrameChange_one
          (isGaugeField_formLeft (star_mem_gaugeGroup h.mem))) : ℝ) = -gaugeDegree e u := by
  have h1 := gaugeFlow_formLeft_eq_mul ht hf (star_mem_gaugeGroup h.mem)
    (fun g y => by rw [h.smul]) hp hp' hpp' hs ht1 hr hr'
  have h2 : IsGaugeField (I := 𝓡 3) sliceSymbol (fun x => formLeft (star (u x)))
      (fun x => formLeft (u x)) := by
    simpa only [star_star] using isGaugeField_formLeft (star_mem_gaugeGroup h.mem)
  have h3 := gaugeFlow_inv isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one
    (isGaugeField_formLeft h.mem) h2
  rw [gaugeFlow_congr isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one h2
    (isGaugeField_formLeft (star_mem_gaugeGroup h.mem)) fun _ _ => rfl, h1] at h3
  have h4 := congrArg (Int.cast : ℤ → ℝ) h3
  push_cast [gaugeFlow_formLeft e h.mem] at h4
  linarith

end Part

include hz in
/-- The parity of the sum of the flows on the three parts. -/
theorem exists_sum_boundedFlow_part_eq (hf : IsOddPair a b f f') (hp : p * p = -1)
    (hp' : p' * p' = -1) (hpp' : p' * p = -(p * p')) {s t r r' : Fin 3 → ℝ}
    (hsq : ∀ i, s i * s i = 1 ∧ t i * t i = 1 ∧ r i * r i = 1 ∧ r' i * r' i = 1)
    (hrr : r 0 * r 1 = r 2) (ε δ : ℝ) :
    ∃ k : ℤ, ((∑ i, boundedFlow (jetValue e.isFrame FormSpace)
      (diracL e.isFrame sliceSymbol _ isFrameChange_one)
        ((valuePart ht p p' (s i) (t i) ∘L groupPart ht a b (r i) (r' i)) ∘L (ε • .id ℝ _))
          ((valuePart ht p p' (s i) (t i) ∘L groupPart ht a b (r i) (r' i)) ∘L
            (sliceMul e + δ • .id ℝ _)) : ℤ) : ℝ) + 3 / 4 * gaugeDegree e u = 2 * k := by
  have h1 := fun i => h.four_mul_boundedFlow_part ht hf hp hp' hpp' (hsq i).1 (hsq i).2.1
    (hsq i).2.2.2 (hsq i).2.2.1
  have h2 := fun i (hi : r i = -1) => h.even_boundedFlow_odd ht hz hf hp hp' hpp' (hsq i).1
    (hsq i).2.1 (hsq i).2.2.2 hi ε δ
  have h3 := fun i (hi : r i = 1) => h.even_boundedFlow_even ht hz hf hp hp' hpp' (hsq i).1
    (hsq i).2.1 (hsq i).2.2.2 hi ε δ
  exact exists_sum_add_eq (fun i => mul_self_eq_one_iff.1 (hsq i).2.2.1) hrr h1 h2 h3

include hz in
/-- **The parity of the flow on the slices** from the operator without the terms of the frame to the
operator with a number. -/
theorem exists_boundedFlow_add_eq [Fintype G] (hf : IsOddPair a b f f') (ε δ : ℝ)
    (hk : MemLp (leftField e.isFrame ε 0) ∞ (frameVolume e.toFun))
    (hkr : IsTwistedField (leftField e.isFrame ε 0) (twistForm q) imaginaryForms (twistForm q)
      imaginaryForms) :
    ∃ k : ℤ, (boundedFlow (twistedValue (twistForm q) imaginaryForms e.isFrame)
      (sliceOperator ht e.isFrame) (twistedField (frameVolume e.toFun) _ hk hkr)
        (δ • .id ℝ ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun))) : ℝ) +
          3 / 4 * gaugeDegree e u = 2 * k := by
  obtain ⟨p, p', s, t, r, r', hp, hp', hpp', hsq, horth, hrr, hsum⟩ :=
    exists_starProjection_eq_sum ht hf (isTwistedSymbol_sliceSymbol ht).source
  have h1 := boundedFlow_eq_sum_part ht hf hp hp' hpp' hsq horth hsum (smul_id_mem_symmOps ε)
    (add_mem_symmOps (sliceMul_mem_symmOps e) (smul_id_mem_symmOps δ)) (fun i => map_smul_id _ ε)
      fun i => map_add_smul_id (part_sliceMul ht) δ
  have h2 : ∀ v, (twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection
      (sliceMul e v) = sliceMul e ((twistedLp (twistForm q) imaginaryForms 2
        (frameVolume e.toFun)).starProjection v) := fun v => by
    rw [hsum, hsum, map_sum]
    exact Finset.sum_congr rfl fun i _ => groupPart_valuePart_sliceMul ht v
  obtain ⟨k, hk'⟩ := h.exists_sum_boundedFlow_part_eq ht hz hf hp hp' hpp' hsq hrr ε δ
  rw [← h1, ← boundedFlow_leftField_eq ht ε δ hk hkr h2] at hk'
  exact ⟨k, hk'⟩

end IsHalfTurn

end FurtherProofs.PropertyP
