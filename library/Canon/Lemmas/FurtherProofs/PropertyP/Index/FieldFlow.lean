/-
The spectral flow of left multiplications of the form part.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EigenParts
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceGauge

/-!
# The flow of left multiplications of the form part

On a closed framed three-manifold with a free action of a Klein four-group let `u` be an invariant
function with values in the unit quaternions.  Left multiplication of the form part by `u` preserves
the twisted forms with imaginary values, and the spectral flow from an operator there to its
transform is three fourths of the degree of `u`.  On all forms it is four times the degree, and the
twisted ones are three of sixteen parts with the same flow.

## Main definitions

* `FurtherProofs.PropertyP.formSwap`: the exchange of the form part and the values.

## Main results

* `FurtherProofs.PropertyP.gaugeFlow_formLeft`: the flow on all forms.
* `FurtherProofs.PropertyP.boundedFlow_formLeft`: the flow on the twisted forms.
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow FarTopology.InstantonClosed InstantonFloer.Closed
open SeibergWitten (jetValue)

section Swap

/-- The exchange of the quaternions of the form part and of the values. -/
private def swapMap (a : FormSpace) : FormSpace :=
  (1 / 2 : ℝ) • WithLp.toLp 2
    ![a 0 + unitI * a 1 + unitJ * a 2 + unitI * (unitJ * a 3),
      a 1 - unitI * a 0 - unitJ * a 3 + unitI * (unitJ * a 2),
      a 2 + unitI * a 3 - unitJ * a 0 - unitI * (unitJ * a 1),
      a 3 - unitI * a 2 + unitJ * a 1 - unitI * (unitJ * a 0)]

private theorem unitI_mul (x : ℍ[ℝ]) : unitI * (unitI * x) = -x := by
  rw [← mul_assoc, unitI_mul_self, neg_one_mul]

private theorem unitJ_mul (x : ℍ[ℝ]) : unitJ * (unitJ * x) = -x := by
  rw [← mul_assoc, unitJ_mul_self, neg_one_mul]

private theorem unitJ_mul_unitI_mul (x : ℍ[ℝ]) :
    unitJ * (unitI * x) = -(unitI * (unitJ * x)) := by
  rw [← mul_assoc, unitJ_mul_unitI, neg_mul, mul_assoc]

private theorem swapMap_swapMap (a : FormSpace) : swapMap (swapMap a) = a := by
  ext l : 1
  fin_cases l <;>
    simp [swapMap, mul_add, mul_sub, unitI_mul, unitJ_mul, unitJ_mul_unitI_mul] <;> module

private theorem norm_swapMap (a : FormSpace) : ‖swapMap a‖ = ‖a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Fin.sum_univ_four]
  simp [swapMap]
  simp [unitI, unitJ]
  ring

/-- **The exchange of the form part and of the values**, an isometry. -/
def formSwap : FormSpace ≃ₗᵢ[ℝ] FormSpace where
  toFun := swapMap
  invFun := swapMap
  map_add' a b := by
    ext l : 1
    fin_cases l <;> simp [swapMap, mul_add] <;> module
  map_smul' c a := by
    ext l : 1
    fin_cases l <;> simp [swapMap] <;> module
  left_inv := swapMap_swapMap
  right_inv := swapMap_swapMap
  norm_map' := norm_swapMap

theorem sliceSymbol_formSwap (k : Fin 3) (a : FormSpace) :
    sliceSymbol k (formSwap a) = formSwap (sliceSymbol k a) := by
  show sliceSymbol k (swapMap a) = swapMap (sliceSymbol k a)
  rw [sliceSymbol_eq, sliceSymbol_eq]
  ext l : 1
  fin_cases k <;> fin_cases l <;> simp [swapMap] <;> module

/-- It carries left multiplications of the values to those of the form part. -/
theorem formLeft_formSwap (s : ℍ[ℝ]) (a : FormSpace) :
    formLeft s (formSwap a) = formSwap (componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] s) a) := by
  show formLeft s (swapMap a) = swapMap (componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] s) a)
  have h4 : ∀ x, s * x = s.re • x + s.imI • (unitI * x) + s.imJ • (unitJ * x) +
      s.imK • (unitI * (unitJ * x)) := fun x => by
    ext <;> simp <;> simp [unitI, unitJ] <;> ring
  ext l : 1
  fin_cases l <;>
    simp [swapMap, formLeft, h4, mul_add, unitI_mul, unitJ_mul, unitJ_mul_unitI_mul] <;> module

theorem componentMap_formLeft (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (s : ℍ[ℝ]) (v : FormSpace) :
    componentMap L (formLeft s v) = formLeft s (componentMap L v) := by
  have h : ∀ w, componentMap L w = mapForm L w := fun w => by ext i : 1; simp
  rw [h, h, mapForm_formLeft]

end Swap

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o}
  {u f f' : N → ℍ[ℝ]} {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {g a b : G}
  {L : FormSpace →L[ℝ] FormSpace} {p p' : ℍ[ℝ]} {s t r r' : ℝ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- Left multiplication of the values by a gauge transformation commutes with the symbol. -/
theorem isGaugeField_values (hf : f ∈ InstantonFloer.Closed.gaugeGroup N) :
    IsGaugeField (I := 𝓡 3) sliceSymbol
      (fun x => componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] (f x)))
      (fun x => componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] (star (f x)))) := by
  have h := isGaugeField_leftMul hf
  exact ⟨h.smooth, h.smooth', h.norm_map, h.apply_inv, fun x k v =>
    (sliceSymbol_componentMap _ k v).symm⟩

variable [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]

variable (e) in
/-- **The flow of a left multiplication of the form part** is four times the degree. -/
theorem gaugeFlow_formLeft (hu : u ∈ InstantonFloer.Closed.gaugeGroup N) :
    (gaugeFlow e.isFrame isFrameChange_one (isGaugeField_formLeft hu) : ℝ) =
      4 * gaugeDegree e u := by
  rw [gaugeFlow_eq_of_const e isCliffordSystem_hessianSymbol isCliffordSystem_sliceSymbol
    (zeroFlip.trans formSwap) (fun k v => ?_) (isGaugeField_leftMul hu) (isGaugeField_formLeft hu)
    fun x v => ?_, ← leftFlow_eq_mul_gaugeDegree e hu, leftFlow]
  · exact (sliceSymbol_formSwap k _).trans (congrArg formSwap (sliceSymbol_zeroFlip k v))
  · refine (formLeft_formSwap _ _).trans (congrArg formSwap ?_)
    ext i : 1
    fin_cases i <;> simp [zeroFlip]

variable (ht : IsTwist e.toFun q)

omit [T2Space N] in
/-- The group and constant maps of the values carry fields along up to a factor. -/
theorem translateMap_gaugeIsometry {F F' : N → FormSpace →L[ℝ] FormSpace}
    (hF : IsGaugeField (I := 𝓡 3) sliceSymbol F F') {c : ℝ}
    (h : ∀ x v, L (F (g • x) v) = c • F x (L v)) (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    translateMap ht L g (gaugeIsometry e.isFrame hF v) =
      c • gaugeIsometry e.isFrame hF (translateMap ht L g v) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateMap ht (L := L) (g := g) (gaugeIsometry e.isFrame hF v),
    (ht.measurePreserving g).quasiMeasurePreserving.ae (coeFn_gaugeIsometry e.isFrame hF v),
    Lp.coeFn_smul c (gaugeIsometry e.isFrame hF (translateMap ht L g v)),
    coeFn_gaugeIsometry e.isFrame hF (translateMap ht L g v),
    coeFn_translateMap ht (L := L) (g := g) v] with x h1 h2 h3 h4 h5
  rw [h1, h2, h, h3, Pi.smul_apply, h4, h5]

omit [T2Space N] in
theorem translateMap_gaugeIsometry_comm {F F' : N → FormSpace →L[ℝ] FormSpace}
    (hF : IsGaugeField (I := 𝓡 3) sliceSymbol F F') (h : ∀ x v, L (F (g • x) v) = F x (L v))
    (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    translateMap ht L g (gaugeIsometry e.isFrame hF v) =
      gaugeIsometry e.isFrame hF (translateMap ht L g v) := by
  rw [translateMap_gaugeIsometry ht hF (c := 1) (fun x v => by rw [h, one_smul]), one_smul]

omit [T2Space N] in
theorem translateMap_gaugeIsometry_anticomm {F F' : N → FormSpace →L[ℝ] FormSpace}
    (hF : IsGaugeField (I := 𝓡 3) sliceSymbol F F') (h : ∀ x v, L (F (g • x) v) = -F x (L v))
    (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    translateMap ht L g (gaugeIsometry e.isFrame hF v) =
      -gaugeIsometry e.isFrame hF (translateMap ht L g v) := by
  rw [translateMap_gaugeIsometry ht hF (c := -1) (fun x v => by rw [h, neg_one_smul]),
    neg_one_smul]

omit [T2Space N] in
theorem groupPart_gaugeIsometry (hu : u ∈ InstantonFloer.Closed.gaugeGroup N)
    (huG : ∀ (c : G) (x : N), u (c • x) = u x) (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    groupPart ht a b r r' (gaugeIsometry e.isFrame (isGaugeField_formLeft hu) v) =
      gaugeIsometry e.isFrame (isGaugeField_formLeft hu) (groupPart ht a b r r' v) := by
  have h := fun g => translateMap_gaugeIsometry_comm ht (isGaugeField_formLeft hu) (L := .id ℝ _)
    (g := g) fun x v => by rw [huG]; rfl
  rw [groupPart, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    signPart_map _ (h a), signPart_map _ (h b)]

/-- **The flow on common eigenspaces of the group** is one fourth. -/
theorem gaugeFlow_formLeft_eq (hf : IsOddPair a b f f')
    (hu : u ∈ InstantonFloer.Closed.gaugeGroup N) (huG : ∀ (c : G) (x : N), u (c • x) = u x)
    (hr : r * r = 1) (hr' : r' * r' = 1) :
    gaugeFlow e.isFrame isFrameChange_one (isGaugeField_formLeft hu) =
      4 * boundedFlow (jetValue e.isFrame FormSpace)
        (diracL e.isFrame sliceSymbol _ isFrameChange_one) 0
        (groupPart ht a b r r' ∘L
          gaugeTerm e.isFrame isFrameChange_one (isGaugeField_formLeft hu)) := by
  have := completeSpace_frameSobolevJets (V := FormSpace) e.isFrame
  have hT := compactResolvent_diracL isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one
  have hA := isValueInvolution_id.isInvolution ht hf.mul_self_left
  have hB := isValueInvolution_id.isInvolution ht hf.mul_self_right
  have hU := isGaugeField_formLeft hu
  have hV₁ := isGaugeField_values hf.left_mem
  have hV₂ := isGaugeField_values hf.right_mem
  have hi := intertwines_fieldIsometry isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one hU
  have hAU := fun g => translateMap_gaugeIsometry_comm ht hU (L := .id ℝ _) (g := g)
    fun x v => by rw [huG]; rfl
  have hUV : ∀ {f : N → ℍ[ℝ]} (hf : f ∈ InstantonFloer.Closed.gaugeGroup N) v,
      gaugeIsometry e.isFrame hU (gaugeIsometry e.isFrame (isGaugeField_values hf) v) =
        gaugeIsometry e.isFrame (isGaugeField_values hf) (gaugeIsometry e.isFrame hU v) := fun hf =>
    gaugeIsometry_comm _ _ fun x v => (componentMap_formLeft _ _ _).symm
  have hi' := fun {f : N → ℍ[ℝ]} (hf : f ∈ InstantonFloer.Closed.gaugeGroup N) =>
    intertwines_fieldIsometry isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one
      (isGaugeField_values hf)
  have h1 := hA.boundedFlow_eq_two_mul hr (P := .id ℝ _) ⟨fun _ => rfl, fun _ _ => rfl, fun a =>
    ⟨a, rfl, rfl⟩⟩ hT hi (fun _ => rfl) (hAU a) (hi' hf.left_mem)
      (translateMap_gaugeIsometry_anticomm ht hV₁ fun x v => by
        ext i : 1
        simp [hf.left_odd]) (hUV hf.left_mem) (fun _ => rfl) fun _ => rfl
  have h2 := hB.boundedFlow_eq_two_mul hr' (hA.reduces hr) hT hi (signPart_map _ (hAU a)) (hAU b)
    (hi' hf.right_mem) (translateMap_gaugeIsometry_anticomm ht hV₂ fun x v => by
      ext i : 1
      simp [hf.right_odd]) (hUV hf.right_mem)
    (signPart_map _ (translateMap_comm ht rfl hf.comm.symm))
    (signPart_map _ (translateMap_gaugeIsometry_comm ht hV₂ fun x v => by
      rw [hf.right_even]
      rfl))
  rw [gaugeFlow]
  refine h1.trans ((congrArg (2 * ·) h2).trans ?_)
  rw [← mul_assoc]
  rfl

omit [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [IsManifold (𝓡 3) ∞ N] in
private theorem const_mem_gaugeGroup (hp : p * p = -1) :
    (fun _ : N => p) ∈ InstantonFloer.Closed.gaugeGroup N := by
  have h : ‖p‖ * ‖p‖ = 1 := by rw [← norm_mul, hp, norm_neg, norm_one]
  exact ⟨contMDiff_const, fun _ => by nlinarith [norm_nonneg p]⟩

omit [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [IsManifold (𝓡 3) ∞ N] in
private theorem turnValues_mul (h : p * p' = -(p' * p)) (v : FormSpace) :
    turnValues p (componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] p') v) =
      -componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] p') (turnValues p v) := by
  ext i : 1
  simp only [turnValues_apply, componentMap_apply, ContinuousLinearMap.mul_apply', PiLp.neg_apply]
  rw [← mul_assoc p p', h]
  simp only [neg_mul, mul_neg, mul_assoc]

/-- **The flow on an eigenspace of a conjugation of the values** is one half. -/
theorem boundedFlow_turnValues (hu : u ∈ InstantonFloer.Closed.gaugeGroup N)
    {P : Lp FormSpace 2 (frameVolume e.toFun) →L[ℝ] Lp FormSpace 2 (frameVolume e.toFun)}
    (hP : Reduces (jetValue e.isFrame FormSpace) (diracL e.isFrame sliceSymbol _ isFrameChange_one)
      P)
    (hPU : ∀ v, P (gaugeIsometry e.isFrame (isGaugeField_formLeft hu) v) =
      gaugeIsometry e.isFrame (isGaugeField_formLeft hu) (P v))
    (hp : p * p = -1) (hp' : p' * p' = -1) (hpp' : p' * p = -(p * p')) (hs : s * s = 1)
    (h : ∀ v, P (translateMap ht (turnValues p) 1 v) = translateMap ht (turnValues p) 1 (P v))
    (h' : ∀ v, P (translateMap ht (componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] p')) 1 v) =
      translateMap ht (componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] p')) 1 (P v)) :
    boundedFlow (jetValue e.isFrame FormSpace) (diracL e.isFrame sliceSymbol _ isFrameChange_one) 0
        (P ∘L gaugeTerm e.isFrame isFrameChange_one (isGaugeField_formLeft hu)) =
      2 * boundedFlow (jetValue e.isFrame FormSpace)
        (diracL e.isFrame sliceSymbol _ isFrameChange_one) 0
        (signPart s (translateMap ht (turnValues p) 1) ∘L P ∘L
          gaugeTerm e.isFrame isFrameChange_one (isGaugeField_formLeft hu)) := by
  have := completeSpace_frameSobolevJets (V := FormSpace) e.isFrame
  have hT := compactResolvent_diracL isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one
  have hU := isGaugeField_formLeft hu
  have hV := isGaugeField_values (const_mem_gaugeGroup (N := N) hp')
  have h1 : ∀ v, gaugeIsometry e.isFrame hV v =
      translateMap ht (componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] p')) 1 v := fun v => by
    refine Lp.ext ?_
    filter_upwards [coeFn_gaugeIsometry e.isFrame hV v, coeFn_translateMap ht
      (L := componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] p')) (g := 1) v] with x h1 h2
    rw [h1, h2, one_smul]
  exact ((isValueInvolution_turnValues hp).isInvolution ht (mul_one 1)).boundedFlow_eq_two_mul hs hP
    hT (intertwines_fieldIsometry isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one hU) hPU
    (translateMap_gaugeIsometry_comm ht hU fun x v => by
      rw [one_smul]
      exact componentMap_formLeft _ _ _)
    (intertwines_fieldIsometry isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one hV)
    (translateMap_gaugeIsometry_anticomm ht hV fun x v =>
      turnValues_mul (neg_eq_iff_eq_neg.2 hpp').symm v)
    (gaugeIsometry_comm _ _ fun x v => (componentMap_formLeft _ _ _).symm) h fun v => by
      rw [h1, h', h1]

/-- **The flow on common eigenspaces of two conjugations of the values** is one fourth. -/
theorem boundedFlow_valuePart (hu : u ∈ InstantonFloer.Closed.gaugeGroup N)
    {P : Lp FormSpace 2 (frameVolume e.toFun) →L[ℝ] Lp FormSpace 2 (frameVolume e.toFun)}
    (hP : Reduces (jetValue e.isFrame FormSpace) (diracL e.isFrame sliceSymbol _ isFrameChange_one)
      P)
    (hPU : ∀ v, P (gaugeIsometry e.isFrame (isGaugeField_formLeft hu) v) =
      gaugeIsometry e.isFrame (isGaugeField_formLeft hu) (P v))
    (hPL : ∀ L v, P (translateMap ht L 1 v) = translateMap ht L 1 (P v))
    (hp : p * p = -1) (hp' : p' * p' = -1) (hpp' : p' * p = -(p * p')) (hs : s * s = 1)
    (ht1 : t * t = 1) :
    boundedFlow (jetValue e.isFrame FormSpace) (diracL e.isFrame sliceSymbol _ isFrameChange_one) 0
        (P ∘L gaugeTerm e.isFrame isFrameChange_one (isGaugeField_formLeft hu)) =
      4 * boundedFlow (jetValue e.isFrame FormSpace)
        (diracL e.isFrame sliceSymbol _ isFrameChange_one) 0 (valuePart ht p p' s t ∘L P ∘L
          gaugeTerm e.isFrame isFrameChange_one (isGaugeField_formLeft hu)) := by
  have hC := (isValueInvolution_turnValues hp).isInvolution ht (mul_one 1)
  have hCU := translateMap_gaugeIsometry_comm ht (isGaugeField_formLeft hu) (L := turnValues p)
    (g := 1) fun x v => by
      rw [one_smul]
      exact componentMap_formLeft _ _ _
  have hcomm : turnValues p ∘L componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] p) =
      componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] p) ∘L turnValues p := by
    ext v i : 2
    simp only [ContinuousLinearMap.comp_apply, turnValues_apply, componentMap_apply,
      ContinuousLinearMap.mul_apply', mul_assoc, mul_neg]
  have hC' : ∀ {L : FormSpace →L[ℝ] FormSpace}, turnValues p ∘L L = L ∘L turnValues p →
      ∀ v, (signPart s (translateMap ht (turnValues p) 1) ∘L P) (translateMap ht L 1 v) =
        translateMap ht L 1 ((signPart s (translateMap ht (turnValues p) 1) ∘L P) v) :=
    fun hL v => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hPL,
        signPart_map _ (translateMap_comm ht hL rfl)]
  have h2 := boundedFlow_turnValues ht hu ((hC.reduces hs).comp hP (signPart_map P fun v =>
    (hPL _ v).symm)) (fun v => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hPU,
        signPart_map _ hCU]) hp' hp (neg_eq_iff_eq_neg.2 hpp').symm ht1
    (hC' (turnValues_comm hpp').symm) (hC' hcomm)
  rw [boundedFlow_turnValues ht hu hP hPU hp hp' hpp' hs (hPL _) (hPL _)]
  refine (congrArg (2 * ·) h2).trans ?_
  rw [← mul_assoc]
  rfl

omit [T2Space N] in
theorem valuePart_gaugeIsometry (hu : u ∈ InstantonFloer.Closed.gaugeGroup N)
    (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    valuePart ht p p' s t (gaugeIsometry e.isFrame (isGaugeField_formLeft hu) v) =
      gaugeIsometry e.isFrame (isGaugeField_formLeft hu) (valuePart ht p p' s t v) := by
  have h := fun z => translateMap_gaugeIsometry_comm ht (isGaugeField_formLeft hu)
    (L := turnValues z) (g := 1) fun x v => by
      rw [one_smul]
      exact componentMap_formLeft _ _ _
  rw [valuePart, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    signPart_map _ (h p), signPart_map _ (h p')]

/-- **The flow on one of the sixteen parts.** -/
theorem gaugeFlow_formLeft_eq_mul (hf : IsOddPair a b f f')
    (hu : u ∈ InstantonFloer.Closed.gaugeGroup N) (huG : ∀ (c : G) (x : N), u (c • x) = u x)
    (hp : p * p = -1) (hp' : p' * p' = -1) (hpp' : p' * p = -(p * p')) (hs : s * s = 1)
    (ht1 : t * t = 1) (hr : r * r = 1) (hr' : r' * r' = 1) :
    gaugeFlow e.isFrame isFrameChange_one (isGaugeField_formLeft hu) =
      16 * boundedFlow (jetValue e.isFrame FormSpace)
        (diracL e.isFrame sliceSymbol _ isFrameChange_one) 0
        ((valuePart ht p p' s t ∘L groupPart ht a b r r') ∘L
          gaugeTerm e.isFrame isFrameChange_one (isGaugeField_formLeft hu)) := by
  rw [gaugeFlow_formLeft_eq ht hf hu huG hr hr', boundedFlow_valuePart ht hu
    (reduces_groupPart ht hf hr hr') (groupPart_gaugeIsometry ht hu huG)
      (fun L v => groupPart_translateMap ht v) hp hp' hpp' hs ht1, ← mul_assoc]
  rfl

include ht in
/-- **The flow on the twisted forms with imaginary values** is that on three of sixteen parts. -/
theorem boundedFlow_starProjection [Finite G] (hf : IsOddPair a b f f')
    (hr : IsIsometricAction (twistForm q) imaginaryForms)
    (hu : u ∈ InstantonFloer.Closed.gaugeGroup N) (huG : ∀ (c : G) (x : N), u (c • x) = u x) :
    16 * boundedFlow (jetValue e.isFrame FormSpace)
      (diracL e.isFrame sliceSymbol _ isFrameChange_one) 0
      ((twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection ∘L
        gaugeTerm e.isFrame isFrameChange_one (isGaugeField_formLeft hu)) =
      3 * gaugeFlow e.isFrame isFrameChange_one (isGaugeField_formLeft hu) := by
  have := completeSpace_frameSobolevJets (V := FormSpace) e.isFrame
  have hT := compactResolvent_diracL isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one
  have hi := intertwines_fieldIsometry isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one
    (isGaugeField_formLeft hu)
  obtain ⟨p, p', s, t, r, r', hp, hp', hpp', hsq, horth, -, hsum⟩ :=
    exists_starProjection_eq_sum ht hf hr
  have hQ := fun i => (reduces_valuePart ht hp hp' hpp' (hsq i).1 (hsq i).2.1).comp
    (reduces_groupPart ht hf (hsq i).2.2.1 (hsq i).2.2.2) (valuePart_groupPart ht)
  have h1 : (twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection ∘L
      gaugeTerm e.isFrame isFrameChange_one (isGaugeField_formLeft hu) =
        ∑ i, (valuePart ht p p' (s i) (t i) ∘L groupPart ht a b (r i) (r' i)) ∘L
          gaugeTerm e.isFrame isFrameChange_one (isGaugeField_formLeft hu) :=
    ContinuousLinearMap.ext fun v => by
      rw [ContinuousLinearMap.comp_apply, hsum, FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => (valuePart_groupPart ht _).symm
  rw [h1, boundedFlow_sum Finset.univ (fun i _ => hQ i) (fun i _ k _ hik v => ?_) hT
    (hi.mem_symmOps hT hT) fun i _ => (hQ i).apply_comm (hQ i) hT hi fun v => ?_, Finset.mul_sum]
  · refine (Finset.sum_congr rfl fun i _ => (gaugeFlow_formLeft_eq_mul ht hf hu huG hp hp' hpp'
      (hsq i).1 (hsq i).2.1 (hsq i).2.2.1 (hsq i).2.2.2).symm).trans ?_
    simp
  · have h2 := translateMap_valuePart ht hp hp' hpp' (hsq k).1 (hsq k).2.1
      (groupPart ht a b (r k) (r' k) v)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, valuePart_groupPart,
      valuePart_eq_zero ht h2.1 h2.2 (horth i k hik), map_zero]
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      groupPart_gaugeIsometry ht hu huG, valuePart_gaugeIsometry ht hu]

/-- **The flow on the slices of a left multiplication of the form part** is three fourths of the
degree. -/
theorem boundedFlow_formLeft [Fintype G] (hf : IsOddPair a b f f')
    (hu : u ∈ InstantonFloer.Closed.gaugeGroup N) (huG : ∀ (c : G) (x : N), u (c • x) = u x)
    {K K' : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun))}
    (hK : K ∈ symmOps _) (hK' : K' ∈ symmOps _)
    {U : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)) ≃ₗᵢ[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun))}
    (hU : ∀ w, (U w : Lp FormSpace 2 (frameVolume e.toFun)) =ᵐ[frameVolume e.toFun] fun x =>
      formLeft (u x) (w.1 x))
    (hi : Intertwines (twistedValue (twistForm q) imaginaryForms e.isFrame)
      (perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame) (sliceOperator ht e.isFrame)
        K) (twistedValue (twistForm q) imaginaryForms e.isFrame)
      (perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame) (sliceOperator ht e.isFrame)
        K') U 0) :
    (boundedFlow (twistedValue (twistForm q) imaginaryForms e.isFrame) (sliceOperator ht e.isFrame)
      K' K : ℝ) = 3 / 4 * gaugeDegree e u := by
  have hL := twistedField_mem_symmOps (memLp_top_sliceField e.isFrame)
    (isTwistedField_sliceField ht e.isFrame) (inner_sliceField e.isFrame)
  have him : ∀ (s : ℍ[ℝ]) {v : FormSpace}, v ∈ imaginaryForms → formLeft s v ∈ imaginaryForms :=
    fun s v hv i => by
      fin_cases i <;> simp [formLeft, hv _]
  have him' : ∀ x v, formLeft (u x) v ∈ imaginaryForms ↔ v ∈ imaginaryForms := fun x v =>
    ⟨fun h => by
      have h1 := him (star (u x)) h
      rwa [formLeft_formLeft, star_mul_of_mem_gaugeGroup hu, formLeft_one] at h1, him _⟩
  refine boundedFlow_perturbed hi fun hi => (congrArg Int.cast (boundedFlow_twistedDirac_eq ht
    (isGaugeField_formLeft hu) him' (fun c x v => by rw [huG, twistForm, mapForm_formLeft])
      (add_mem_symmOps hL hK) (add_mem_symmOps hL hK') hU hi)).trans ?_
  have h1 := congrArg (Int.cast : ℤ → ℝ)
    (boundedFlow_starProjection ht hf (isTwistedSymbol_sliceSymbol ht).source hu huG)
  push_cast [gaugeFlow_formLeft e hu] at h1
  linarith

end FurtherProofs.PropertyP
