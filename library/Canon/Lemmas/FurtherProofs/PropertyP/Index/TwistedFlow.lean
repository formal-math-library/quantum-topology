/-
The spectral flow on the twisted functions of a closed framed three-manifold.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.LeftFlowDegree
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceSymbol
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TwistedDirac
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Deformation

/-!
# The flow of twisted gauge transformations

On a closed framed three-manifold with a free action of a Klein four-group let `g` be a function
with values in the unit quaternions which is twisted up to sign.  Conjugation by `g` preserves the
twisted functions, and the spectral flow from an operator there to its transform is twice the degree
of `g`.  On all functions it is eight times the degree; odd functions with values in the unit
quaternions carry the four parts of the functions to each other, so each part has one fourth.

## Main definitions

* `FurtherProofs.PropertyP.IsOddPair`: two generators of the group and two functions which are
  odd under one of them.

## Main results

* `FurtherProofs.PropertyP.gaugeFlow_slice`: the flow on all functions.
* `FurtherProofs.PropertyP.boundedFlow_twistedDirac`: the flow on twisted functions.
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow FarTopology.InstantonClosed InstantonFloer.Closed
open SeibergWitten (jetValue coeFn_jetValue)

/-- The change of sign of the part of degree zero. -/
def zeroFlip : FormSpace ≃ₗᵢ[ℝ] FormSpace :=
  LinearIsometryEquiv.piLpCongrRight 2 ![LinearIsometryEquiv.neg ℝ, .refl ℝ ℍ[ℝ], .refl ℝ ℍ[ℝ],
    .refl ℝ ℍ[ℝ]]

theorem sliceSymbol_zeroFlip (k : Fin 3) (a : FormSpace) :
    sliceSymbol k (zeroFlip a) = zeroFlip (hessianSymbol k a) := by
  rw [sliceSymbol_eq]
  ext i : 1
  fin_cases k <;> fin_cases i <;> simp [hessianSymbol, zeroFlip]

/-- Linear maps of the components commute with the symbol of the slices. -/
theorem sliceSymbol_componentMap (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (k : Fin 3) (v : FormSpace) :
    sliceSymbol k (componentMap L v) = componentMap L (sliceSymbol k v) := by
  have h : ∀ w, componentMap L w = mapForm L w := fun w => by ext i : 1; simp
  rw [h, h]
  exact deformationSymbol_mapForm L k.succ v

theorem formLeft_one (v : FormSpace) : formLeft 1 v = v := by
  ext i : 1
  fin_cases i <;> simp [formLeft]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}

/-- The conjugation by a gauge transformation commutes with the symbol of the slices. -/
theorem isGaugeField_slice {g : N → ℍ[ℝ]} (hg : g ∈ InstantonFloer.Closed.gaugeGroup N) :
    IsGaugeField (I := 𝓡 3) sliceSymbol
      (fun x => componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g x) (star (g x))))
      (fun x => componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star (g x)) (g x))) := by
  have h := isGaugeField_conjugation hg
  exact ⟨h.smooth, h.smooth', h.norm_map, h.apply_inv, fun x k v =>
    (sliceSymbol_componentMap _ k v).symm⟩

/-- Left multiplication of the form part commutes with the symbol. -/
theorem isGaugeField_formLeft {f : N → ℍ[ℝ]} (hf : f ∈ InstantonFloer.Closed.gaugeGroup N) :
    IsGaugeField (I := 𝓡 3) sliceSymbol (fun x => formLeft (f x))
      (fun x => formLeft (star (f x))) := by
  have h : ContDiff ℝ ∞ formLeft := isBoundedLinearMap_formLeft.contDiff
  refine ⟨(h.comp_contMDiff hf.1 :), (h.comp_contMDiff (star_mem_gaugeGroup hf).1 :),
    fun x v => ?_, fun x v => ?_, fun x k v => (deformationSymbol_formLeft (f x) k.succ v).symm⟩
  · rw [norm_formLeft, hf.2 x, one_mul]
  · rw [formLeft_formLeft, mul_star_of_mem_gaugeGroup hf, formLeft_one]

/-- The group carries the conjugation by a function which is twisted up to sign along. -/
theorem conjugation_smul {g : N → ℍ[ℝ]} (hg : g ∈ InstantonFloer.Closed.gaugeGroup N)
    (hgq : ∀ (c : G) (x : N), g (c • x) * q c = q c * g x ∨ g (c • x) * q c = -(q c * g x))
    (c : G) (x : N) (v : FormSpace) :
    componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g (c • x)) (star (g (c • x))))
      (twistForm q c v) = twistForm q c
        (componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g x) (star (g x))) v) := by
  have h1 : ∀ y : N, star (g y) = (g y)⁻¹ := fun y =>
    eq_inv_of_mul_eq_one_right (mul_star_of_mem_gaugeGroup hg y)
  ext i : 1
  simp only [componentMap_apply, twistForm_apply, ContinuousLinearMap.mulLeftRight_apply, h1]
  have h2 : ∀ s t w : ℍ[ℝ], s * (t * w * t⁻¹) * s⁻¹ = s * t * w * (s * t)⁻¹ := fun s t w => by
    simp only [mul_inv_rev, mul_assoc]
  rw [h2, h2]
  rcases hgq c x with h | h
  · rw [h]
  · rw [h]
    simp only [inv_neg, neg_mul, mul_neg, neg_neg]

/-- The elements `a` and `b` generate the group, which is a Klein four-group, and `f` and `f'` are
functions with values in the unit quaternions which are odd under one of them and even under the
other. -/
structure IsOddPair (a b : G) (f f' : N → ℍ[ℝ]) : Prop where
  mul_self_left : a * a = 1
  mul_self_right : b * b = 1
  comm : a * b = b * a
  eq_or (g : G) : g = 1 ∨ g = a ∨ g = b ∨ g = a * b
  left_mem : f ∈ InstantonFloer.Closed.gaugeGroup N
  right_mem : f' ∈ InstantonFloer.Closed.gaugeGroup N
  left_odd (x : N) : f (a • x) = -f x
  left_even (x : N) : f (b • x) = f x
  right_odd (x : N) : f' (b • x) = -f' x
  right_even (x : N) : f' (a • x) = f' x

variable [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o}

/-- A field which the group carries along up to sign. -/
theorem groupHalf_gaugeIsometry (ht : IsTwist e.toFun q) {r : G → FormSpace →L[ℝ] FormSpace}
    {V₀ : Submodule ℝ FormSpace} (hr : IsIsometricAction r V₀)
    {F F' : N → FormSpace →L[ℝ] FormSpace} (hF : IsGaugeField (I := 𝓡 3) sliceSymbol F F') {g : G}
    {c : ℝ} (h : ∀ x v, F (g • x) (r g v) = c • r g (F x v))
    (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    groupHalf ht r g (gaugeIsometry e.isFrame hF v) =
      gaugeIsometry e.isFrame hF ((1 / 2 : ℝ) • (v + c • groupMap ht r g v)) := by
  have h0 : groupMap ht r g (gaugeIsometry e.isFrame hF v) =
      c • gaugeIsometry e.isFrame hF (groupMap ht r g v) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_groupMap ht r g (gaugeIsometry e.isFrame hF v),
      (ht.measurePreserving g).quasiMeasurePreserving.ae (coeFn_gaugeIsometry e.isFrame hF v),
      Lp.coeFn_smul c (gaugeIsometry e.isFrame hF (groupMap ht r g v)),
      coeFn_gaugeIsometry e.isFrame hF (groupMap ht r g v), coeFn_groupMap ht r g v]
      with x h1 h2 h3 h4 h5
    have h6 := hr.inv_apply_apply g⁻¹ (v (g • x))
    rw [inv_inv] at h6
    rw [h1, h2, h3, Pi.smul_apply, h4, h5, ← h6, h, map_smul, hr.inv_apply_apply, h6]
  rw [groupHalf_apply, h0, map_smul, map_add, map_smul]

/-- Fields which commute. -/
theorem gaugeIsometry_comm {F F' F₁ F₁' : N → FormSpace →L[ℝ] FormSpace}
    (hF : IsGaugeField (I := 𝓡 3) sliceSymbol F F')
    (hF₁ : IsGaugeField (I := 𝓡 3) sliceSymbol F₁ F₁')
    (h : ∀ x v, F x (F₁ x v) = F₁ x (F x v)) (v : Lp FormSpace 2 (frameVolume e.toFun)) :
    gaugeIsometry e.isFrame hF (gaugeIsometry e.isFrame hF₁ v) =
      gaugeIsometry e.isFrame hF₁ (gaugeIsometry e.isFrame hF v) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_gaugeIsometry e.isFrame hF (gaugeIsometry e.isFrame hF₁ v),
    coeFn_gaugeIsometry e.isFrame hF₁ v, coeFn_gaugeIsometry e.isFrame hF v,
    coeFn_gaugeIsometry e.isFrame hF₁ (gaugeIsometry e.isFrame hF v)] with x h1 h2 h3 h4
  rw [h1, h2, h4, h3, h]

variable [T2Space N]

variable (e) in
/-- A constant isometry of the values which carries fields to each other preserves the flow. -/
theorem gaugeFlow_eq_of_const {σ σ' : Fin 3 → FormSpace →L[ℝ] FormSpace} (hσ : IsCliffordSystem σ)
    (hσ' : IsCliffordSystem σ') (S : FormSpace ≃ₗᵢ[ℝ] FormSpace)
    (hS : ∀ k v, σ' k (S v) = S (σ k v)) {F F' F₁ F₁' : N → FormSpace →L[ℝ] FormSpace}
    (h : IsGaugeField (I := 𝓡 3) σ F F') (h₁ : IsGaugeField (I := 𝓡 3) σ' F₁ F₁')
    (hF : ∀ x v, F₁ x (S v) = S (F x v)) : gaugeFlow e.isFrame isFrameChange_one h₁ =
      gaugeFlow e.isFrame isFrameChange_one h := by
  have := completeSpace_frameSobolevJets (V := FormSpace) e.isFrame
  have hT := compactResolvent_diracL hσ e.isFrame isFrameChange_one
  have hT' := compactResolvent_diracL hσ' e.isFrame isFrameChange_one
  obtain ⟨U, hU, hi⟩ := exists_intertwines_const S hS e.isFrame
  have h1 := intertwines_fieldIsometry hσ e.isFrame isFrameChange_one h
  have h2 := intertwines_fieldIsometry hσ' e.isFrame isFrameChange_one h₁
  have h3 := Intertwines.unique hT hT' (fun v => Lp.ext ?_) (h1.trans hi) (hi.trans h2)
  · have h4 := hi.boundedFlow_map hT hT' zero_mem_symmOps (h2.mem_symmOps hT' hT')
    have h5 : ∀ V : Lp FormSpace 2 (frameVolume e.toFun) ≃ₗᵢ[ℝ]
        Lp FormSpace 2 (frameVolume e.toFun),
        conjOp V (0 : Lp FormSpace 2 (frameVolume e.toFun) →L[ℝ] _) = 0 := fun V => by
      ext v : 1
      simp
    rw [← h3, h5, h5, add_zero, add_zero] at h4
    rw [gaugeFlow, ← h4, gaugeFlow]
  · filter_upwards [hU (gaugeIsometry e.isFrame h v), coeFn_gaugeIsometry e.isFrame h v,
      coeFn_gaugeIsometry e.isFrame h₁ (U v), hU v] with x a1 a2 a3 a4
    refine (a1.trans ?_).trans a3.symm
    rw [a2, a4, hF]

variable (e) in
/-- **The flow of the conjugation by a gauge transformation is eight times the degree.** -/
theorem gaugeFlow_slice {g : N → ℍ[ℝ]} (hg : g ∈ InstantonFloer.Closed.gaugeGroup N) :
    (gaugeFlow e.isFrame isFrameChange_one (isGaugeField_slice hg) : ℝ) = 8 * gaugeDegree e g := by
  rw [gaugeFlow_eq_of_const e isCliffordSystem_hessianSymbol isCliffordSystem_sliceSymbol zeroFlip
    sliceSymbol_zeroFlip (isGaugeField_conjugation hg) (isGaugeField_slice hg) fun x v => by
      ext i : 1
      fin_cases i <;> simp [zeroFlip], gaugeFlow_conjugation e isFrameChange_one hg, Int.cast_mul,
    leftFlow_eq_mul_gaugeDegree e hg]
  push_cast
  ring

/-- **The flow on the twisted functions is one fourth.** -/
theorem gaugeFlow_slice_eq (ht : IsTwist e.toFun q) {a b : G} {f f' g : N → ℍ[ℝ]}
    (hf : IsOddPair a b f f') (hg : g ∈ InstantonFloer.Closed.gaugeGroup N)
    (hgq : ∀ (c : G) (x : N), g (c • x) * q c = q c * g x ∨ g (c • x) * q c = -(q c * g x))
    (hr : IsIsometricAction (twistForm q) imaginaryForms) :
    gaugeFlow e.isFrame isFrameChange_one (isGaugeField_slice hg) =
      4 * boundedFlow (jetValue e.isFrame FormSpace)
        (diracL e.isFrame sliceSymbol _ isFrameChange_one) 0
        (groupHalf ht (twistForm q) b ∘L groupHalf ht (twistForm q) a ∘L
          gaugeTerm e.isFrame isFrameChange_one (isGaugeField_slice hg)) := by
  have := completeSpace_frameSobolevJets (V := FormSpace) e.isFrame
  have hT := compactResolvent_diracL isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one
  have hσr : ∀ k c v, sliceSymbol k (twistForm q c v) = twistForm q c (sliceSymbol k v) :=
    fun k c v => deformationSymbol_mapForm _ k.succ v
  have hU := intertwines_fieldIsometry isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one
    (isGaugeField_slice hg)
  have hV := intertwines_fieldIsometry isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one
    (isGaugeField_formLeft hf.left_mem)
  have hV' := intertwines_fieldIsometry isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one
    (isGaugeField_formLeft hf.right_mem)
  have ha := reduces_groupHalf ht hr hf.mul_self_left
    (exists_diracL_groupMap (he := e.isFrame) ht hσr a)
  have hb := reduces_groupHalf ht hr hf.mul_self_right
    (exists_diracL_groupMap (he := e.isFrame) ht hσr b)
  have hcm : ∀ (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) w, componentMap L w = mapForm L w := fun L w => by
    ext i : 1; simp
  have hodd : ∀ (c : G) (s : ℍ[ℝ]) (v : FormSpace), formLeft (-s) (twistForm q c v) =
      (-1 : ℝ) • twistForm q c (formLeft s v) := fun c s v => by
    rw [← neg_one_smul ℝ s, isBoundedLinearMap_formLeft.toIsLinearMap.map_smul,
      _root_.smul_apply, twistForm, mapForm_formLeft]
  have heven : ∀ (c : G) (s : ℍ[ℝ]) (v : FormSpace), formLeft s (twistForm q c v) =
      (1 : ℝ) • twistForm q c (formLeft s v) := fun c s v => by
    rw [one_smul, twistForm, mapForm_formLeft]
  have hgr := fun (c : G) (x : N) (v : FormSpace) =>
    (conjugation_smul hg hgq c x v).trans (one_smul ℝ _).symm
  refine ha.boundedFlow_eq_four_mul hb hT hU (fun v => ?_) (fun v => ?_) hV hV' (fun v => ?_)
    (fun v => ?_) (gaugeIsometry_comm _ _ fun x v => ?_) (gaugeIsometry_comm _ _ fun x v => ?_)
    (fun v => ?_) fun v => ?_
  · refine (groupHalf_gaugeIsometry ht hr _ (hgr a) v).trans ?_
    rw [one_smul]
    rfl
  · refine (groupHalf_gaugeIsometry ht hr _ (hgr b) v).trans ?_
    rw [one_smul]
    rfl
  · refine (groupHalf_gaugeIsometry ht hr _ (c := -1) (fun x w => ?_) v).trans
      (congrArg (gaugeIsometry e.isFrame (isGaugeField_formLeft hf.left_mem)) ?_)
    · rw [hf.left_odd, hodd]
    · rw [groupHalf_apply]
      module
  · refine (groupHalf_gaugeIsometry ht hr _ (c := -1) (fun x w => ?_) v).trans
      (congrArg (gaugeIsometry e.isFrame (isGaugeField_formLeft hf.right_mem)) ?_)
    · rw [hf.right_odd, hodd]
    · rw [groupHalf_apply]
      module
  · rw [hcm, hcm, mapForm_formLeft]
  · rw [hcm, hcm, mapForm_formLeft]
  · simp only [groupHalf_apply, map_smul, map_add, ← groupMap_mul ht hr, hf.comm]
    module
  · refine (groupHalf_gaugeIsometry ht hr _ (c := 1) (fun x w => ?_) v).trans
      (congrArg (gaugeIsometry e.isFrame (isGaugeField_formLeft hf.right_mem)) ?_)
    · rw [hf.right_even, heven]
    · rw [groupHalf_apply, one_smul]

omit [T2Space N] in
/-- The term of the conjugation has imaginary values. -/
theorem gaugeTerm_slice_mem {g : N → ℍ[ℝ]} (hg : g ∈ InstantonFloer.Closed.gaugeGroup N)
    (f : Lp FormSpace 2 (frameVolume e.toFun)) : ∀ᵐ x ∂frameVolume e.toFun,
      gaugeTerm e.isFrame isFrameChange_one (isGaugeField_slice hg) f x ∈ imaginaryForms := by
  filter_upwards [coeFn_gaugeTerm e.isFrame isFrameChange_one (isGaugeField_slice hg) f] with x h1
  have h2 : ∀ k v, frameDeriv e.toFun k
      (fun x => componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g x) (star (g x)))) x v ∈
        imaginaryForms := fun k v i => by
    have hs := ((isGaugeField_slice hg).smooth x).mdifferentiableAt (by simp)
    let Λ : (FormSpace →L[ℝ] FormSpace) →L[ℝ] ℝ :=
      realPart ∘L PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) i ∘L ContinuousLinearMap.apply ℝ _ v
    have h4 := frameDeriv_clm_apply (e := e.toFun) (i := k) Λ hs
    refine Eq.trans h4.symm ?_
    have h5 : (fun y => Λ (componentMap
        (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y))))) = fun _ => (v i).re := by
      funext y
      show (g y * v i * star (g y)).re = _
      rw [re_mul_comm, ← mul_assoc, star_mul_of_mem_gaugeGroup hg, one_mul]
    rw [h5, frameDeriv_fun_const]
  have h3 : ∀ v ∈ imaginaryForms,
      componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star (g x)) (g x)) v ∈
        imaginaryForms := fun v hv i => by
    show (star (g x) * v i * g x).re = 0
    rw [re_mul_comm, ← mul_assoc, mul_star_of_mem_gaugeGroup hg, one_mul, hv i]
  rw [h1, gaugeTermAt, ContinuousLinearMap.comp_apply]
  refine h3 _ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply]
  exact Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (deformationSymbol_mem_imaginaryForms a.succ (h2 b _))

/-- **The flow on the twisted functions of a field of isometries** which preserves them. -/
theorem boundedFlow_twistedDirac_eq [Fintype G] (ht : IsTwist e.toFun q)
    {F F' : N → FormSpace →L[ℝ] FormSpace} (hF : IsGaugeField (I := 𝓡 3) sliceSymbol F F')
    (hFi : ∀ x v, F x v ∈ imaginaryForms ↔ v ∈ imaginaryForms)
    (hFq : ∀ (c : G) (x : N) (v : FormSpace), F (c • x) (twistForm q c v) = twistForm q c (F x v))
    {K K' : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun))}
    (hK : K ∈ symmOps _) (hK' : K' ∈ symmOps _)
    {U : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)) ≃ₗᵢ[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun))}
    (hU : ∀ w, (U w : Lp FormSpace 2 (frameVolume e.toFun)) =ᵐ[frameVolume e.toFun] fun x =>
      F x (w.1 x))
    (hi : Intertwines (twistedValue (twistForm q) imaginaryForms e.isFrame)
      (perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame)
        (twistedDirac ht (isTwistedSymbol_sliceSymbol ht) e.isFrame) K)
      (twistedValue (twistForm q) imaginaryForms e.isFrame)
      (perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame)
        (twistedDirac ht (isTwistedSymbol_sliceSymbol ht) e.isFrame) K') U 0) :
    boundedFlow (twistedValue (twistForm q) imaginaryForms e.isFrame)
      (twistedDirac ht (isTwistedSymbol_sliceSymbol ht) e.isFrame) K' K =
        boundedFlow (jetValue e.isFrame FormSpace)
          (diracL e.isFrame sliceSymbol _ isFrameChange_one) 0
          ((twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection ∘L
            gaugeTerm e.isFrame isFrameChange_one hF) := by
  have := completeSpace_frameSobolevJets (V := FormSpace) e.isFrame
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms e.isFrame) :=
    (isClosed_twistedJets e.isFrame imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have hσ := isTwistedSymbol_sliceSymbol ht
  have hT := compactResolvent_diracL isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one
  have hT₁ := compactResolvent_twistedDirac ht hσ isCliffordSystem_sliceSymbol e.isFrame
  have hqm := fun c : G => (ht.measurePreserving c).quasiMeasurePreserving
  obtain ⟨U₁, W, hU₁, hi₁, hflow⟩ := (isReducing_diracL ht hσ isCliffordSystem_sliceSymbol
    e.isFrame).exists_intertwines hT (mem_twistedJets_iff ht hσ.source)
    (j₁ := twistedValue (twistForm q) imaginaryForms e.isFrame) (fun _ => rfl)
    (coe_twistedDirac ht hσ e.isFrame)
    (intertwines_fieldIsometry isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one hF)
    fun v => by
      have h0 := coeFn_gaugeIsometry e.isFrame hF v
      have hinj : ∀ x, Function.Injective (F x) := fun x =>
        (injective_iff_map_eq_zero _).2 fun w hw => by
          rw [← norm_eq_zero, ← hF.norm_map x w, hw, norm_zero]
      rw [mem_twistedLp_iff hqm, mem_twistedLp_iff hqm]
      refine and_congr (Filter.eventually_congr ?_) (forall_congr' fun c =>
        Filter.eventually_congr ?_)
      · filter_upwards [h0] with x h1
        rw [h1]
        exact hFi x _
      · filter_upwards [h0, (hqm c).ae h0] with x h1 h2
        rw [h1, h2, ← hFq]
        exact (hinj _).eq_iff
  obtain rfl : U = U₁ := LinearIsometryEquiv.ext fun w => Subtype.ext (Lp.ext ((hU w).trans (by
    rw [hU₁]
    exact (coeFn_gaugeIsometry e.isFrame hF w.1).symm)))
  exact (boundedFlow_eq_of_intertwines hT₁ hi₁ hK hK' hi).trans hflow

/-- **The flow from a connection to its transform.** -/
theorem boundedFlow_twistedDirac [Fintype G] (ht : IsTwist e.toFun q) {a b : G} {f f' g : N → ℍ[ℝ]}
    (hf : IsOddPair a b f f') (hg : g ∈ InstantonFloer.Closed.gaugeGroup N)
    (hgq : ∀ (c : G) (x : N), g (c • x) * q c = q c * g x ∨ g (c • x) * q c = -(q c * g x))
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
        2 * gaugeDegree e g := by
  have hr := (isTwistedSymbol_sliceSymbol ht).source
  rw [boundedFlow_twistedDirac_eq ht (isGaugeField_slice hg) (fun x v => forall_congr' fun i => by
    rw [componentMap_apply, ContinuousLinearMap.mulLeftRight_apply, re_mul_comm, ← mul_assoc,
      star_mul_of_mem_gaugeGroup hg, one_mul]) (conjugation_smul hg hgq) hK hK' hU hi]
  have h8 := gaugeFlow_slice e hg
  have h9 : groupHalf ht (twistForm q) b ∘L groupHalf ht (twistForm q) a ∘L
      gaugeTerm e.isFrame isFrameChange_one (isGaugeField_slice hg) =
      (twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)).starProjection ∘L
        gaugeTerm e.isFrame isFrameChange_one (isGaugeField_slice hg) :=
    ContinuousLinearMap.ext fun v => (starProjection_twistedLp_eq ht hr hf.mul_self_left
      hf.mul_self_right hf.comm hf.eq_or (gaugeTerm_slice_mem hg v)).symm
  rw [gaugeFlow_slice_eq ht hf hg hgq hr, h9] at h8
  push_cast at h8
  linarith

end FurtherProofs.PropertyP
