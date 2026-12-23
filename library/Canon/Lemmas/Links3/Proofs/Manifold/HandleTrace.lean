/-
The handles of a surgery along one component are the interior of its trace.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.TwoHandleTrace
import Canon.Lemmas.Links3.Proofs.Bordism.EndCobordism
import Canon.Lemmas.Links3.Proofs.Manifold.HandleFlow
import Canon.Manifold.SurgeryTrace

/-!
# The handles of a surgery and its trace

`BordismPresentation.Signature.handleCobordism g` is an open 4-manifold: the product of the line
with a 3-manifold, to which a copy of `ℂ × ℂ` is glued along each tube of a framed surgery.  The
trace of a surgery along a framed sphere, `Manifold.FramedSphere.Embedding.IsTrace`, is a compact
manifold with boundary.  For one component the first is the interior of the second: the ends of the
open manifold run to the two parts of the boundary.

The proof uses the saddle flow of `Canon.Lemmas.Links3.Proofs.Manifold.HandleFlow`: the open
manifold is completed along its orbits, and a bordism with such a flow is a trace.

Surgeries along several components are composed of such steps, see
`BordismPresentation.Signature.IsHandleModel.exists_stageMap`.

## Main results

* `Published3.Links.exists_isTrace_handleCobordism`: the handles are the interior of the trace.
* `Published3.Links.exists_framedSphere_tube`: the framed sphere of the tube.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB BordismPresentation.Signature
open BordismPresentation.Signature.HandleCobordism
open Canon (coreCircle IsFramedSurgeryGluing)
open Canon.FlowHandle (boxFlow boxFlow_apply boxDomain)
open Canon.GraphSplitting (velocity)
open Canon.RokhlinTrace (handleTube)
open FloerTheory.NegativeDefinite (IsSaddleFlow IsLowSphere lowFoot)
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace Published3.Links.HandleFlow

/-- A smooth decreasing function with the values `1 - s` up to `1 / 2`, at least `1 / 4`. -/
def boxProfile (s : ℝ) : ℝ := 1 / 4 + Real.smoothTransition (3 - 4 * s) * (3 / 4 - s)

/-- The profile is smooth. -/
theorem contDiff_boxProfile : ContDiff ℝ ∞ boxProfile :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul contDiff_id))).mul (contDiff_const.sub contDiff_id))

/-- The profile near zero. -/
theorem boxProfile_of_le {s : ℝ} (hs : s ≤ 1 / 2) : boxProfile s = 1 - s := by
  rw [boxProfile, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The profile is at least `1 / 4`. -/
theorem le_boxProfile (s : ℝ) : 1 / 4 ≤ boxProfile s := by
  rcases le_total (3 / 4) s with h | h
  · rw [boxProfile, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
  · exact le_add_of_nonneg_right
      (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 h))

/-- The profile is decreasing. -/
theorem antitone_boxProfile : Antitone boxProfile := fun s t hst => by
  rcases le_total (3 / 4) t with h | h
  · rw [boxProfile, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
    exact le_boxProfile s
  · exact add_le_add_right (mul_le_mul (Real.smoothTransition.monotone (by linarith))
      (by linarith) (by linarith) (Real.smoothTransition.nonneg _)) _

/-- The profile is positive. -/
theorem boxProfile_pos (s : ℝ) : 0 < boxProfile s := (by norm_num : (0 : ℝ) < 1 / 4).trans_le
  (le_boxProfile s)

/-- The factor by which the second coordinate of a box is stretched. -/
def boxScale (s : ℝ) : ℝ := (√(boxProfile s))⁻¹

/-- The factor is positive. -/
theorem boxScale_pos (s : ℝ) : 0 < boxScale s := inv_pos.2 (Real.sqrt_pos.2 (boxProfile_pos s))

/-- The square of the factor. -/
theorem boxScale_sq (s : ℝ) : boxScale s ^ 2 = (boxProfile s)⁻¹ := by
  rw [boxScale, inv_pow, Real.sq_sqrt (boxProfile_pos s).le]

/-- The factor is at most two. -/
theorem boxScale_le (s : ℝ) : boxScale s ≤ 2 := by
  refine abs_le_of_sq_le_sq' ?_ two_pos.le |>.2
  rw [boxScale_sq]
  exact (inv_anti₀ (by norm_num) (le_boxProfile s)).trans (by norm_num)

/-- The factor is smooth. -/
theorem contDiff_boxScale : ContDiff ℝ ∞ boxScale :=
  (contDiff_boxProfile.sqrt fun s => (boxProfile_pos s).ne').inv fun s =>
    (Real.sqrt_pos.2 (boxProfile_pos s)).ne'

/-- The product of the squares of the two norms. -/
def normProd (p : ℂ × ℂ) : ℝ := ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2

/-- The product of the squares is smooth. -/
theorem contDiff_normProd : ContDiff ℝ ∞ normProd :=
  (contDiff_fst.norm_sq ℝ).mul (contDiff_snd.norm_sq ℝ)

/-- The second coordinate stretched, so that the side of the box becomes that of the handle. -/
def boxMap (p : ℂ × ℂ) : ℂ × ℂ := (p.1, boxScale (normProd p) • p.2)

/-- The stretching is smooth. -/
theorem contDiff_boxMap : ContDiff ℝ ∞ boxMap :=
  contDiff_fst.prodMk ((contDiff_boxScale.comp contDiff_normProd).smul contDiff_snd)

/-- The product of the squares after stretching. -/
theorem normProd_boxMap (p : ℂ × ℂ) :
    normProd (boxMap p) = normProd p / boxProfile (normProd p) := by
  show ‖p.1‖ ^ 2 * ‖boxScale (normProd p) • p.2‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, boxScale_sq, div_eq_mul_inv]
  unfold normProd
  ring

/-- The stretching is injective. -/
theorem injective_boxMap : Injective boxMap := fun p q h => by
  have h1 : p.1 = q.1 := (Prod.mk.inj h).1
  have hs : normProd p = normProd q := by
    have h2 := congrArg normProd h
    rw [normProd_boxMap, normProd_boxMap, div_eq_div_iff (boxProfile_pos _).ne'
      (boxProfile_pos _).ne'] at h2
    have key : ∀ s t : ℝ, 0 ≤ s → s < t → s * boxProfile t ≠ t * boxProfile s := fun s t hs hst =>
      ((mul_le_mul_of_nonneg_left (antitone_boxProfile hst.le) hs).trans_lt
        (mul_lt_mul_of_pos_right hst (boxProfile_pos s))).ne
    have hp : ∀ p, 0 ≤ normProd p := fun p => by unfold normProd; positivity
    rcases lt_trichotomy (normProd p) (normProd q) with h' | h' | h'
    · exact absurd h2 (key _ _ (hp p) h')
    · exact h'
    · exact absurd h2.symm (key _ _ (hp q) h')
  have h2 : boxScale (normProd p) • p.2 = boxScale (normProd q) • q.2 := (Prod.mk.inj h).2
  rw [hs] at h2
  exact Prod.ext h1 (smul_right_injective ℂ (boxScale_pos _).ne' h2)

/-- The stretching is a local diffeomorphism. -/
theorem isLocalDiffeomorph_boxMap : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ boxMap := by
  intro p
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall contDiff_boxMap.contMDiff) ?_
  rw [mfderiv_eq_fderiv]
  have hB := (contDiff_boxMap.differentiable (by simp) p).hasFDerivAt
  have hQ := (contDiff_normProd.differentiable (by simp) p).hasFDerivAt
  have hm := (contDiff_boxProfile.differentiable (by simp) (normProd p)).hasDerivAt
  have hs := (contDiff_boxScale.differentiable (by simp) (normProd p)).hasDerivAt
  have hp : 0 ≤ normProd p := by unfold normProd; positivity
  have hF : HasDerivAt (fun s => s / boxProfile s) ((1 * boxProfile (normProd p) -
      normProd p * deriv boxProfile (normProd p)) / boxProfile (normProd p) ^ 2) (normProd p) :=
    (hasDerivAt_id (normProd p)).div hm (boxProfile_pos _).ne'
  have hc : 0 < (1 * boxProfile (normProd p) - normProd p * deriv boxProfile (normProd p)) /
      boxProfile (normProd p) ^ 2 := by
    have h := boxProfile_pos (normProd p)
    have h' := antitone_boxProfile.deriv_nonpos (x := normProd p)
    exact div_pos (by nlinarith) (by positivity)
  have hinj : Injective (fderiv ℝ boxMap p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e1 : HasFDerivAt (fun q : ℂ × ℂ => q.1) _ p := hB.fst
    have h1 : v.1 = 0 := by
      have h := DFunLike.congr_fun (e1.unique hasFDerivAt_fst) v
      simpa [hv] using h.symm
    have e2 : HasFDerivAt (fun q => normProd q / boxProfile (normProd q)) _ p :=
      ((contDiff_normProd.differentiable (by simp) (boxMap p)).hasFDerivAt.comp p hB
        ).congr_of_eventuallyEq (.of_forall fun q => (normProd_boxMap q).symm)
    have h2 : fderiv ℝ normProd p v = 0 := by
      have h := DFunLike.congr_fun (e2.unique (hF.comp_hasFDerivAt p hQ)) v
      simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_left hc.ne'
    have e3 : HasFDerivAt (fun q : ℂ × ℂ => boxScale (normProd q) • q.2) _ p := hB.snd
    have h3 := DFunLike.congr_fun
      (e3.unique ((hs.comp_hasFDerivAt p hQ).smul hasFDerivAt_snd)) v
    simp [hv, h2, (boxScale_pos _).ne'] at h3
    exact Prod.ext h1 h3
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ boxMap p).toLinearMap) hinj⟩

/-- The linear flow keeps the product of the squares. -/
theorem normProd_boxFlow (t : ℝ) (p : ℂ × ℂ) : normProd (boxFlow t p) = normProd p := by
  have h : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [normProd, boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_pow]
  linear_combination ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 * (Real.exp (-t) * Real.exp t + 1) * h

/-- The stretching commutes with the linear flow. -/
theorem boxMap_boxFlow (t : ℝ) (p : ℂ × ℂ) : boxMap (boxFlow t p) = boxFlow t (boxMap p) := by
  rw [boxMap, normProd_boxFlow]
  exact Prod.ext rfl (smul_comm (boxScale (normProd p)) (Real.exp t) p.2)

variable {N N' : BordismB.ClosedOrientedManifold 3} {ι : Type} {τ : ι → Circle × ℂ → N.carrier}
  {σ : ι → Circle × ℂ → N'.carrier} {ψ : N.carrier → N'.carrier}
  (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ)
  {R : N.carrier → ℝ} [Nonempty N.carrier]

/-- The stretched coordinates of a handle are a box of the flow. -/
theorem isNarrowBox_handle (hR : IsCoreDistance τ R) (i : ι) :
    HandleCalculus.IsNarrowBox (flow g R) (fun q => handle g i (boxMap q)) (handle g i 0) := by
  have hflow : ∀ q ∈ (boxDomain : Set (ℂ × ℂ)), ∀ t,
      flow g R t (handle g i (boxMap q)) = handle g i (boxMap (boxFlow t q)) := fun q hq t => by
    rw [boxMap_boxFlow, flow_handle g hR t i]
    show ‖q.1‖ * ‖boxScale (normProd q) • q.2‖ ≤ 8
    rw [norm_smul, Real.norm_of_nonneg (boxScale_pos _).le]
    have h1 := boxScale_le (normProd q)
    have h2 := (boxScale_pos (normProd q)).le
    calc ‖q.1‖ * (boxScale (normProd q) * ‖q.2‖) ≤ 2 * (2 * 2) :=
          mul_le_mul hq.1.le (mul_le_mul h1 hq.2.le (norm_nonneg _) two_pos.le)
            (by positivity) two_pos.le
      _ = 8 := by norm_num
  have hinj : Injective fun q => handle g i (boxMap q) := fun p q h =>
    injective_boxMap ((handle_eq_iff g).1 h).2
  refine ⟨⟨fun q _ => (isLocalDiffeomorph_boxMap q).comp _ _ (isLocalDiffeomorph_handle g i _),
    hinj.injOn, fun q hq t _ => hflow q hq t⟩, ?_, fun q hq q' _ t h => ?_⟩
  · exact congrArg (handle g i) (Prod.ext rfl (smul_zero _))
  · exact hinj (h.symm.trans (hflow q hq t))

/-- In the disc of radius one the side of the box is that of the handle. -/
theorem boxMap_sidePoint {q : Circle × ℂ} (hq : ‖q.2‖ ≤ 1) :
    boxMap (sidePoint q) = ((q.1 : ℂ), q.2) := by
  have hr : 0 < 1 + ‖q.2‖ ^ 2 := by positivity
  have hn : normProd (sidePoint q) = ‖q.2‖ ^ 2 / (1 + ‖q.2‖ ^ 2) := by
    rw [normProd, sidePoint, squeeze_one, norm_smul, Circle.norm_coe, squeezeScale, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hr.le]
    field_simp
  have hp : boxProfile (normProd (sidePoint q)) = (1 + ‖q.2‖ ^ 2)⁻¹ := by
    rw [boxProfile_of_le, hn]
    · field_simp
      ring
    · rw [hn, div_le_div_iff₀ hr two_pos]
      nlinarith [norm_nonneg q.2]
  refine Prod.ext rfl ?_
  show boxScale (normProd (sidePoint q)) • Canon.BorromeanTubes.squeeze 1 q.2 = q.2
  rw [boxScale, hp, squeeze_one, squeezeScale, smul_smul, Real.sqrt_inv, inv_inv,
    mul_inv_cancel₀ (Real.sqrt_pos.2 hr).ne', one_smul]

/-- The low feet of the box in the disc of radius one are the points of the tube. -/
theorem lowFoot_handle (hR : IsCoreDistance τ R) (i : ι) {q : Circle × ℂ} (hq : ‖q.2‖ ≤ 1) :
    lowFoot (flow g R) (lowSection g) (fun q => handle g i (boxMap q)) q = τ i q := by
  have hz : (q.1 : ℂ) ≠ 0 := Circle.coe_ne_zero q.1
  have hr : (handleTube ((q.1 : ℂ), q.2)).1 = q := Prod.ext
    (FloerTheory.NegativeDefinite.circleDir_coe_circle q.1) (by simp [handleTube, Circle.norm_coe])
  have hside : handle g i (boxMap (sidePoint q)) =
      level g ((handleTube ((q.1 : ℂ), q.2)).2, τ i q) := by
    rw [boxMap_sidePoint hq, handle_eq_level g i (p := ((q.1 : ℂ), q.2)) hz, hr]
  have hmem : handle g i (boxMap (sidePoint q)) ∈
      range (orbitPoint (flow g R) (lowSection g)) :=
    (mem_range_low_iff g hR).2 fun j w h => by
      rw [boxMap_sidePoint hq, handle_eq_iff] at h
      exact hz (congrArg Prod.fst h.2)
  set u := invFun (orbitPoint (flow g R) (lowSection g)) (handle g i (boxMap (sidePoint q)))
  have h : orbitPoint (flow g R) (lowSection g) u = _ := (invFun_eq hmem).trans hside
  have hq' := timeTube_mem_levelDomain g i (p := ((q.1 : ℂ), q.2)) hz
  refine congrArg Prod.snd (injOn_level g (saddleHeight_mem g hR u.1 (q := (-1, u.2))
    (.inl neg_one_lt_zero)) ?_ ((orbitPoint_low g u.1 u.2).symm.trans h))
  rwa [timeTube, hr] at hq'

variable [Unique ι]

/-- The orbits of the low section are those which do not come from the saddle point. -/
theorem mem_range_low_iff_tendsto (hR : IsCoreDistance τ R) (x : Carrier g) :
    x ∈ range (orbitPoint (flow g R) (lowSection g)) ↔
      ¬Tendsto (fun t => flow g R t x) atBot (𝓝 (handle g default 0)) := by
  have hφ := isFlowOf_flow g hR
  refine ⟨?_, fun h => (mem_range_low_iff g hR).2 fun i w hx => h ?_⟩
  · rintro ⟨⟨s, y⟩, rfl⟩ h
    have h' := ((contMDiff_height g).continuous.tendsto _).comp h
    have hle : height g (handle g default 0) ≤ -1 := le_of_tendsto h' (by
      filter_upwards [eventually_lt_atBot (-s)] with t ht
      have h₁ := (section_pos_iff (isLevelSection_low g hR) hφ (t + s) y).2.2 (by linarith)
      rw [show orbitPoint (flow g R) (lowSection g) (t + s, y) = _ from
        hφ.map_add t s (lowSection g y)] at h₁
      exact (sub_neg.1 h₁).le)
    rw [height_handle] at hle
    norm_num at hle
  · obtain rfl := Subsingleton.elim i default
    have hc : Tendsto (fun t => handle g default (0, Real.exp t • w)) atBot
        (𝓝 (handle g default (0, (0 : ℝ) • w))) :=
      ((isLocalDiffeomorph_handle g default).contMDiff.continuous.tendsto _).comp
        (tendsto_const_nhds.prodMk_nhds (Real.tendsto_exp_atBot.smul_const w))
    rw [zero_smul] at hc
    exact hc.congr fun t => by rw [hx, flow_cocore]

/-- The orbits of the high section are those which do not go to the saddle point. -/
theorem mem_range_high_iff_tendsto (hR : IsCoreDistance τ R) (x : Carrier g) :
    x ∈ range (orbitPoint (flow g R) (highSection g)) ↔
      ¬Tendsto (fun t => flow g R t x) atTop (𝓝 (handle g default 0)) := by
  have hφ := isFlowOf_flow g hR
  refine ⟨?_, fun h => (mem_range_high_iff g hR).2 fun i v hx => h ?_⟩
  · rintro ⟨⟨s, y⟩, rfl⟩ h
    have h' := ((contMDiff_height g).continuous.tendsto _).comp h
    have hle : 1 ≤ height g (handle g default 0) := ge_of_tendsto h' (by
      filter_upwards [eventually_gt_atTop (-s)] with t ht
      have h₁ := (section_pos_iff (isLevelSection_high g hR) hφ (t + s) y).1.2 (by linarith)
      rw [show orbitPoint (flow g R) (highSection g) (t + s, y) = _ from
        hφ.map_add t s (highSection g y)] at h₁
      exact (sub_pos.1 h₁).le)
    rw [height_handle] at hle
    norm_num at hle
  · obtain rfl := Subsingleton.elim i default
    have he : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hc : Tendsto (fun t => handle g default (Real.exp (-t) • v, 0)) atTop
        (𝓝 (handle g default ((0 : ℝ) • v, 0))) :=
      ((isLocalDiffeomorph_handle g default).contMDiff.continuous.tendsto _).comp
        ((he.smul_const v).prodMk_nhds tendsto_const_nhds)
    rw [zero_smul] at hc
    exact hc.congr fun t => by
      rw [hx, flow_handle g hR t default (by simp), boxFlow_apply, smul_zero]

/-- The completion of the handles along the orbits has a saddle flow. -/
theorem isSaddleFlow_handle (hR : IsCoreDistance τ R) {W : BordismB N N'}
    {j : Carrier g → W.carrier} {C : EuclideanHalfSpace 1 × N.carrier → W.carrier}
    {C' : EuclideanHalfSpace 1 × N'.carrier → W.carrier}
    (h : IsCompletion (orbitCobordism g hR) W j C C') :
    IsSaddleFlow W j (flow g R) (velocity (n := 4) (flow g R))
      (fun z => handle g default (boxMap (z.1, Canon.Link.discFlip true z.2)))
      (handle g default 0) (lowSection g) (highSection g) (orientation g) C C' where
  isLocalDiffeomorph_incl := h.isLocalDiffeomorph
  isOpenEmbedding_incl := .of_continuous_injective_isOpenMap
    h.isLocalDiffeomorph.contMDiff.continuous h.injective
    h.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap
  range_incl := h.range_eq
  preserves_incl := h.preserves
  isFlow := isFlowOf_flow g hR
  isNarrowBox :=
    FloerTheory.NegativeDefinite.isNarrowBox_discFlip (isNarrowBox_handle g hR default) true
  isLocalDiffeomorph_low := (orbitCobordism g hR).isLocalDiffeomorph_inMap
  injective_low := (orbitCobordism g hR).injective_inMap
  preserves_low := (orbitCobordism g hR).preserves_inMap
  isLocalDiffeomorph_high := (orbitCobordism g hR).isLocalDiffeomorph_outMap
  injective_high := (orbitCobordism g hR).injective_outMap
  preserves_high := (orbitCobordism g hR).preserves_outMap
  mem_range_low := mem_range_low_iff_tendsto g hR
  mem_range_high := mem_range_high_iff_tendsto g hR
  isLocalDiffeomorph_inCollar := h.isLocalDiffeomorph_inCollar
  injective_inCollar := h.injective_inCollar
  inCollar_zero := h.inCollar_zero
  inCollar_pos q hq := by
    have h' := h.inCollar_exp (Real.log (halfLineCoord q.1)) q.2
    rwa [Real.exp_log hq, Manifold.halfLineMk_coord] at h'
  isLocalDiffeomorph_outCollar := h.isLocalDiffeomorph_outCollar
  injective_outCollar := h.injective_outCollar
  outCollar_zero := h.outCollar_zero
  outCollar_pos q hq := by
    have h' := h.outCollar_exp (-Real.log (halfLineCoord q.1)) q.2
    rwa [neg_neg, Real.exp_log hq, Manifold.halfLineMk_coord] at h'

omit [Unique ι] in
/-- The height does not decrease along an orbit. -/
theorem monotone_height_flow (hR : IsCoreDistance τ R) (x : Carrier g) :
    Monotone fun t => height g (flow g R t x) := by
  obtain ⟨r, hr, h⟩ := exists_height_flow g hR x
  simp only [h]
  exact monotone_of_hasDerivAt_nonneg (fun t => hasDerivAt_saddleHeight t _ hr)
    fun t => by positivity

omit [Unique ι] in
/-- The incoming end of the handles runs along the orbits of the low section. -/
theorem exists_inPoint_eq (hR : IsCoreDistance τ R) (t : ℝ) (x : N.carrier) :
    ∃ s, inPoint g (t, x) = orbitPoint (flow g R) (lowSection g) (s, x) := by
  obtain ⟨⟨s, y⟩, h⟩ := (mem_range_low_iff g hR (x := inPoint g (t, x))).2 fun i w h =>
    ((level_eq_handle_iff g (inPoint_mem g (t, x))).1 h).1 rfl
  have h' := injOn_level g (saddleHeight_mem g hR s (q := (-1, y)) (.inl neg_one_lt_zero))
    (inPoint_mem g (t, x)) ((orbitPoint_low g s y).symm.trans h)
  obtain rfl : y = x := congrArg Prod.snd h'
  exact ⟨s, h.symm⟩

omit [Unique ι] in
/-- The outgoing end of the handles runs along the orbits of the high section. -/
theorem exists_outPoint_eq (hR : IsCoreDistance τ R) (t : ℝ) (y : N'.carrier) :
    ∃ s, outPoint g (t, y) = orbitPoint (flow g R) (highSection g) (s, y) := by
  have hT := isEndProfile_endProfile.pos t
  obtain ⟨x, hx, rfl⟩ | ⟨i, z, rfl⟩ := exists_image_or_core g y
  · obtain ⟨s, hs⟩ := exists_saddleHeight_eq 1 (endProfile t) (hR.pos x hx)
    exact ⟨s, by rw [outPoint, topPoint_image g _ hx, orbitPoint_high g s hx, hs]⟩
  · refine ⟨Real.log √(endProfile t), ?_⟩
    have hn : ∀ T : ℝ, 0 < T → newTubePoint (z, 0) T = (0, (√T : ℂ) * z) := fun T hT => by
      have hr : Canon.RokhlinTrace.coreRadius ((z, (0 : ℂ)), -T) = √T := by
        rw [Canon.RokhlinTrace.coreRadius, neg_neg, norm_zero]
        congr 1
        rw [zero_pow two_ne_zero, mul_zero, add_zero, neg_sq, Real.sqrt_sq hT.le]
        ring
      simp [newTubePoint, Canon.RokhlinTrace.handleUntube, hr]
    rw [outPoint, topPoint_newTube, hn _ hT, orbitPoint, highSection, topPoint_newTube,
      hn 1 one_pos, flow_cocore, Real.exp_log (Real.sqrt_pos.2 hT)]
    simp

omit [Unique ι] in
/-- The ends of the handles run to those of the completion along the orbits. -/
theorem isInterior_handleCobordism (hR : IsCoreDistance τ R) {W : BordismB N N'}
    {j : Carrier g → W.carrier} (h : IsInterior (orbitCobordism g hR) W j) :
    IsInterior (handleCobordism g) W j where
  isLocalDiffeomorph := h.isLocalDiffeomorph
  injective := h.injective
  preserves := h.preserves
  range_eq := h.range_eq
  tendsto_inMap x := by
    choose s hs using fun t => exists_inPoint_eq g hR t x
    have hs' : Tendsto s atBot atBot := tendsto_atBot.2 fun K => by
      filter_upwards [eventually_lt_atBot (-1), eventually_lt_atBot
        (height g (flow g R K (lowSection g x)))] with t h₁ h₂
      have ht : height g (flow g R (s t) (lowSection g x)) = t := by
        refine (congrArg (height g) (hs t)).symm.trans ?_
        rw [inPoint, height_level g (inPoint_mem g (t, x)),
          isEndProfile_endProfile.eq_self _ (le_neg.2 h₁.le), neg_neg]
      exact le_of_not_ge fun hK => (ht ▸ h₂).not_ge (monotone_height_flow g hR _ hK)
    exact ((h.tendsto_inMap x).comp hs').congr fun t => congrArg j (hs t).symm
  tendsto_outMap y := by
    choose s hs using fun t => exists_outPoint_eq g hR t y
    have hs' : Tendsto s atTop atTop := tendsto_atTop.2 fun K => by
      filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop
        (height g (flow g R K (highSection g y)))] with t h₁ h₂
      have ht : height g (flow g R (s t) (highSection g y)) = t := by
        refine (congrArg (height g) (hs t)).symm.trans ?_
        rw [outPoint, height_topPoint g (isEndProfile_endProfile.pos t),
          isEndProfile_endProfile.eq_self _ h₁.le]
      exact le_of_not_ge fun hK => (ht ▸ h₂).not_ge (monotone_height_flow g hR _ hK)
    exact ((h.tendsto_outMap y).comp hs').congr fun t => congrArg j (hs t).symm

end HandleFlow

open HandleFlow

variable {N N' : BordismB.ClosedOrientedManifold 3} {ι : Type} [Unique ι]
  {τ : ι → Circle × ℂ → N.carrier} {σ : ι → Circle × ℂ → N'.carrier} {ψ : N.carrier → N'.carrier}

/-- **The handles of a surgery along one component are the interior of its trace.**  Let `g` be a
surgery along one tube `τ` in the 3-manifold `N`, with result `N'`, and let `S` be the framed circle
of the tube, its disc conjugated as the orientation convention of framed spheres asks.  There is a
bordism `W` from `N` to `N'` which is the trace of the surgery along `S` and whose interior is the
open manifold of the handles of `g`, with its orientation and its two ends. -/
theorem exists_isTrace_handleCobordism [Nonempty N.carrier]
    (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ)
    (S : Manifold.FramedSphere.Embedding N.orientation 1 2)
    (hS : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
      u.1 0 = Real.cos t → u.1 1 = Real.sin t →
        S.toFun (u, v) = τ default (Circle.exp t, ⟨v.1 0, -v.1 1⟩)) :
    ∃ (W : BordismB N N') (e : (handleCobordism g).carrier → W.carrier),
      S.IsTrace N'.orientation W.orientation (Sum.elim W.inEnd W.outEnd) ∧
        IsInterior (handleCobordism g) W e := by
  obtain ⟨R, hR⟩ := exists_isCoreDistance g
  obtain ⟨W, j, C, C', h⟩ := exists_bordism (orbitCobordism g hR)
  have : Nonempty N'.carrier := ⟨σ default (1, 0)⟩
  refine ⟨W, j, ⟨_, _, (isSaddleFlow_handle g hR h).isTraceWith fun u v => ?_⟩,
    isInterior_handleCobordism g hR h.isInterior⟩
  obtain ⟨t, ht⟩ := FloerTheory.NegativeDefinite.exists_plane_circle_eq u
  have h01 : u.1 0 = Real.cos t ∧ u.1 1 = Real.sin t := by
    have h' := FloerAnalysis.planeIso_apply u.1
    rw [ht] at h'
    exact ⟨by simpa [Complex.exp_ofReal_mul_I_re] using (congrArg Complex.re h').symm,
      by simpa [Complex.exp_ofReal_mul_I_im] using (congrArg Complex.im h').symm⟩
  have hv : Canon.Link.discFlip true (FloerAnalysis.planeIso v.1) = ⟨v.1 0, -v.1 1⟩ := by
    rw [FloerAnalysis.planeIso_apply]
    apply Complex.ext <;> simp [Canon.Link.discFlip]
  have hn : ‖Canon.Link.discFlip true (FloerAnalysis.planeIso v.1)‖ ≤ 1 :=
    ((Complex.norm_conj _).trans (FloerAnalysis.planeIso.norm_map v.1)).trans_le
      (mem_closedBall_zero_iff.1 v.2)
  rw [hS u v t h01.1 h01.2, lowFoot,
    sideCoord_discFlip (fun q => handle g default (boxMap q)) true, ht, ← hv,
    show Complex.exp ((t : ℂ) * Complex.I) = ((Circle.exp t : Circle) : ℂ) from
      (Circle.coe_exp t).symm, FloerTheory.NegativeDefinite.circleDir_coe_circle]
  exact (lowFoot_handle g hR default (q := (Circle.exp t, _)) hn).symm

/-- The framed circle of the tube of a surgery along one component exists. -/
theorem exists_framedSphere_tube [ConnectedSpace N.carrier]
    (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ) :
    ∃ S : Manifold.FramedSphere.Embedding N.orientation 1 2,
      ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
        u.1 0 = Real.cos t → u.1 1 = Real.sin t →
          S.toFun (u, v) = τ default (Circle.exp t, ⟨v.1 0, -v.1 1⟩) := by
  have h : Canon.IsFramedLinkTubes N.orientation.toOther fun _ : Fin 1 => τ default :=
    ⟨fun _ => g.link.tube default, fun i j hij => absurd (Subsingleton.elim i j) hij, inferInstance⟩
  obtain ⟨K, T, hT, hTe, -⟩ := h.exists_tube
  let B : FloerAnalysis.BasedThreeManifold :=
    { N with basepoint := Classical.arbitrary N.carrier }
  refine ⟨FloerAnalysis.traceSphere (X := B) T hT, fun u v t h0 h1 => ?_⟩
  rw [FloerAnalysis.traceSphere_apply_of_cos_sin (X := B) T hT u v h0 h1, hTe 0]
  rfl

end Published3.Links
