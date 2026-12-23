import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.HandleProfile
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.SaddleTube

/-!
# The handle of a saddle flow

The point `(u, v)` of the handle goes, for `|v| < 1`, to the point of the box at `handleBox (u, v)`
flowed for the time `-log (1 - |v|²)`; in the collar of the outgoing end this is the point over the
high foot of `(v / |v|, |v| u)`, which carries it to `|v| = 1`.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.handleMap`: the handle.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsSaddleFlow.injOn_handleMap`,
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsSaddleFlow.contMDiffWithinAt_handleMap`.
-/

open Set Filter Function Topology Manifold

open Canon (exchangeCircles coreCircle circleDir)

open Canon.FlowHandle (boxFlow boxDomain)

open Canon.BorromeanTubes (squeeze)

open FurtherProofs.DInvariant.BordismPresentation.Signature (orbitPoint sidePoint squeezeScale
  squeezeScale_pos)

open scoped Manifold ContDiff

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- The handle `D² × D²`. -/
def handleDisc : Set (ℂ × ℂ) := Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1

/-- The lengths of the coordinates of a point of the handle. -/
theorem mem_handleDisc {q : ℂ × ℂ} : q ∈ handleDisc ↔ ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1 := by
  simp [handleDisc]

/-- The handle has unique derivatives. -/
theorem uniqueMDiffWithinAt_handleDisc {q : ℂ × ℂ} (hq : q ∈ handleDisc) :
    UniqueMDiffWithinAt 𝓘(ℝ, ℂ × ℂ) handleDisc q := by
  refine uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (uniqueDiffWithinAt_convex ((convex_closedBall 0 1).prod (convex_closedBall 0 1)) ?_
      (subset_closure hq))
  exact ⟨0, mem_interior.2 ⟨Metric.ball 0 1 ×ˢ Metric.ball 0 1,
    prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall,
    Metric.isOpen_ball.prod Metric.isOpen_ball, by simp⟩⟩

variable {M N : BordismB.ClosedOrientedManifold 3} {U : Type} [TopologicalSpace U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] {W : BordismB M N}
  [Nonempty N.carrier]

/-- The radius of a point of the handle in the collar of the outgoing end. -/
def handleRadius (φ : ℝ → U → U) (κ' : N.carrier → U) (b : ℂ × ℂ → U) (q : ℂ × ℂ) : ℝ :=
  highProfile (highCoord q).2 * Real.exp (-highTime φ κ' b (highCoord q).1)

/-- The handle of a saddle flow. -/
def handleMap (ι : U → W.carrier) (φ : ℝ → U → U) (κ' : N.carrier → U) (b : ℂ × ℂ → U)
    (C' : EuclideanHalfSpace 1 × N.carrier → W.carrier) (q : ℂ × ℂ) : W.carrier :=
  if ‖q.2‖ < 1 then ι (φ (-Real.log (1 - ‖q.2‖ ^ 2)) (b (handleBox q)))
  else C' (halfLineMk (handleRadius φ κ' b q), highFoot φ κ' b (highCoord q).1)

namespace IsSaddleFlow

variable {ι : U → W.carrier} {φ : ℝ → U → U} {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U}
  {p : U} {κ : M.carrier → U} {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
  (S : IsSaddleFlow W ι φ X b p κ κ' oU C C')

include S

omit [Nonempty N.carrier] in
/-- The box follows the flow. -/
theorem flow_box {a : ℂ × ℂ} (ha : a ∈ boxDomain) {t : ℝ}
    (h : boxFlow t a ∈ (boxDomain : Set (ℂ × ℂ))) : φ t (b a) = b (boxFlow t a) :=
  S.isNarrowBox.isFlowBox.flow_eq a ha t h

/-- Off the core the handle is in the collar of the outgoing end. -/
theorem handleMap_eq_outCollar {q : ℂ × ℂ} (hu : ‖q.1‖ ≤ 1) (hv : q.2 ≠ 0) :
    handleMap ι φ κ' b C' q =
      C' (halfLineMk (handleRadius φ κ' b q), highFoot φ κ' b (highCoord q).1) := by
  unfold handleMap
  split_ifs with h
  · set q' : Circle × ℂ := (circleDir q.2, (‖q.2‖ : ℂ) * q.1) with hq'
    have hpos : 0 < handleRadius φ κ' b q :=
      mul_pos (highProfile_pos (norm_pos_iff.2 hv) h) (Real.exp_pos _)
    have hmem : boxFlow (-Real.log ‖squeeze 1 q.2‖) (handleBox q) ∈
        (boxDomain : Set (ℂ × ℂ)) := by
      rw [boxFlow_handleBox_high hv]
      exact ⟨(BordismPresentation.Signature.sidePoint_mem q').2,
        (BordismPresentation.Signature.sidePoint_mem q').1⟩
    have hb := S.flow_box (handleBox_mem hu) hmem
    rw [boxFlow_handleBox_high hv, ← hq', ← S.orbitPoint_highTime q'] at hb
    have hb' : b (handleBox q) = orbitPoint φ κ'
        (Real.log ‖squeeze 1 q.2‖ + highTime φ κ' b q', highFoot φ κ' b q') := by
      rw [← S.flow_high, ← hb, ← S.isFlow.map_add, add_neg_cancel, S.isFlow.map_zero]
    rw [S.outCollar_mk hpos, hb', S.flow_high]
    refine congrArg (fun t => ι (orbitPoint φ κ' (t, highFoot φ κ' b q'))) ?_
    show _ = -Real.log (highProfile ‖q.2‖ * Real.exp (-highTime φ κ' b q'))
    rw [Real.log_mul (highProfile_pos (norm_pos_iff.2 hv) h).ne' (Real.exp_ne_zero _),
      Real.log_exp, log_highProfile hv h]
    ring
  · rfl

/-- The outer side of the handle is in the outgoing end. -/
theorem handleMap_of_norm_eq_one {q : ℂ × ℂ} (hu : ‖q.1‖ ≤ 1) (hv : ‖q.2‖ = 1) :
    handleMap ι φ κ' b C' q = W.outEnd (highFoot φ κ' b (highCoord q).1) := by
  rw [S.handleMap_eq_outCollar hu (norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)), handleRadius,
    show (highCoord q).2 = 1 from hv]
  simp [highProfile, S.outCollar_zero]

omit [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] S in
/-- Below the outer side the handle is in the interior. -/
theorem handleMap_of_norm_lt_one {q : ℂ × ℂ} (hv : ‖q.2‖ < 1) :
    handleMap ι φ κ' b C' q = ι (φ (-Real.log (1 - ‖q.2‖ ^ 2)) (b (handleBox q))) :=
  if_pos hv

/-- Off the cocore the handle is on the orbits from the incoming end. -/
theorem handleMap_eq_orbitPoint [Nonempty M.carrier] {q : ℂ × ℂ} (hu : ‖q.1‖ ≤ 1) (hu0 : q.1 ≠ 0)
    (hv : ‖q.2‖ < 1) :
    handleMap ι φ κ' b C' q = ι (orbitPoint φ κ
      (lowTime φ κ b (circleDir q.1, (‖q.1‖ : ℂ) * q.2) - Real.log ‖(handleBox q).1‖ -
        Real.log (1 - ‖q.2‖ ^ 2), lowFoot φ κ b (circleDir q.1, (‖q.1‖ : ℂ) * q.2))) := by
  set q' : Circle × ℂ := (circleDir q.1, (‖q.1‖ : ℂ) * q.2) with hq'
  have hmem : boxFlow (Real.log ‖(handleBox q).1‖) (handleBox q) ∈ (boxDomain : Set (ℂ × ℂ)) := by
    rw [boxFlow_handleBox_low hu0]
    exact BordismPresentation.Signature.sidePoint_mem q'
  have hb := S.flow_box (handleBox_mem hu) hmem
  rw [boxFlow_handleBox_low hu0, ← hq', ← S.orbitPoint_lowTime q'] at hb
  have hb' : b (handleBox q) = orbitPoint φ κ
      (-Real.log ‖(handleBox q).1‖ + lowTime φ κ b q', lowFoot φ κ b q') := by
    rw [← S.flow_low, ← hb, ← S.isFlow.map_add, neg_add_cancel, S.isFlow.map_zero]
  rw [handleMap_of_norm_lt_one hv, hb', S.flow_low]
  refine congrArg (fun t => ι (orbitPoint φ κ (t, lowFoot φ κ b q'))) ?_
  ring

/-- The handle is embedded. -/
theorem injOn_handleMap : InjOn (handleMap ι φ κ' b C') handleDisc := by
  intro q hq q₁ hq₁ h
  rw [mem_handleDisc] at hq hq₁
  rcases hq.2.lt_or_eq with hv | hv <;> rcases hq₁.2.lt_or_eq with hv₁ | hv₁
  · rw [handleMap_of_norm_lt_one hv, handleMap_of_norm_lt_one hv₁] at h
    have h' := S.isOpenEmbedding_incl.injective h
    have hc : ∀ x : ℂ, ‖x‖ < 1 → 0 < 1 - ‖x‖ ^ 2 := fun x hx => by nlinarith [norm_nonneg x]
    set d := -(-Real.log (1 - ‖q₁.2‖ ^ 2)) + -Real.log (1 - ‖q.2‖ ^ 2) with hd
    have e : φ d (b (handleBox q)) = b (handleBox q₁) := by
      rw [hd, S.isFlow.map_add, h', S.isFlow.neg_apply]
    have hb := S.isNarrowBox.eq_boxFlow _ (handleBox_mem hq.1) _ (handleBox_mem hq₁.1) _ e
    simp only [Canon.FlowHandle.boxFlow_apply, Prod.ext_iff] at hb
    obtain ⟨hb₁, hb₂⟩ := hb
    have hexp : Real.exp d = (1 - ‖q₁.2‖ ^ 2) / (1 - ‖q.2‖ ^ 2) := by
      rw [hd, neg_neg, ← sub_eq_add_neg, Real.exp_sub, Real.exp_log (hc _ hv₁),
        Real.exp_log (hc _ hv)]
    have hv' : q.2 = q₁.2 := by
      refine injOn_stretch (mem_ball_zero_iff.2 hv) (mem_ball_zero_iff.2 hv₁) ?_
      show _ • squeeze 1 q.2 = _ • squeeze 1 q₁.2
      rw [show squeeze 1 q₁.2 = Real.exp d • squeeze 1 q.2 from hb₂, hexp, smul_smul]
      congr 1
      have := (hc _ hv₁).ne'
      field_simp
    refine Prod.ext ?_ hv'
    rw [show d = 0 by rw [hd, hv']; ring, neg_zero, Real.exp_zero, one_smul] at hb₁
    -- the first coordinate is a monotone radial map
    have hb₁' : handleScale q₁ • q₁.1 = handleScale q • q.1 := hb₁
    have hn := congrArg (fun x : ℂ => ‖x‖ ^ 2) hb₁'
    simp only [norm_smul, mul_pow, Real.norm_of_nonneg (handleScale_pos _).le] at hn
    simp only [handleScale, hv', Real.sq_sqrt (show (0 : ℝ) ≤ (1 + ‖q₁.2‖ ^ 2) /
      (1 + ‖q.1‖ ^ 2 * ‖q₁.2‖ ^ 2) by positivity), Real.sq_sqrt (show (0 : ℝ) ≤ (1 + ‖q₁.2‖ ^ 2) /
      (1 + ‖q₁.1‖ ^ 2 * ‖q₁.2‖ ^ 2) by positivity)] at hn
    field_simp at hn
    have hs : handleScale q₁ = handleScale q := by
      rw [handleScale, handleScale, hv', show ‖q₁.1‖ ^ 2 = ‖q.1‖ ^ 2 by linarith]
    rw [hs] at hb₁'
    exact (smul_right_injective ℂ (handleScale_pos q).ne' hb₁').symm
  · rw [handleMap_of_norm_lt_one hv, S.handleMap_of_norm_eq_one hq₁.1 hv₁] at h
    exact absurd h.symm (S.outEnd_ne_incl _ _)
  · rw [S.handleMap_of_norm_eq_one hq.1 hv, handleMap_of_norm_lt_one hv₁] at h
    exact absurd h (S.outEnd_ne_incl _ _)
  · rw [S.handleMap_of_norm_eq_one hq.1 hv, S.handleMap_of_norm_eq_one hq₁.1 hv₁,
      ← S.outCollar_zero, ← S.outCollar_zero] at h
    have he : highFoot φ κ' b (highCoord q).1 = highFoot φ κ' b (highCoord q₁).1 :=
      (Prod.ext_iff.1 (S.injective_outCollar h)).2
    have h' : highCoord q = highCoord q₁ :=
      Prod.ext (S.isOpenEmbedding_highFoot.2.injective he) (hv.trans hv₁.symm)
    have hne : q.2 ≠ 0 := norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)
    have hne₁ : q₁.2 ≠ 0 := norm_ne_zero_iff.1 (hv₁.trans_ne one_ne_zero)
    simp only [highCoord, Prod.mk.injEq, hv, hv₁, Complex.ofReal_one, one_mul, and_true] at h'
    refine Prod.ext h'.2 ?_
    have h2 := congrArg (fun z : Circle => (z : ℂ)) h'.1
    simpa [Canon.circleDir_coe hne, Canon.circleDir_coe hne₁, hv, hv₁] using h2

/-- The handle is smooth below the outer side, and an immersion. -/
theorem contMDiffAt_handleMap_of_lt {q₀ : ℂ × ℂ} (hu : ‖q₀.1‖ ≤ 1) (hv : ‖q₀.2‖ < 1) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (handleMap ι φ κ' b C') q₀ ∧
      Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (handleMap ι φ κ' b C') q₀) := by
  set G := fun q : ℂ × ℂ => boxFlow (flowShift q₀.2 q.2) (handleBox q)
  set t₀ := -Real.log (1 - ‖q₀.2‖ ^ 2) with ht₀
  have hG₀ : G q₀ = handleBox q₀ := by simp [G, flowShift]
  have hGs : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ G q₀ :=
    (contDiffAt_handleFlow q₀.2 hv).contMDiffAt
  have hmemG : G q₀ ∈ (boxDomain : Set (ℂ × ℂ)) := hG₀.symm ▸ handleBox_mem hu
  have hb : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ b (G q₀) :=
    S.isNarrowBox.isFlowBox.isLocalDiffeomorphAt _ hmemG
  have hflow : ∀ t, ContMDiff (𝓡 4) (𝓡 4) ∞ (φ t) := fun t =>
    S.isFlow.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have heq : handleMap ι φ κ' b C' =ᶠ[𝓝 q₀] fun q => ι (φ t₀ (b (G q))) := by
    filter_upwards [(continuous_snd.norm.tendsto q₀).eventually_lt_const hv,
      hGs.continuousAt.eventually_mem (Canon.FlowHandle.isOpen_boxDomain.mem_nhds hmemG),
      contDiff_handleBox.continuous.continuousAt.eventually_mem
        (Canon.FlowHandle.isOpen_boxDomain.mem_nhds (handleBox_mem hu))] with q hq hq' hq''
    rw [handleMap_of_norm_lt_one hq, ← S.flow_box hq'' hq', ← S.isFlow.map_add]
    congr 2
    rw [ht₀, flowShift]
    ring
  have hι := S.isLocalDiffeomorph_incl
  have hsm : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (fun q => ι (φ t₀ (b (G q)))) q₀ :=
    (hι _).contMDiffAt.comp q₀ ((hflow t₀ _).comp q₀ (hb.contMDiffAt.comp q₀ hGs))
  refine ⟨hsm.congr_of_eventuallyEq heq, ?_⟩
  rw [heq.mfderiv_eq]
  have hd₁ := hb.mdifferentiableAt (by simp)
  have hd₂ := (hflow t₀ (b (G q₀))).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hd₃ := (hι (φ t₀ (b (G q₀)))).mdifferentiableAt (by simp)
  have hGd := hGs.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rw [show (fun q => ι (φ t₀ (b (G q)))) = ι ∘ (φ t₀ ∘ (b ∘ G)) from rfl,
    mfderiv_comp q₀ hd₃ (hd₂.comp q₀ (hd₁.comp q₀ hGd)), mfderiv_comp q₀ hd₂ (hd₁.comp q₀ hGd),
    mfderiv_comp q₀ hd₁ hGd]
  have hGi : Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) G q₀) := by
    rw [mfderiv_eq_fderiv]
    exact injective_fderiv_handleFlow hv
  have hφi : Injective (mfderiv (𝓡 4) (𝓡 4) (φ t₀) (b (G q₀))) := by
    refine Manifold.injective_mfderiv_of_comp_eventuallyEq (g := φ (-t₀)) (Φ := id) hd₂
      ((hflow (-t₀) _).mdifferentiableAt (by simp)) (Eventually.of_forall fun x => ?_) ?_
    · exact S.isFlow.neg_apply t₀ x
    · rw [mfderiv_id]
      exact injective_id
  have hbi := (hb.mfderivToContinuousLinearEquiv (by simp)).injective
  have hιi := ((hι (φ t₀ (b (G q₀)))).mfderivToContinuousLinearEquiv (by simp)).injective
  intro v w hvw
  exact hGi (hbi (hφi (hιi hvw)))

/-- At the outer side the handle is smooth within the handle, and an immersion. -/
theorem contMDiffWithinAt_handleMap_of_eq {q₀ : ℂ × ℂ} (hq₀ : q₀ ∈ handleDisc) (hv : ‖q₀.2‖ = 1) :
    ContMDiffWithinAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (handleMap ι φ κ' b C') handleDisc q₀ ∧
      Injective (mfderivWithin 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (handleMap ι φ κ' b C') handleDisc q₀) := by
  have hne : q₀.2 ≠ 0 := norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)
  obtain ⟨hσd, hσe⟩ := S.isOpenEmbedding_highFoot
  set R := handleRadius φ κ' b
  set F := fun q : ℂ × ℂ => highFoot φ κ' b (highCoord q).1
  have hhc : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (fun q => (highCoord q).1) q₀ :=
    (contMDiffAt_highCoord hne).fst
  have hR : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ R q₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ (fun q => highProfile (highCoord q).2) q₀ :=
      ContMDiffAt.comp (g := highProfile) q₀
        ((show (highCoord q₀).2 = 1 from hv).symm ▸ highProfile_spec.1.contMDiffAt)
        (contMDiffAt_highCoord hne).snd
    exact h1.mul ((Real.contDiff_exp.contMDiff.contMDiffAt).comp q₀
      (((S.contMDiff_highTime _).comp q₀ hhc).neg))
  have hF : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) ∞ F q₀ := (hσd _).contMDiffAt.comp q₀ hhc
  -- within the handle the radius is not negative
  have hR0 : ∀ᶠ q in 𝓝[handleDisc] q₀, 0 ≤ R q ∧ q.2 ≠ 0 ∧ q ∈ handleDisc := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((continuous_snd.tendsto q₀).eventually_ne hne)] with q hq hq0
    refine ⟨mul_nonneg ?_ (Real.exp_pos _).le, hq0, hq⟩
    exact div_nonneg (mul_nonneg (by nlinarith [(mem_handleDisc.1 hq).2, norm_nonneg q.2,
      show (highCoord q).2 = ‖q.2‖ from rfl]) (Real.sqrt_nonneg _)) (norm_nonneg _)
  set g := fun q : ℂ × ℂ => (halfLineMk (R q), F q)
  have heq : handleMap ι φ κ' b C' =ᶠ[𝓝[handleDisc] q₀] C' ∘ g :=
    hR0.mono fun q hq => S.handleMap_eq_outCollar (mem_handleDisc.1 hq.2.2).1 hq.2.1
  have hg : ContMDiffWithinAt 𝓘(ℝ, ℂ × ℂ) ((𝓡∂ 1).prod (𝓡 3)) ∞ g handleDisc q₀ := by
    refine (contMDiffWithinAt_iff_halfLineCoord_comp.2 ?_).prodMk hF.contMDiffWithinAt
    exact hR.contMDiffWithinAt.congr_of_eventuallyEq_of_mem
      (hR0.mono fun q hq => halfLineCoord_mk_of_nonneg hq.1) hq₀
  have hC := S.isLocalDiffeomorph_outCollar (g q₀)
  refine ⟨(hC.contMDiffAt.comp_contMDiffWithinAt q₀ hg).congr_of_eventuallyEq_of_mem heq hq₀, ?_⟩
  have hu := uniqueMDiffWithinAt_handleDisc hq₀
  rw [heq.mfderivWithin_eq_of_mem hq₀, mfderiv_comp_mfderivWithin q₀
    (hC.mdifferentiableAt (by simp)) (hg.mdifferentiableWithinAt (by simp)) hu]
  refine (hC.mfderivToContinuousLinearEquiv (by simp)).injective.comp ?_
  -- read the half line in the line
  set P : EuclideanHalfSpace 1 × N.carrier → ℝ × N.carrier := Prod.map halfLineCoord id
  have hP : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ P :=
    contMDiff_halfLineCoord.prodMap contMDiff_id
  set G := fun q : ℂ × ℂ => (R q, F q)
  have hG : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G q₀ :=
    (hR.prodMk hF).mdifferentiableAt (by simp)
  have hPg : P ∘ g =ᶠ[𝓝[handleDisc] q₀] G :=
    hR0.mono fun q hq => Prod.ext (halfLineCoord_mk_of_nonneg hq.1) rfl
  have key : Injective (mfderivWithin 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (P ∘ g) handleDisc q₀) := by
    rw [hPg.mfderivWithin_eq_of_mem hq₀, mfderivWithin_eq_mfderiv hu hG]
    -- undo the foot and the time
    let P₂ : ℝ × N.carrier → (Circle × ℂ) × ℝ := fun z =>
      (invFun (highFoot φ κ' b) z.2,
        z.1 * Real.exp (highTime φ κ' b (invFun (highFoot φ κ' b) z.2)))
    have hinv : ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (invFun (highFoot φ κ' b)) (F q₀) :=
      (hσd.toPartialDiffeomorphOfInjective hσe.injective).symm.contMDiffOn_toFun.contMDiffAt
        (hσd.isOpen_range.mem_nhds (mem_range_self _))
    have hP₂ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) P₂
        (G q₀) :=
      ((hinv.comp (G q₀) contMDiffAt_snd).prodMk (contMDiffAt_fst.mul
        (Real.contDiff_exp.contMDiff.contMDiffAt.comp (G q₀) ((S.contMDiff_highTime _).comp (G q₀)
          (hinv.comp (G q₀) contMDiffAt_snd))))).mdifferentiableAt (by simp)
    refine Manifold.injective_mfderiv_of_comp_eventuallyEq
      (Φ := Prod.map id highProfile ∘ highCoord)
      hG hP₂ (Eventually.of_forall fun q => ?_) ?_
    · simp only [P₂, G, F, R, comp_apply, handleRadius, leftInverse_invFun hσe.injective _,
        Prod.map_apply', id_eq]
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    · have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) highProfile (highCoord q₀).2 :=
        (show (highCoord q₀).2 = 1 from hv).symm ▸
          highProfile_spec.1.contMDiffAt.mdifferentiableAt (by simp)
      rw [mfderiv_comp (g := Prod.map id highProfile) (f := highCoord) q₀
          (mdifferentiableAt_id.prodMap hm)
        ((contMDiffAt_highCoord hne).mdifferentiableAt (by simp)),
        mfderiv_prodMap mdifferentiableAt_id hm, mfderiv_id]
      have hpi : Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) highProfile (highCoord q₀).2) := by
        rw [show (highCoord q₀).2 = 1 from hv, mfderiv_eq_fderiv]
        have key : ∀ s t : ℝ, fderiv ℝ highProfile 1 s = fderiv ℝ highProfile 1 t → s = t :=
          fun s t hst => by
            rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv] at hst
            exact smul_left_injective ℝ highProfile_spec.2.ne hst
        exact key
      intro v w hvw
      exact injective_mfderiv_highCoord hne (Prod.map_injective.2 ⟨injective_id, hpi⟩ hvw)
  rw [mfderiv_comp_mfderivWithin q₀ ((hP _).mdifferentiableAt (by simp))
    (hg.mdifferentiableWithinAt (by simp)) hu] at key
  exact Injective.of_comp key

/-- The handle is smooth within itself, and an immersion. -/
theorem contMDiffWithinAt_handleMap {q : ℂ × ℂ} (hq : q ∈ handleDisc) :
    ContMDiffWithinAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (handleMap ι φ κ' b C') handleDisc q ∧
      Injective (mfderivWithin 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (handleMap ι φ κ' b C') handleDisc q) := by
  obtain ⟨hu, hv⟩ := mem_handleDisc.1 hq
  rcases hv.lt_or_eq with hv | hv
  · obtain ⟨h, h'⟩ := S.contMDiffAt_handleMap_of_lt hu hv
    refine ⟨h.contMDiffWithinAt, ?_⟩
    rwa [mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_handleDisc hq)
      (h.mdifferentiableAt (by simp))]
  · exact S.contMDiffWithinAt_handleMap_of_eq hq hv

end IsSaddleFlow

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
