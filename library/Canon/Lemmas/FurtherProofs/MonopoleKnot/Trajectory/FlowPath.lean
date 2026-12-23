/-
Flow lines of pairs as converging paths of sections.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.GradientBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Orthogonal
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Rate
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.SliceTerm

/-!
# Flow lines as paths of sections

A flow line of pairs tends to its ends in every order, and its velocity solves the linearised
equation and is orthogonal to the gauge orbits.  So it is bounded with all its derivatives in every
order.  If the ends are non-degenerate, the velocity decays exponentially in every order, and so the
flow line converges exponentially.

## Main definition

* `FurtherProofs.MonopoleKnot.pairSection`: a smooth pair as a section.

## Main results

* `FurtherProofs.MonopoleKnot.IsFlowLine.isConvergingPath`: flow lines are converging paths.
* `FurtherProofs.MonopoleKnot.IsFlowLine.isExponentialPath`: exponential convergence.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold MeasureTheory MonopoleFloer UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields jetNorm_nonneg)
open FarTopology.InstantonClosed.Cylinder (IsBddFieldPath)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section Sections

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x : MonopoleFloer.Field Y}

variable (he) in
/-- The section `(0, x)` of a smooth pair. -/
def pairSection (hx : IsSmoothField x) : FrameFields he SpinorPair :=
  .mk he (extendedSection (0, x)) (contMDiff_extendedSection ⟨contMDiff_const, hx⟩)

/-- The extended Hessian at the pair of a section, in terms of the free operator. -/
theorem freeOperator_sub_pairTerm (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hq : IsSmoothMap q) (hx : IsSmoothField x) :
    freeOperator hn - pairTerm hn hq (pairSection he hx) = -sliceOperator hn hq hx := by
  have key : ∀ {x' : MonopoleFloer.Field Y} (hx' : IsSmoothField x'), x' = x →
      sliceOperator hn hq hx' = sliceOperator hn hq hx := by
    rintro _ _ rfl
    rfl
  rw [pairTerm, key (isSmoothExtended_symm (pairSection he hx).contMDiff).2 (by
    rw [pairSection, FrameFields.coe_mk, LinearEquiv.symm_apply_apply]), sub_add_cancel_right]

/-- The extended Hessian on a variation orthogonal to the gauge orbit. -/
theorem sliceOperator_pairSection (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hq : IsSmoothMap q) (hx : IsSmoothField x) {h : MonopoleFloer.Field Y} (hh : IsSmoothField h)
    (h0 : orbitAdjoint he u x h = 0) : sliceOperator hn hq hx (pairSection he hh) =
      pairSection he (isSmoothField_fieldDerivative (isSmoothMap_gradient hn hq) hx hh) := by
  refine FrameFields.ext' ?_
  rw [coe_sliceOperator, pairSection, FrameFields.coe_mk, LinearEquiv.symm_apply_apply, pairHessian,
    h0, orbitDirection_zero, add_zero]
  rfl

/-- The velocity of the sections of a smooth path. -/
theorem hasDerivAt_pairSection {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (t : ℝ)
    (y : Y) : HasDerivAt (fun s => pairSection he (isSmoothField_slice hz s) y)
      (pairSection he (isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) t) y) t :=
  (extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_timeDeriv hz t y).1.prodMk
      (hasDerivAt_timeDeriv hz t y).2))

end Sections

section Closed

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {x y : MonopoleFloer.Field Y}
  {z : ℝ → MonopoleFloer.Field Y}

omit [T2Space Y] in
/-- The sections of pairs are bounded by the pairs, in every order. -/
theorem exists_norm_embed_pairSection_le {T : Module.End ℝ (FrameFields e.isFrame SpinorPair)}
    {hT : SolvableOperator T} (h : IsJetScale hT) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : MonopoleFloer.Field Y) (hx : IsSmoothField x),
        ‖hT.embed n (pairSection e.isFrame hx)‖ ≤ C * fieldNorm e.toFun n x := by
  obtain ⟨A, hA⟩ := h.exists_norm_embed_le n
  obtain ⟨B, hB⟩ := exists_jetNorm_extendedSection_le e.isFrame n
  refine ⟨|A| * |B|, by positivity, fun x hx => (hA _).trans ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_abs_self A) (jetNorm_nonneg _ _)).trans
    (mul_le_mul_of_nonneg_left ((hB x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self B)
      (Real.sqrt_nonneg _))) (abs_nonneg A))

/-- Pairs that converge smoothly have sections that converge in every order. -/
theorem tendsto_embed_pairSection {T : Module.End ℝ (FrameFields e.isFrame SpinorPair)}
    {hT : SolvableOperator T} (h : IsJetScale hT) {l : Filter ℝ} (hz : ∀ t, IsSmoothField (z t))
    (hx : IsSmoothField x) (hl : TendsToField e.toFun l z x) (n : ℕ) :
    Tendsto (fun t => hT.embed n (pairSection e.isFrame (hz t))) l
      (𝓝 (hT.embed n (pairSection e.isFrame hx))) := by
  obtain ⟨C, -, hC⟩ := exists_norm_embed_pairSection_le h n
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := ((tendsToField_iff e.isFrame hz hx).1 hl n).const_mul C
  rw [mul_zero] at h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h1
  have hd : IsSmoothField (z t - x) := ⟨(hz t).1.sub hx.1, (hz t).2.sub hx.2⟩
  have h2 : pairSection e.isFrame (hz t) - pairSection e.isFrame hx = pairSection e.isFrame hd :=
    FrameFields.ext' ((map_sub extendedSection (0, z t) (0, x)).symm.trans
      (congrArg extendedSection (Prod.ext (sub_zero _) rfl)))
  rw [← map_sub, h2]
  exact hC _ hd

variable [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}

include hu hu0

/-- Along pairs that converge to a critical point the gradient tends to zero. -/
theorem tendsto_fieldNorm_gradient (hq : IsTame e.isFrame u q) {l : Filter ℝ}
    (hz : ∀ t, IsSmoothField (z t)) (hx : IsStationary e.isFrame u q x)
    (hl : TendsToField e.toFun l z x) (k : ℕ) :
    Tendsto (fun t => fieldNorm e.toFun k (gradient e.isFrame u q (z t))) l (𝓝 0) := by
  obtain ⟨ε, hε, C, -, hC⟩ := exists_fieldNorm_gradient_near hu hu0 hq (k := k + 2) (by omega)
    hx.smooth
  have h1 := (tendsToField_iff e.isFrame hz hx.smooth).1 hl
  have h2 := (h1 (k + 2 + 1)).const_mul C
  rw [mul_zero] at h2
  refine squeeze_zero' (.of_forall fun t => Real.sqrt_nonneg _) ?_ h2
  filter_upwards [(h1 (k + 2)).eventually_le_const hε] with t ht
  have h3 := hC (z t) (hz t) ht
  rw [hx.gradient_eq_zero, sub_zero] at h3
  exact (fieldNorm_mono (by omega) _).trans h3

omit [ConnectedSpace Y] in
/-- **The velocity of a flow line** solves the linearised equation. -/
theorem hasDerivAt_velocity (hT : SolvableOperator (freeOperator (he := e.isFrame) hn))
    (hq : IsTame e.isFrame u q) (hz : IsSmoothFamily z)
    (hflow : ∀ t, timeDeriv 1 z t = -gradient e.isFrame u q (z t)) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => hT.embed n (pairSection e.isFrame
        (isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) s)))
      (hT.embed n (-sliceOperator hn hq.isSmoothMap (isSmoothField_slice hz t)
        (pairSection e.isFrame
          (isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) t)))) t := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz 1
  have hg := isSmoothMap_gradient hn hq.isSmoothMap
  have hs := isSmoothField_slice hz t
  have hgt := isSmoothField_apply hg hs
  refine h.hasDerivAt_embed (isSmoothFamily_pathSection ⟨_, hv⟩) (fun y => ?_) n
  refine (hasDerivAt_pairSection hv t y).congr_deriv (congrFun (congrArg DFunLike.coe ?_) y)
  have h1 : pairSection e.isFrame (isSmoothField_slice hv t) = -pairSection e.isFrame hgt := by
    refine FrameFields.ext' (Eq.trans ?_ (map_neg extendedSection
      (0, gradient e.isFrame u q (z t))))
    exact congrArg extendedSection (Prod.ext neg_zero.symm (hflow t))
  rw [h1, map_neg, neg_neg, sliceOperator_pairSection hn _ _ _ (orbitAdjoint_gradient hu hu0 hq hs)]
  refine FrameFields.ext' (congrArg (fun h => extendedSection (0, h)) ?_)
  have h2 := hg.fieldDerivative_smul hs hgt (-1)
  rw [neg_one_smul, neg_one_smul, ← hflow t] at h2
  have h3 := hg.hasDerivAt_comp hz t
  rw [h2] at h3
  rw [funext hflow, timeDeriv_one]
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · exact (h3 y).1.neg.deriv.trans (neg_neg _)
  · exact (h3 y).2.neg.deriv.trans (neg_neg _)

variable (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) (hq : IsTame e.isFrame u q)
  (hz : IsFlowLine e.isFrame u q x y z)

include hq

/-- **Flow lines are converging paths** of sections, and their velocities are bounded with all
derivatives. -/
theorem IsFlowLine.isConvergingPath (hx : IsStationary e.isFrame u q x)
    (hy : IsStationary e.isFrame u q y) : IsConvergingPath hT (pairSection e.isFrame hx.smooth)
      (pairSection e.isFrame hy.smooth) (fun t =>
        pairSection e.isFrame (isSmoothField_slice hz.smooth t)) ∧
    IsBddFieldPath hT fun t => pairSection e.isFrame
      (isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz.smooth 1) t) := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hs := isSmoothField_slice hz.smooth
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz.smooth 1
  have hg := isSmoothMap_gradient hn hq.isSmoothMap
  have hx' := tendsto_embed_pairSection h hs hx.smooth hz.tendsto_atBot
  have hy' := tendsto_embed_pairSection h hs hy.smooth hz.tendsto_atTop
  have hp : ∀ n t, HasDerivAt (fun s => hT.embed n (pairSection e.isFrame (hs s)))
      (hT.embed n (pairSection e.isFrame (isSmoothField_slice hv t))) t := fun n t =>
    h.hasDerivAt_embed (isSmoothFamily_pathSection ⟨z, hz.smooth⟩)
      (hasDerivAt_pairSection hz.smooth t) n
  have hb := isBddFieldPath_of_flow (isSmoothTerm_pairTerm hu hu0 hn hq hT) hp (fun n t => by
    rw [← LinearMap.sub_apply, freeOperator_sub_pairTerm]
    exact hasDerivAt_velocity hu hu0 hT hq hz.smooth hz.flow n t) (fun n =>
      exists_isCompact_of_tendsto (continuous_iff_continuousAt.2 fun t => (hp n t).continuousAt)
        (hx' n) (hy' n)) fun n => by
    obtain ⟨C, -, hC⟩ := exists_norm_embed_pairSection_le h n
    have h1 : ∀ {l : Filter ℝ} {x : MonopoleFloer.Field Y}, IsStationary e.isFrame u q x →
        TendsToField e.toFun l z x →
          Tendsto (fun t => hT.embed n (pairSection e.isFrame (isSmoothField_slice hv t))) l
            (𝓝 0) := fun {l x} hx hl => by
      have h2 := (tendsto_fieldNorm_gradient hu hu0 hq hs hx hl n).const_mul C
      rw [mul_zero] at h2
      refine squeeze_zero_norm (fun t => (hC _ _).trans_eq ?_) h2
      rw [hz.flow t, ← neg_one_smul ℝ, fieldNorm_smul e.isFrame n (isSmoothField_apply hg (hs t)),
        abs_neg, abs_one, one_mul]
    have h2 := h.continuous_embed (isSmoothFamily_pathSection ⟨_, hv⟩) n
    obtain ⟨L, hL, hLw⟩ := exists_isCompact_of_tendsto h2 (h1 hx hz.tendsto_atBot)
      (h1 hy hz.tendsto_atTop)
    obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn continuousOn_id
    exact ⟨M, fun t => hM _ (hLw t)⟩
  exact ⟨⟨hb.1, hx', hy'⟩, hb.2⟩

variable (hx : IsMonopole e.isFrame u q x) (hy : IsMonopole e.isFrame u q y)

include hx

/-- At a non-degenerate monopole the extended Hessian has no kernel. -/
theorem IsMonopole.injective_sub_pairTerm
    (hN : MonopoleFloer.IsNondegenerate e.isFrame u q (blowUp e.toFun x)) : Function.Injective
      (freeOperator hn - pairTerm hn hq.isSmoothMap (pairSection e.isFrame hx.smooth)) := by
  rw [freeOperator_sub_pairTerm]
  exact neg_injective.comp ((hx.isNondegenerate_blowUp_iff hu hu0 hq).1 hN).1

include hy

/-- **Flow lines between non-degenerate monopoles converge exponentially** in every order. -/
theorem IsFlowLine.isExponentialPath
    (hxN : MonopoleFloer.IsNondegenerate e.isFrame u q (blowUp e.toFun x))
    (hyN : MonopoleFloer.IsNondegenerate e.isFrame u q (blowUp e.toFun y)) :
    IsExponentialPath hT (pairSection e.isFrame hx.smooth) (pairSection e.isFrame hy.smooth)
      fun t => pairSection e.isFrame (isSmoothField_slice hz.smooth t) := by
  obtain ⟨hc, hb⟩ := hz.isConvergingPath hu hu0 hT hq hx.1 hy.1
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz.smooth 1
  obtain ⟨M, hM⟩ := (hb 0 0).exists_bound
  obtain ⟨δ, hδ, hw⟩ := hc.exists_mem_weightedPaths (isSmoothTerm_pairTerm hu hu0 hn hq hT)
    (hasSmoothCore_freeOperator hu hu0 hn hT) (hx.injective_sub_pairTerm hu hu0 hq hxN)
    (hy.injective_sub_pairTerm hu hu0 hq hyN)
    (h.contDiff_embed (isSmoothFamily_pathSection ⟨_, hv⟩)) (fun t => by
      rw [Pi.zero_apply, zero_add, ← LinearMap.sub_apply, freeOperator_sub_pairTerm]
      exact hasDerivAt_velocity hu hu0 hT hq hz.smooth hz.flow 0 t) (C := M ^ 2) fun t => by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M ^ 2) (a := t) (b := t + 1)
      (f := fun s => ‖pairSection e.isFrame (isSmoothField_slice hv s)‖ ^ 2) fun s _ => by
        rw [norm_pow, norm_norm, ← Completion.norm_coe]
        exact pow_le_pow_left₀ (norm_nonneg _) (hM s) 2
    rw [add_sub_cancel_left, abs_one, mul_one] at h1
    exact (le_abs_self _).trans h1
  exact ⟨hc, δ, hδ, _, hw, fun n t => h.hasDerivAt_embed
    (isSmoothFamily_pathSection ⟨z, hz.smooth⟩) (hasDerivAt_pairSection hz.smooth t) n⟩

end Closed

end FurtherProofs.MonopoleKnot
