import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleCobordism
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.LevelFamily

/-!
# A field on the handles of a surgery

On a handle `ℂ × ℂ` of the handles of a surgery, with height `|Y|² - |X|²`, the field `(-X, Y)`
keeps the tube point `(X / |X|, |X| Y)` and raises the height.  Scaled away from a small ball so
that it raises the height at rate one, it continues over the levels as the unit field of the time.

## Main definitions

* `FloerTheory.NegativeDefinite.Trace.traceField g`: the field.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.traceField_level`: it is the time
  field off the small balls.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.contMDiff_traceField`: it is smooth.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.rate_traceField_pos`: it raises the
  height off the centres. -/

open scoped Manifold ContDiff Topology

open Set Function Filter BordismPresentation.Signature BordismPresentation.Signature.HandleCobordism

open Canon (IsFramedSurgeryGluing coreCircle circleDir circleDir_coe differential)

open Canon.RokhlinTrace (handleTube)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

/-- The squared radius of a point of a handle. -/
def handleSize (p : ℂ × ℂ) : ℝ := ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2

/-- One on the ball of squared radius `1 / 32`, zero off that of `1 / 16`. -/
def handleCutoff (p : ℂ × ℂ) : ℝ := Real.smoothTransition (2 - 32 * handleSize p)

/-- The factor by which `(-X, Y)` is scaled. -/
def handleSpeed (p : ℂ × ℂ) : ℝ :=
  handleCutoff p + (1 - handleCutoff p) / (2 * handleSize p)

/-- The field on a handle. -/
def handleVel (p : ℂ × ℂ) : ℂ × ℂ := handleSpeed p • (-p.1, p.2)

/-- The squared radius is not negative. -/
theorem handleSize_nonneg (p : ℂ × ℂ) : 0 ≤ handleSize p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Only the centre has radius zero. -/
theorem handleSize_pos {p : ℂ × ℂ} (hp : p ≠ 0) : 0 < handleSize p := by
  refine (handleSize_nonneg p).lt_of_ne fun h => hp ?_
  obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
  exact Prod.ext (by simpa using h₁) (by simpa using h₂)

/-- The squared radius is smooth. -/
theorem contDiff_handleSize : ContDiff ℝ ∞ handleSize :=
  (contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ)

/-- The cut-off is smooth. -/
theorem contDiff_handleCutoff : ContDiff ℝ ∞ handleCutoff :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_handleSize))

/-- Near the centre the factor is one. -/
theorem handleSpeed_eq_one {p : ℂ × ℂ} (hp : handleSize p ≤ 1 / 32) : handleSpeed p = 1 := by
  simp [handleSpeed, handleCutoff, Real.smoothTransition.one_of_one_le
    (show (1 : ℝ) ≤ 2 - 32 * handleSize p by linarith)]

/-- Away from the centre the factor makes the height rise at rate one. -/
theorem handleSpeed_eq_inv {p : ℂ × ℂ} (hp : 1 / 16 ≤ handleSize p) :
    handleSpeed p = (2 * handleSize p)⁻¹ := by
  simp [handleSpeed, handleCutoff, Real.smoothTransition.zero_of_nonpos
    (show 2 - 32 * handleSize p ≤ 0 by linarith)]

/-- The field on a handle is smooth. -/
theorem contDiff_handleVel : ContDiff ℝ ∞ handleVel := by
  have hV : ContDiff ℝ ∞ fun p : ℂ × ℂ => (-p.1, p.2) := contDiff_fst.neg.prodMk contDiff_snd
  suffices h : ContDiff ℝ ∞ handleSpeed from h.smul hV
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p = 0
  · subst hp
    refine contDiffAt_const.congr_of_eventuallyEq (f₁ := handleSpeed) (f := fun _ => 1) ?_
    filter_upwards [contDiff_handleSize.continuous.continuousAt.eventually
      (eventually_lt_nhds (show handleSize 0 < 1 / 32 by norm_num [handleSize]))] with q hq
      using handleSpeed_eq_one hq.le
  · exact contDiff_handleCutoff.contDiffAt.add
      ((contDiff_const.sub contDiff_handleCutoff).contDiffAt.div
        (contDiff_const.mul contDiff_handleSize).contDiffAt
        (mul_pos two_pos (handleSize_pos hp)).ne')

/-- The factor is positive off the centre. -/
theorem handleSpeed_pos {p : ℂ × ℂ} (hp : p ≠ 0) : 0 < handleSpeed p := by
  have hs := handleSize_pos hp
  rcases (Real.smoothTransition.le_one (2 - 32 * handleSize p)).lt_or_eq with h | h
  · exact add_pos_of_nonneg_of_pos (Real.smoothTransition.nonneg _)
      (div_pos (sub_pos.2 h) (mul_pos two_pos hs))
  · simp [handleSpeed, handleCutoff, h]

/-- The height of a handle has, at a point, rate twice the squared radius along `(-X, Y)`. -/
theorem fderiv_height_handle (p : ℂ × ℂ) :
    fderiv ℝ (fun q : ℂ × ℂ => ‖q.2‖ ^ 2 - ‖q.1‖ ^ 2) p (handleVel p) =
      2 * handleSpeed p * handleSize p := by
  have h₁ := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℂ) (p := p)).norm_sq
  have h₂ := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ) (p := p)).norm_sq
  rw [(h₁.fun_sub h₂).fderiv]
  simp only [handleVel, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    innerSL_apply_apply, Prod.smul_fst, Prod.smul_snd, inner_smul_right, inner_neg_right,
    real_inner_self_eq_norm_sq, handleSize, nsmul_eq_mul]
  ring

variable {N N' : BordismB.ClosedOrientedManifold 3} {ι : Type} {τ : ι → Circle × ℂ → N.carrier}
  {σ : ι → Circle × ℂ → N'.carrier} {ψ : N.carrier → N'.carrier}
  (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ)

include g in
/-- **The field of a handle keeps the tube point.**  Off the cocore it moves only the time. -/
theorem mfderiv_timeTube_handleVel (i : ι) {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    differential 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (timeTube (τ i)) p (handleVel p) =
      (2 * handleSpeed p * handleSize p, (0 : EuclideanSpace ℝ (Fin 3))) := by
  have hd := (isLocalDiffeomorphAt_timeTube g i hp).mdifferentiableAt (by simp)
  set γ : ℝ → ℂ × ℂ := fun t => (Real.exp (-t) • p.1, Real.exp t • p.2)
  have hγ : HasDerivAt γ (-p.1, p.2) 0 := by
    have h₁ : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
      simpa using (hasDerivAt_neg' (x := (0 : ℝ))).exp
    have h₂ : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
    exact ((h₁.smul_const p.1).prodMk (h₂.smul_const p.2)).congr_deriv (by simp)
  have hγ0 : γ 0 = p := by simp [γ]
  have htube : ∀ t, (handleTube (γ t)).1 = (handleTube p).1 := fun t => by
    have hne : Real.exp (-t) • p.1 ≠ 0 := smul_ne_zero (Real.exp_ne_zero _) hp
    refine Prod.ext (Circle.ext ?_) ?_
    · show (circleDir (Real.exp (-t) • p.1) : ℂ) = circleDir p.1
      rw [circleDir_coe hne, circleDir_coe hp, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
        Complex.real_smul, Complex.ofReal_mul, mul_inv, mul_mul_mul_comm,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)), one_mul]
    · show ((‖Real.exp (-t) • p.1‖ : ℝ) : ℂ) * (Real.exp t • p.2) = (‖p.1‖ : ℂ) * p.2
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), Complex.real_smul,
        Complex.ofReal_mul, mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, Complex.ofReal_one, one_mul]
  have hht : HasDerivAt (fun t => (handleTube (γ t)).2) (2 * handleSize p) 0 := by
    have h : (fun t => (handleTube (γ t)).2) = fun t => ‖(γ t).2‖ ^ 2 - ‖(γ t).1‖ ^ 2 := rfl
    rw [h]
    have h₁ : HasDerivAt (fun t => ‖(γ t).2‖ ^ 2) (2 * inner ℝ (γ 0).2 p.2) 0 :=
      ((hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt 0 hγ).norm_sq
    have h₂ : HasDerivAt (fun t => ‖(γ t).1‖ ^ 2) (2 * inner ℝ (γ 0).1 (-p.1)) 0 :=
      ((hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt 0 hγ).norm_sq
    rw [hγ0] at h₁ h₂
    refine (h₁.sub h₂).congr_deriv ?_
    simp only [inner_neg_right, real_inner_self_eq_norm_sq, handleSize]
    ring
  have hl : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (timeTube (τ i) ∘ γ) 0
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * handleSize p)).prod 0) := by
    have he : timeTube (τ i) ∘ γ = fun t => ((handleTube (γ t)).2, τ i (handleTube p).1) :=
      funext fun t => Prod.ext rfl (congrArg (τ i) (htube t))
    rw [he]
    exact hht.hasFDerivAt.hasMFDerivAt.prodMk (hasMFDerivAt_const _ _)
  have hr := (hγ0.symm ▸ hd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
    (timeTube (τ i)) (γ 0)).hasMFDerivAt.comp 0 hγ.hasFDerivAt.hasMFDerivAt
  have hu : differential 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (timeTube (τ i)) p (-p.1, p.2) =
      (2 * handleSize p, (0 : EuclideanSpace ℝ (Fin 3))) := by
    have hLR := hasMFDerivAt_unique hr hl
    rw [hγ0] at hLR
    change (differential 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (timeTube (τ i)) p).comp
      (ContinuousLinearMap.toSpanSingleton ℝ ((-p.1, p.2) : ℂ × ℂ)) =
        (((1 : ℝ →L[ℝ] ℝ).smulRight (2 * handleSize p)).prod (0 : ℝ →L[ℝ]
          EuclideanSpace ℝ (Fin 3))) at hLR
    simpa using DFunLike.congr_fun hLR (1 : ℝ)
  rw [handleVel, map_smul, hu]
  refine Prod.ext ?_ (smul_zero _)
  show handleSpeed p * (2 * handleSize p) = _
  ring

variable [Nonempty N.carrier]

open Classical in
/-- The field: on the handles the scaled `(-X, Y)`, elsewhere the unit field of the time. -/
def traceField (x : Carrier g) : EuclideanSpace ℝ (Fin 4) :=
  if h : ∃ i p, handle g i p = x then
    differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (handle g h.choose) h.choose_spec.choose
      (handleVel h.choose_spec.choose)
  else if h : ∃ q ∈ levelDomain g, level g q = x then
    differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (level g) h.choose ((1 : ℝ), 0)
  else 0

/-- The small balls of the handles. -/
def thinBalls : Set (Carrier g) := ⋃ i, handle g i '' {p | handleSize p ≤ 1 / 16}

/-- The small balls are closed. -/
theorem isClosed_thinBalls : IsClosed (thinBalls g) := by
  have := g.link.finite
  refine isClosed_iUnion_of_finite fun i => (IsCompact.image
    ((isCompact_closedBall (0 : ℂ × ℂ) 1).of_isClosed_subset
      (isClosed_le contDiff_handleSize.continuous continuous_const) fun p hp => ?_)
    (isLocalDiffeomorph_handle g i).contMDiff.continuous).isClosed
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  have hp' : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1 / 16 := hp
  exact max_le (by nlinarith [norm_nonneg p.1, sq_nonneg ‖p.2‖])
    (by nlinarith [norm_nonneg p.2, sq_nonneg ‖p.1‖])

/-- The field on a handle. -/
theorem traceField_handle (i : ι) (p : ℂ × ℂ) : traceField g (handle g i p) =
    differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (handle g i) p (handleVel p) := by
  have h : ∃ j q, handle g j q = handle g i p := ⟨i, p, rfl⟩
  have key : ∀ j q, handle g j q = handle g i p →
      differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (handle g j) q (handleVel q) =
        differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (handle g i) p (handleVel p) := fun j q e => by
    obtain ⟨rfl, rfl⟩ := (handle_eq_iff g).1 e
    rfl
  rw [traceField, dif_pos h]
  exact key _ _ h.choose_spec.choose_spec

/-- **Off the small balls the field is the unit field of the time.** -/
theorem traceField_level {q : ℝ × N.carrier} (hq : q ∈ levelDomain g)
    (hb : level g q ∉ thinBalls g) : traceField g (level g q) =
      differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (level g) q ((1 : ℝ), 0) := by
  by_cases h : ∃ i p, handle g i p = level g q
  · obtain ⟨i, p, hp⟩ := h
    obtain ⟨hp0, rfl⟩ := (level_eq_handle_iff g hq).1 hp.symm
    have hs : 1 / 16 ≤ handleSize p := le_of_lt (lt_of_not_ge fun hle =>
      hb (hp ▸ mem_iUnion.2 ⟨i, mem_image_of_mem _ hle⟩))
    rw [← hp, traceField_handle]
    have he : handle g i =ᶠ[𝓝 p] level g ∘ timeTube (τ i) := by
      filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds
        (show p ∈ Prod.fst ⁻¹' {x : ℂ | x ≠ 0} from hp0)] with r hr using handle_eq_level g i hr
    refine (DFunLike.congr_fun (he.mfderiv_eq.trans (mfderiv_comp p ((isLocalDiffeomorphAt_level g
      (timeTube_mem_levelDomain g i hp0)).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_timeTube g i hp0).mdifferentiableAt (by simp)))) (handleVel p)).trans ?_
    show differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (level g) (timeTube (τ i) p)
      (differential 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (timeTube (τ i)) p (handleVel p)) = _
    rw [mfderiv_timeTube_handleVel g i hp0, handleSpeed_eq_inv hs]
    congr 1
    refine Prod.ext ?_ rfl
    have := handleSize_pos (p := p) fun h0 => hp0 (by simp [h0])
    show 2 * (2 * handleSize p)⁻¹ * handleSize p = 1
    field_simp
  · have h' : ∃ q' ∈ levelDomain g, level g q' = level g q := ⟨q, hq, rfl⟩
    rw [traceField, dif_neg h, dif_pos h']
    have he := injOn_level g h'.choose_spec.1 hq h'.choose_spec.2
    exact congrArg (fun r => differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (level g) r ((1 : ℝ), 0)) he

/-- A point is on a handle or over the domain of the levels off the small balls. -/
theorem exists_handle_or_level (x : Carrier g) : (∃ i p, handle g i p = x) ∨
    ∃ q ∈ levelDomain g, level g q = x ∧ x ∉ thinBalls g := by
  by_cases h : ∃ i p, handle g i p = x
  · exact .inl h
  obtain ⟨q, hq, rfl⟩ | ⟨i, w, rfl⟩ := exists_level_or_cocore g x
  · refine .inr ⟨q, hq, rfl, fun hb => h ?_⟩
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hb
    exact ⟨i, p, hp⟩
  · exact absurd ⟨i, _, rfl⟩ h

/-- The field is smooth. -/
theorem contMDiff_traceField : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
    fun x => (⟨x, traceField g x⟩ : TangentBundle (𝓡 4) (Carrier g)) := by
  intro x
  obtain ⟨i, p, rfl⟩ | ⟨q, hq, rfl, hb⟩ := exists_handle_or_level g x
  · have hd := isLocalDiffeomorph_handle g i
    have hV : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ).tangent ∞
        fun r => (⟨r, handleVel r⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) :=
      (contMDiff_vectorSpace_iff_contDiff (V := handleVel)).2 contDiff_handleVel
    have h : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡 4).tangent ∞ ((tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (handle g i)) ∘
        fun r => (⟨r, handleVel r⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ))) :=
      (hd.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp hV
    refine (h.contMDiffAt.comp _ (hd p).localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(hd p).localInverse.open_source.mem_nhds
      (hd p).localInverse_mem_source] with y hy
    conv_lhs => rw [← (hd p).localInverse_right_inv hy]
    show (⟨handle g i _, traceField g (handle g i _)⟩ : TangentBundle (𝓡 4) (Carrier g)) = _
    rw [traceField_handle]
    rfl
  · have hl := isLocalDiffeomorphAt_level g hq
    have hlev : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (level g) (levelDomain g) :=
      fun r hr => (isLocalDiffeomorphAt_level g hr).contMDiffAt.contMDiffWithinAt
    have hu := (levelDomain g).isOpen.uniqueMDiffOn (I := 𝓘(ℝ, ℝ).prod (𝓡 3))
    have hT := (hlev.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hu).comp
      (Manifold.contMDiff_timeField (M := N.carrier)).contMDiffOn
      (s := (levelDomain g : Set (ℝ × N.carrier))) fun r hr => hr
    have hinv : hl.localInverse (level g q) = q := hl.localInverse_left_inv hl.localInverse_mem_target
    have hdom : ∀ᶠ y in 𝓝 (level g q), hl.localInverse y ∈ levelDomain g :=
      hl.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
        ((levelDomain g).isOpen.mem_nhds (hinv.symm ▸ hq))
    refine (((hT.contMDiffAt ((levelDomain g).isOpen.mem_nhds hq)).comp_of_eq
      hl.localInverse_contMDiffAt hinv)).congr_of_eventuallyEq ?_
    filter_upwards [hdom, (isClosed_thinBalls g).isOpen_compl.mem_nhds hb,
      hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y hy hyb hys
    have hyq : level g (hl.localInverse y) = y := hl.localInverse_right_inv hys
    show (⟨y, traceField g y⟩ : TangentBundle (𝓡 4) (Carrier g)) =
      tangentMapWithin (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (level g) (levelDomain g)
        ⟨hl.localInverse y, ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))⟩
    conv_lhs => rw [← hyq]
    rw [traceField_level g hy (hyq.symm ▸ hyb), tangentMapWithin_eq_tangentMap
      ((levelDomain g).isOpen.uniqueMDiffWithinAt hy)
      ((isLocalDiffeomorphAt_level g hy).mdifferentiableAt (by simp))]
    rfl

/-- The height on the levels rises at rate one. -/
theorem mfderiv_height_level {q : ℝ × N.carrier} (hq : q ∈ levelDomain g) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) (height g) (level g q)
      (differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (level g) q ((1 : ℝ), 0)) = (1 : ℝ) := by
  have he : height g ∘ level g =ᶠ[𝓝 q] Prod.fst := by
    filter_upwards [(levelDomain g).isOpen.mem_nhds hq] with r hr using height_level g hr
  have hc := mfderiv_comp q ((contMDiff_height g).mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_level g hq).mdifferentiableAt (by simp))
  rw [he.mfderiv_eq, mfderiv_fst] at hc
  exact (DFunLike.congr_fun hc ((1 : ℝ), 0)).symm

/-- On a handle the height rises at rate twice the factor times the squared radius. -/
theorem mfderiv_height_handle (i : ι) (p : ℂ × ℂ) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) (height g) (handle g i p) (traceField g (handle g i p)) =
      (2 * handleSpeed p * handleSize p : ℝ) := by
  have hc := mfderiv_comp p ((contMDiff_height g).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_handle g i p).mdifferentiableAt (by simp))
  rw [show height g ∘ handle g i = fun q : ℂ × ℂ => ‖q.2‖ ^ 2 - ‖q.1‖ ^ 2 from
    funext (height_handle g i), mfderiv_eq_fderiv] at hc
  rw [traceField_handle, ← fderiv_height_handle]
  exact (DFunLike.congr_fun hc (handleVel p)).symm

/-- **The field raises the height off the centres**, at rate one off the small balls. -/
theorem rate_traceField_pos {x : Carrier g} (hx : ∀ i, x ≠ handle g i 0) :
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (height g) x (traceField g x) := by
  obtain ⟨i, p, rfl⟩ | ⟨q, hq, rfl, hb⟩ := exists_handle_or_level g x
  · have hp : p ≠ 0 := fun h => hx i (h ▸ rfl)
    rw [mfderiv_height_handle]
    exact mul_pos (mul_pos two_pos (handleSpeed_pos hp)) (handleSize_pos hp)
  · rw [traceField_level g hq hb, mfderiv_height_level g hq]
    exact one_pos

/-- Far from the middle level there is no small ball. -/
theorem notMem_thinBalls {x : Carrier g} (hx : 1 / 16 < |height g x|) : x ∉ thinBalls g := by
  intro h
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
  rw [height_handle] at hx
  have hp' : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1 / 16 := hp
  exact hx.not_ge (abs_le.2 ⟨by linarith [sq_nonneg ‖p.2‖], by linarith [sq_nonneg ‖p.1‖]⟩)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

end
