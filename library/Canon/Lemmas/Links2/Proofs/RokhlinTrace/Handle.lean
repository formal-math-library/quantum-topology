import Canon.Lemmas.Links2.Proofs.RokhlinTrace.Ball

/-!
# The handles in the trace of integral surgery

A handle `D² × D²` is mapped into the trace of the proofs: the second factor is stretched to the
plane and the first one squeezed, and the circle `∂D²` of the second factor goes to the boundary of
the trace.

## Main definitions

* `Published2.Links.RokhlinTrace.handleMap`: the map.
-/

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff

namespace Published2.Links.RokhlinTrace

open Canon (SphereThree OpenGluing ClosedOrientedManifold circleDir circleDir_mul circleDir_coe
  norm_mul_circleDir)
open Canon.Manifold Canon.RokhlinTrace
open Canon.SpinBall (V)
open Canon.SpinBall.Ball (direction)
open Canon.Link (onSolidTorus isLocalDiffeomorph_onSolidTorus)
open Canon.Link.IsOpenTubeFamily (sphereTube)

/-! ### The coordinates of a handle -/

/-- The coordinates in the trace of a point of a handle. -/
def handlePlace (q : ℂ × ℂ) : ℂ × ℂ :=
  (√(1 - ‖q.2‖ ^ 2) • q.1, (√(1 - ‖q.2‖ ^ 2))⁻¹ • q.2)

/-- The point of the handle with given coordinates in the trace. -/
def handleBack (p : ℂ × ℂ) : ℂ × ℂ :=
  (√(1 + ‖p.2‖ ^ 2) • p.1, (√(1 + ‖p.2‖ ^ 2))⁻¹ • p.2)

theorem one_sub_sq_pos {q : ℂ × ℂ} (hq : ‖q.2‖ < 1) : 0 < 1 - ‖q.2‖ ^ 2 := by
  nlinarith [norm_nonneg q.2]

/-- The squared norms of the coordinates. -/
theorem sq_norm_handlePlace {q : ℂ × ℂ} (hq : ‖q.2‖ < 1) :
    ‖(handlePlace q).1‖ ^ 2 = (1 - ‖q.2‖ ^ 2) * ‖q.1‖ ^ 2 ∧
      ‖(handlePlace q).2‖ ^ 2 = (1 - ‖q.2‖ ^ 2)⁻¹ - 1 := by
  have h := one_sub_sq_pos hq
  simp only [handlePlace, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    inv_pow, Real.sq_sqrt h.le, true_and]
  field_simp
  ring

theorem handleBack_handlePlace {q : ℂ × ℂ} (hq : ‖q.2‖ < 1) : handleBack (handlePlace q) = q := by
  have h := Real.sqrt_pos.2 (one_sub_sq_pos hq)
  have h1 : √(1 + ‖(handlePlace q).2‖ ^ 2) = (√(1 - ‖q.2‖ ^ 2))⁻¹ := by
    rw [(sq_norm_handlePlace hq).2, add_sub_cancel, Real.sqrt_inv]
  rw [handleBack, h1, inv_inv]
  exact Prod.ext (inv_smul_smul₀ h.ne' q.1) (smul_inv_smul₀ h.ne' q.2)

theorem sq_norm_handleBack (p : ℂ × ℂ) : ‖(handleBack p).1‖ ^ 2 = (1 + ‖p.2‖ ^ 2) * ‖p.1‖ ^ 2 ∧
    1 - ‖(handleBack p).2‖ ^ 2 = (1 + ‖p.2‖ ^ 2)⁻¹ := by
  have h : 0 < 1 + ‖p.2‖ ^ 2 := by positivity
  simp only [handleBack, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    inv_pow, Real.sq_sqrt h.le, true_and]
  field_simp
  ring

theorem handlePlace_handleBack (p : ℂ × ℂ) : handlePlace (handleBack p) = p := by
  have h : √(1 + ‖p.2‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [handlePlace, (sq_norm_handleBack p).2, Real.sqrt_inv, inv_inv]
  exact Prod.ext (inv_smul_smul₀ h p.1) (smul_inv_smul₀ h p.2)

theorem norm_handleBack_lt (p : ℂ × ℂ) : ‖(handleBack p).2‖ < 1 := by
  have h : 0 < 1 - ‖(handleBack p).2‖ ^ 2 := by
    rw [(sq_norm_handleBack p).2]
    positivity
  nlinarith [norm_nonneg (handleBack p).2]

theorem contDiffAt_handlePlace {q : ℂ × ℂ} (hq : ‖q.2‖ < 1) : ContDiffAt ℝ ∞ handlePlace q := by
  have h : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => √(1 - ‖q.2‖ ^ 2)) q :=
    (contDiffAt_const.sub (contDiffAt_snd.norm_sq ℝ)).sqrt (one_sub_sq_pos hq).ne'
  exact (h.smul contDiffAt_fst).prodMk
    ((h.inv (Real.sqrt_pos.2 (one_sub_sq_pos hq)).ne').smul contDiffAt_snd)

theorem contDiff_handleBack : ContDiff ℝ ∞ handleBack := by
  have h : ContDiff ℝ ∞ (fun q : ℂ × ℂ => √(1 + ‖q.2‖ ^ 2)) :=
    (contDiff_const.add (contDiff_snd.norm_sq ℝ)).sqrt fun q => by positivity
  exact (h.smul contDiff_fst).prodMk
    ((h.inv fun q => (Real.sqrt_pos.2 (by positivity)).ne').smul contDiff_snd)

theorem bijective_fderiv_handlePlace {q : ℂ × ℂ} (hq : ‖q.2‖ < 1) :
    Bijective (fderiv ℝ handlePlace q) := by
  have h1 := ((contDiff_handleBack.differentiable (by simp)) (handlePlace q)).hasFDerivAt.comp q
    ((contDiffAt_handlePlace hq).differentiableAt (by simp)).hasFDerivAt
  have h2 : handleBack ∘ handlePlace =ᶠ[𝓝 q] id := by
    filter_upwards [continuous_snd.norm.continuousAt.eventually_lt_const hq] with p hp
      using handleBack_handlePlace hp
  have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_id q)
  have hi : Injective (fderiv ℝ handlePlace q) :=
    LeftInverse.injective fun v => DFunLike.congr_fun h3 v
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ handlePlace q).toLinearMap)).1 hi⟩

/-! ### The points of the handles -/

theorem isLocalDiffeomorph_handlePoint {n : ℕ} (i : Fin n) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, V) ∞ (handlePoint i) := fun p => by
  refine (isLocalDiffeomorph_handleCoord (handlePoint i p)).of_comp
    (contMDiff_handlePoint i).continuous.continuousAt ?_
  rw [show handleCoord ∘ handlePoint i = id from funext (handleCoord_handlePoint i)]
  exact (Diffeomorph.refl 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) ∞).isLocalDiffeomorph p

variable {L : Canon.Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  [NeZero L.numComponents] {M : ClosedOrientedManifold 3} {ψ : SphereThree → M.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → M.carrier} (g : L.IsSurgeryGluing M.orientation τ ψ σ)
  (i : Fin L.numComponents)

/-- The point of the trace with given coordinates in a handle. -/
def coordMap (p : ℂ × ℂ) : (traceBordism g).carrier :=
  intoTrace g (OpenGluing.right _ (handlePoint i p))

theorem isLocalDiffeomorph_coordMap :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (Canon.collarModel 3) ∞ (coordMap g i) := fun p =>
  ((isLocalDiffeomorph_handlePoint i p).comp _ _ (OpenGluing.isLocalDiffeomorph_right _)).comp _ _
    (isLocalDiffeomorph_intoTrace g _)

variable {g i} in
theorem coordMap_inj {j : Fin L.numComponents} {p q : ℂ × ℂ} (h : coordMap g i p = coordMap g j q) :
    i = j ∧ p = q := by
  have h1 := OpenGluing.right_injective ((isOpenEmbedding_intoTrace g).injective h)
  have h2 := congrArg slot h1
  have h3 := congrArg handleCoord h1
  rw [slot_handlePoint, slot_handlePoint] at h2
  rw [handleCoord_handlePoint, handleCoord_handlePoint] at h3
  exact ⟨h2, h3⟩

/-- The points of the surgered manifold over a handle. -/
def beltPoint (σ : Fin L.numComponents → ℝ × ℂ → M.carrier) (i : Fin L.numComponents) (q : ℂ × ℂ) :
    M.carrier :=
  onSolidTorus (σ i) (circleDir q.2, (‖q.2‖ : ℂ) * q.1)

/-- Above height one the points of a handle lie in the collar of the boundary. -/
theorem coordMap_eq_inCollar {p : ℂ × ℂ} (hp : 0 < ‖p.2‖ ^ 2 - ‖p.1‖ ^ 2) :
    coordMap g i p = (traceBordism g).inCollar
      (beltPoint σ i p, halfLineMk (‖p.2‖ ^ 2 - ‖p.1‖ ^ 2)⁻¹) := by
  have h1 : height g.tubes (OpenGluing.right _ (handlePoint i p)) =
      Real.exp (‖p.2‖ ^ 2 - ‖p.1‖ ^ 2) := by
    rw [height_right, handleCoord_handlePoint]
  have h2 : (handleCoord (handlePoint i p)).2 ≠ 0 := by
    rw [handleCoord_handlePoint]
    intro h
    rw [h, norm_zero] at hp
    nlinarith [norm_nonneg p.1]
  rw [coordMap, intoTrace_eq_inCollar g (by rwa [h1, Real.one_lt_exp_iff]), h1, Real.log_exp,
    collarEnd_right g h2, rightEnd, slot_handlePoint, handleCoord_handlePoint]
  rfl

/-- Off the cocore the points of a handle lie in the ball piece. -/
theorem coordMap_eq_spaceMap {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    polarChart (sphereTube τ i (handleTube p).1, (handleTube p).2) ∈ ballPart L ∧
      coordMap g i p =
        spaceMap g (polarChart (sphereTube τ i (handleTube p).1, (handleTube p).2)) := by
  have h1 : handlePoint i p ∈ (gluingMap g.tubes).source :=
    mem_source_gluingMap.2 (by rwa [handleCoord_handlePoint])
  have h2 : (gluingMap g.tubes (handlePoint i p) : V) =
      polarChart (sphereTube τ i (handleTube p).1, (handleTube p).2) := by
    rw [coe_gluingMap g.tubes h1, attach, slot_handlePoint, handleCoord_handlePoint]
  rw [← h2]
  refine ⟨Subtype.prop _, ?_⟩
  rw [coordMap, OpenGluing.right_of_mem h1, spaceMap, toPiece_coe]

/-! ### The map of a handle -/

open Classical in
/-- The map of a handle into the trace. -/
def handleMap (q : ℂ × ℂ) : (traceBordism g).carrier :=
  if ‖q.2‖ < 1 then coordMap g i (handlePlace q) else (traceBordism g).inCollar (beltPoint σ i q, 0)

theorem handleMap_eq {q : ℂ × ℂ} (hq : ‖q.2‖ < 1) :
    handleMap g i q = coordMap g i (handlePlace q) :=
  if_pos hq

theorem handleMap_eq_inCollar {q : ℂ × ℂ} (hq : ‖q.2‖ = 1) :
    handleMap g i q = (traceBordism g).inCollar (beltPoint σ i q, 0) :=
  if_neg hq.not_lt

theorem circleDir_smul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    circleDir (r • z) = circleDir z := by
  have h : r • z = ((r * ‖z‖ : ℝ) : ℂ) * circleDir z := by
    rw [Complex.ofReal_mul, mul_assoc, norm_mul_circleDir, Complex.real_smul]
  rw [h, circleDir_mul (mul_pos hr (norm_pos_iff.2 hz))]

omit [NeZero L.numComponents] in
theorem beltPoint_handlePlace {q : ℂ × ℂ} (hq : ‖q.2‖ < 1) (h0 : q.2 ≠ 0) :
    beltPoint σ i (handlePlace q) = beltPoint σ i q := by
  have h := Real.sqrt_pos.2 (one_sub_sq_pos hq)
  have h1 : (‖(handlePlace q).2‖ : ℂ) * (handlePlace q).1 = (‖q.2‖ : ℂ) * q.1 := by
    have h2 : (√(1 - ‖q.2‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.ne'
    rw [handlePlace, norm_smul, norm_inv, Real.norm_of_nonneg h.le, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_inv, mul_mul_mul_comm, inv_mul_cancel₀ h2, one_mul]
  rw [beltPoint, h1, handlePlace, circleDir_smul (inv_pos.2 h) h0, beltPoint]

/-- The inverse of the height of the points of a handle. -/
def beltSlope (q : ℂ × ℂ) : ℝ :=
  (1 - ‖q.2‖ ^ 2) * (‖q.2‖ ^ 2 - (1 - ‖q.2‖ ^ 2) ^ 2 * ‖q.1‖ ^ 2)⁻¹

theorem beltSlope_eq {q : ℂ × ℂ} (hq : ‖q.2‖ < 1) :
    beltSlope q = (‖(handlePlace q).2‖ ^ 2 - ‖(handlePlace q).1‖ ^ 2)⁻¹ := by
  have h := one_sub_sq_pos hq
  have h1 : ‖(handlePlace q).2‖ ^ 2 - ‖(handlePlace q).1‖ ^ 2 =
      (1 - ‖q.2‖ ^ 2)⁻¹ * (‖q.2‖ ^ 2 - (1 - ‖q.2‖ ^ 2) ^ 2 * ‖q.1‖ ^ 2) := by
    rw [(sq_norm_handlePlace hq).1, (sq_norm_handlePlace hq).2]
    field_simp
    ring
  rw [h1, mul_inv, inv_inv, beltSlope]

/-- Near the end of a handle its map in the collar. -/
theorem eventually_handleMap_eq {q : ℂ × ℂ} (hq : ‖q.2‖ = 1) :
    ∀ᶠ p in 𝓝[closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1] q, 0 ≤ beltSlope p ∧
      handleMap g i p = (traceBordism g).inCollar (beltPoint σ i p, halfLineMk (beltSlope p)) := by
  have h0 : Continuous fun p : ℂ × ℂ => ‖p.2‖ ^ 2 - (1 - ‖p.2‖ ^ 2) ^ 2 * ‖p.1‖ ^ 2 := by fun_prop
  have h1 : 0 < ‖q.2‖ ^ 2 - (1 - ‖q.2‖ ^ 2) ^ 2 * ‖q.1‖ ^ 2 := by
    rw [hq]
    norm_num
  filter_upwards [nhdsWithin_le_nhds (h0.continuousAt.eventually_const_lt h1), self_mem_nhdsWithin]
    with p hp hp1
  have h2 : ‖p.2‖ ≤ 1 := mem_closedBall_zero_iff.1 hp1.2
  have h3 : p.2 ≠ 0 := fun h3 => by
    rw [h3, norm_zero] at hp
    nlinarith [norm_nonneg p.1]
  have h4 : 0 ≤ beltSlope p := mul_nonneg (by nlinarith [norm_nonneg p.2]) (inv_pos.2 hp).le
  refine ⟨h4, ?_⟩
  rcases h2.lt_or_eq with h | h
  · have h5 := beltSlope_eq h
    have h6 : 0 < beltSlope p := mul_pos (one_sub_sq_pos h) (inv_pos.2 hp)
    rw [handleMap_eq g i h, coordMap_eq_inCollar g i (inv_pos.1 (h5 ▸ h6)), ← h5,
      beltPoint_handlePlace i h h3]
  · rw [handleMap_eq_inCollar g i h, beltSlope, h, one_pow, sub_self, zero_mul,
      halfLineMk_of_nonpos le_rfl]

/-- The point of a handle with given direction, product and distance from the end. -/
def beltBack (p : (Circle × ℂ) × ℝ) : ℂ × ℂ :=
  ((√(1 - p.2))⁻¹ • p.1.2, √(1 - p.2) • (p.1.1 : ℂ))

theorem contMDiffAt_beltBack {p : (Circle × ℂ) × ℝ} (hp : p.2 < 1) :
    ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ × ℂ) ∞ beltBack p := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h0 : 0 < 1 - p.2 := sub_pos.2 hp
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => √(1 - t)) p.2 :=
    (contDiffAt_const.sub contDiffAt_id).sqrt h0.ne'
  have h2 := h1.contMDiffAt.comp p (contMDiffAt_snd (I := (𝓡 1).prod 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ)))
  have h3 := (h1.inv (Real.sqrt_pos.2 h0).ne').contMDiffAt.comp p
    (contMDiffAt_snd (I := (𝓡 1).prod 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ)))
  exact (h3.smul (contMDiffAt_snd.comp p contMDiffAt_fst)).prodMk_space
    (h2.smul (contMDiff_coe_sphere.contMDiffAt.comp p (contMDiffAt_fst.comp p contMDiffAt_fst)))

theorem beltBack_eq {q : ℂ × ℂ} (hq : q.2 ≠ 0) :
    beltBack ((circleDir q.2, (‖q.2‖ : ℂ) * q.1), 1 - ‖q.2‖ ^ 2) = q := by
  have h : (‖q.2‖ : ℂ) ≠ 0 := by simpa using hq
  rw [beltBack, sub_sub_cancel, Real.sqrt_sq (norm_nonneg _), Complex.real_smul, Complex.real_smul,
    Complex.ofReal_inv]
  exact Prod.ext (inv_mul_cancel_left₀ h q.1) (norm_mul_circleDir q.2)

theorem contMDiffAt_belt {q : ℂ × ℂ} (hq : q.2 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (fun q : ℂ × ℂ => (circleDir q.2, (‖q.2‖ : ℂ) * q.1)) q :=
  contMDiffAt_fst.comp q ((handleChart.contMDiffOn_toFun.contMDiffAt
    (handleChart.open_source.mem_nhds (x := q.swap) hq)).comp q
      (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).contDiff.contMDiff.contMDiffAt)

/-- A vector which moves neither the direction and the product nor the distance from the end is
zero. -/
theorem eq_zero_of_belt {q v : ℂ × ℂ} (hq : q.2 ≠ 0)
    (h : mfderiv 𝓘(ℝ, ℂ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (fun q : ℂ × ℂ => (circleDir q.2, (‖q.2‖ : ℂ) * q.1)) q v = 0)
    (h' : fderiv ℝ (fun q : ℂ × ℂ => 1 - ‖q.2‖ ^ 2) q v = 0) : v = 0 := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℂ => 1 - ‖q.2‖ ^ 2 :=
    contDiff_const.sub (contDiff_snd.norm_sq ℝ)
  obtain ⟨A, hA⟩ : ∃ A : (EuclideanSpace ℝ (Fin 1) × ℂ) × ℝ →L[ℝ] ℂ × ℂ,
      HasMFDerivAt (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ × ℂ) beltBack
        ((circleDir q.2, (‖q.2‖ : ℂ) * q.1), 1 - ‖q.2‖ ^ 2) A :=
    ⟨_, ((contMDiffAt_beltBack (sub_lt_self _ (pow_pos (norm_pos_iff.2 hq) 2))).mdifferentiableAt
      (by simp)).hasMFDerivAt⟩
  have h2 := (hA.comp q (((contMDiffAt_belt hq).mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
    ((h1.differentiable (by simp)) q).hasFDerivAt.hasMFDerivAt)).congr_of_eventuallyEq
      (f₁ := id) (by
      filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hq] with p hp
        using (beltBack_eq hp).symm)
  exact (DFunLike.congr_fun (hasMFDerivAt_unique (hasMFDerivAt_id q) h2) v).trans
    ((congrArg A (Prod.ext h h')).trans (map_zero A))

/-- The map of a handle is a local diffeomorphism up to the boundary. -/
theorem isLocalDiffeomorphWithinAt_handleMap {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :
    Kirby.IsLocalDiffeomorphWithinAt (Canon.collarModel 3) (handleMap g i)
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) q := by
  rcases (mem_closedBall_zero_iff.1 hq.2).lt_or_eq with h | h
  · refine isLocalDiffeomorphWithinAt_comp hq (isLocalDiffeomorph_coordMap g i _)
      (contDiffAt_handlePlace h) (bijective_fderiv_handlePlace h) (nhdsWithin_le_nhds ?_)
    filter_upwards [continuous_snd.norm.continuousAt.eventually_lt_const h] with p hp
      using handleMap_eq g i hp
  have h0 : q.2 ≠ 0 := norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero)
  have hσ := isLocalDiffeomorph_onSolidTorus (g.solid_periodic i) (g.solid_localDiffeomorph i)
    (circleDir q.2, (‖q.2‖ : ℂ) * q.1)
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℂ => 1 - ‖q.2‖ ^ 2 :=
    contDiff_const.sub (contDiff_snd.norm_sq ℝ)
  have h2 : ContDiff ℝ ∞ fun q : ℂ × ℂ => ‖q.2‖ ^ 2 - (1 - ‖q.2‖ ^ 2) ^ 2 * ‖q.1‖ ^ 2 :=
    (contDiff_snd.norm_sq ℝ).sub ((h1.pow 2).mul (contDiff_fst.norm_sq ℝ))
  have h3 : ‖q.2‖ ^ 2 - (1 - ‖q.2‖ ^ 2) ^ 2 * ‖q.1‖ ^ 2 = 1 := by
    rw [h]
    norm_num
  have h4 := h2.contDiffAt.inv (x := q) (by rw [h3]; exact one_ne_zero)
  refine isLocalDiffeomorphWithinAt_collar (J := 𝓡 3) (k := (traceBordism g).inCollar)
    (F := beltPoint σ i) hq ((traceBordism g).isLocalDiffeomorph_inCollar _)
    (hσ.contMDiffAt.comp q (contMDiffAt_belt h0)) (h1.contDiffAt.mul h4) ?_
    (eventually_handleMap_eq g i h)
  let D : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ :=
    (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 3) (beltPoint σ i) q).prod (fderiv ℝ beltSlope q)
  have hi : Injective D := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨hv1, hv2⟩ := Prod.mk.inj hv
    refine eq_zero_of_belt h0 ?_ ?_
    · refine (hσ.mfderivToContinuousLinearEquiv (by simp)).injective (Eq.trans ?_ (map_zero _).symm)
      exact (DFunLike.congr_fun (mfderiv_comp q (hσ.mdifferentiableAt (by simp))
        ((contMDiffAt_belt h0).mdifferentiableAt (by simp))) v).symm.trans hv1
    · have h5 := (((h1.differentiable (by simp)) q).hasFDerivAt.mul
        (h4.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [Pi.inv_apply, h3, h, one_pow, sub_self, zero_smul, zero_add, inv_one, one_smul] at h5
      exact (DFunLike.congr_fun h5 v).symm.trans hv2
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp)).1 hi⟩

/-- The maps of the handles are injective, and their images are disjoint. -/
theorem handleMap_inj {i j : Fin L.numComponents} {p q : ℂ × ℂ}
    (hp : p ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)
    (h : handleMap g i p = handleMap g j q) : i = j ∧ p = q := by
  rcases (mem_closedBall_zero_iff.1 hp.2).lt_or_eq with h1 | h1 <;>
    rcases (mem_closedBall_zero_iff.1 hq.2).lt_or_eq with h2 | h2
  · rw [handleMap_eq g i h1, handleMap_eq g j h2] at h
    obtain ⟨h3, h4⟩ := coordMap_inj h
    exact ⟨h3, by rw [← handleBack_handlePlace h1, h4, handleBack_handlePlace h2]⟩
  · rw [handleMap_eq g i h1, handleMap_eq_inCollar g j h2] at h
    exact absurd h (intoTrace_ne g _ _)
  · rw [handleMap_eq_inCollar g i h1, handleMap_eq g j h2] at h
    exact absurd h.symm (intoTrace_ne g _ _)
  · rw [handleMap_eq_inCollar g i h1, handleMap_eq_inCollar g j h2] at h
    obtain ⟨h3, h4, h5⟩ := g.onSolidTorus_injective
      (congrArg Prod.fst ((traceBordism g).isOpenEmbedding_inCollar.injective h))
    refine ⟨h3, Prod.ext ?_ ?_⟩
    · rwa [h1, h2, Complex.ofReal_one, one_mul, one_mul] at h5
    · rw [← norm_mul_circleDir p.2, ← norm_mul_circleDir q.2, h4, h1, h2]

end Published2.Links.RokhlinTrace
