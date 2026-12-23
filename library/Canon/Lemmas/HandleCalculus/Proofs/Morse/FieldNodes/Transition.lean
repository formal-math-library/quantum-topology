/-
The family of maps of the cylinder between the tubes of two boxes at one zero.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.BoxGerm
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.CylinderFamily
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.PlaneMaps

/-!
# From the tube of one box to that of another

Read in a second box at the same zero, the tube of a box is near its core a map of the cylinder
whose linear part on the core is given by two linear maps of the plane.  If both preserve the
orientation this map is joined, by maps which embed a cylinder of one radius, to a rotation.

## Main results

* `HandleCalculus.Cerf.exists_transition`: the family.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology ComplexConjugate Real

namespace HandleCalculus.Cerf

/-- A function times a linear map has on the kernel the derivative of the linear map times the
value of the function. -/
theorem hasFDerivAt_smul_of_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : E → ℝ} {v : E → F} {v' : E →L[ℝ] F} {p : E}
    (hr : DifferentiableAt ℝ r p) (hv : HasFDerivAt v v' p) (h0 : v p = 0) :
    HasFDerivAt (fun y => r y • v y) (r p • v') p := by
  simpa [h0] using hr.hasFDerivAt.fun_smul hv

/-- A change of coordinates near the origin of pairs of complex numbers which on the first axis is
`x ↦ a (x + k x̄)` and whose differential there acts on the second coordinate by
`w ↦ b (w + m w̄)`. -/
structure IsLinearGerm (g : ℂ × ℂ → ℂ × ℂ) (ρ : ℝ) (a k b m : ℂ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < ρ
  /-- The radius is at most one. -/
  le_one : ρ ≤ 1
  /-- The first factor is not zero. -/
  ne_zero_fst : a ≠ 0
  /-- The second factor is not zero. -/
  ne_zero_snd : b ≠ 0
  /-- The first map keeps the orientation. -/
  norm_fst : ‖k‖ < 1
  /-- The second map keeps the orientation. -/
  norm_snd : ‖m‖ < 1
  /-- The map is smooth near the origin. -/
  smooth : ∀ z, ‖z‖ < ρ → ContDiffAt ℝ ∞ g z
  /-- The map on the first axis. -/
  axis : ∀ x, ‖x‖ < ρ → g (x, 0) = (a * (x + k * conj x), 0)
  /-- The differential on the second coordinate along the first axis. -/
  normal : ∀ x v w, ‖x‖ < ρ → (fderiv ℝ g (x, 0) (v, w)).2 = b * (w + m * conj w)

variable (g : ℂ × ℂ → ℂ × ℂ) (ρ : ℝ) (a k b m : ℂ)

/-- The side of a box pushed into the ball of radius `ρ`. -/
def innerSide (p : ℝ × ℂ) : ℂ × ℂ := ((ρ / 2) • (Circle.exp p.1 : ℂ), (ρ / 2)⁻¹ • p.2)

/-- The first coordinate of a side in the second box divided by its value on the core. -/
def angleRatio (p : ℝ × ℂ) : ℂ := (g (innerSide ρ p)).1 * Complex.exp (-circleLog a k p.1)

/-- A logarithm of the first coordinate of a side in the second box. -/
def sideLog (p : ℝ × ℂ) : ℂ := circleLog a k p.1 + Complex.log (angleRatio g ρ a k p)

/-- The second coordinate of a side moved to the unit circle of the second box. -/
def sideDisc (p : ℝ × ℂ) : ℂ := Real.exp (sideLog g ρ a k p).re • (g (innerSide ρ p)).2

/-- The path of linear maps from `w ↦ b (w + m w̄)` to the identity. -/
def linearPath (u : ℝ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (((1 - u : ℝ) : ℂ) * Complex.log b))).comp
    (.id ℝ ℂ + (ContinuousLinearMap.mul ℝ ℂ (((1 - u : ℝ) : ℂ) * m)).comp
      (Complex.conjCLE : ℂ →L[ℝ] ℂ))

/-- The linear map `w ↦ b (w + m w̄)`. -/
def normalLinearPart : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ b).comp
    (.id ℝ ℂ + (ContinuousLinearMap.mul ℝ ℂ m).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))

/-- The factor of the normal coordinate along the path. -/
def normalFactor (u s : ℝ) : ℝ := (1 - u) * Real.exp (circleLog a k s).re + u

/-- The family from the change of coordinates to a rotation. -/
def transition (z : ℝ × ℝ × ℂ) : ℝ × ℂ :=
  ((1 - z.1) * (Complex.log (angleRatio g ρ a k z.2)).im +
      (circleLog a (((1 - z.1 : ℝ) : ℂ) * k) z.2.1).im,
    (1 - z.1) •
      (sideDisc g ρ a k z.2 - Real.exp (circleLog a k z.2.1).re • normalLinearPart b m z.2.2) +
      normalFactor a k z.1 z.2.1 • linearPath b m z.1 z.2.2)

variable {g ρ a k b m}

theorem linearPath_apply (u : ℝ) (w : ℂ) : linearPath b m u w =
    Complex.exp (((1 - u : ℝ) : ℂ) * Complex.log b) * (w + ((1 - u : ℝ) : ℂ) * m * conj w) := rfl

theorem normalLinearPart_apply (w : ℂ) : normalLinearPart b m w = b * (w + m * conj w) := rfl

theorem norm_smul_param {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {k : ℂ} (hk : ‖k‖ < 1) :
    ‖((1 - u : ℝ) : ℂ) * k‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hu.2)]
  nlinarith [norm_nonneg k, hu.1, hu.2]

theorem contDiff_innerSide : ContDiff ℝ ∞ (innerSide ρ) :=
  (contDiff_boxSide.fst.const_smul (ρ / 2)).prodMk (contDiff_snd.const_smul (ρ / 2)⁻¹)

theorem innerSide_add_period (s : ℝ) (w : ℂ) :
    innerSide ρ (s + 2 * π, w) = innerSide ρ (s, w) := by
  simp only [innerSide, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- The pushed side stays in the ball. -/
theorem norm_innerSide (hρ : 0 < ρ) {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ / 2 * ρ) :
    ‖innerSide ρ p‖ < ρ := by
  have h2 : 0 < ρ / 2 := half_pos hρ
  refine max_lt ?_ ?_
  · simp only [innerSide, norm_smul, Real.norm_of_nonneg h2.le, Circle.norm_coe, mul_one]
    exact half_lt_self hρ
  · simp only [innerSide, norm_smul, norm_inv, Real.norm_of_nonneg h2.le]
    rw [inv_mul_lt_iff₀ h2]
    exact hp

namespace IsLinearGerm

variable (H : IsLinearGerm g ρ a k b m)
include H

theorem half_pos' : 0 < ρ / 2 := half_pos H.pos

theorem window_pos : 0 < ρ / 2 * ρ := mul_pos H.half_pos' H.pos

theorem norm_core (s : ℝ) : ‖(ρ / 2) • (Circle.exp s : ℂ)‖ < ρ := by
  rw [norm_smul, Real.norm_of_nonneg H.half_pos'.le, Circle.norm_coe, mul_one]
  exact half_lt_self H.pos

/-- The core of the side in the second box. -/
theorem innerSide_core (s : ℝ) :
    g (innerSide ρ (s, 0)) = ((ρ / 2) • Complex.exp (circleLog a k s), 0) := by
  simp only [innerSide, smul_zero, H.axis _ (H.norm_core s),
    exp_circleLog H.ne_zero_fst H.norm_fst s]
  refine Prod.ext ?_ rfl
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

theorem angleRatio_core (s : ℝ) : angleRatio g ρ a k (s, 0) = ((ρ / 2 : ℝ) : ℂ) := by
  simp only [angleRatio, H.innerSide_core, Complex.real_smul, Complex.exp_neg]
  exact mul_inv_cancel_right₀ (Complex.exp_ne_zero _) _

theorem log_angleRatio_core (s : ℝ) :
    Complex.log (angleRatio g ρ a k (s, 0)) = (Real.log (ρ / 2) : ℂ) := by
  rw [H.angleRatio_core, Complex.ofReal_log H.half_pos'.le]

theorem sideDisc_core (s : ℝ) : sideDisc g ρ a k (s, 0) = 0 := by
  rw [sideDisc, H.innerSide_core, smul_zero]

theorem transition_core (u s : ℝ) :
    transition g ρ a k b m (u, s, 0) = ((circleLog a (((1 - u : ℝ) : ℂ) * k) s).im, 0) := by
  simp [transition, H.log_angleRatio_core, H.sideDisc_core]

omit H in
theorem transition_add_period (u s : ℝ) (w : ℂ) :
    transition g ρ a k b m (u, s + 2 * π, w) =
      transition g ρ a k b m (u, s, w) + (2 * π, 0) := by
  have hexp : Complex.exp (-circleLog a k (s + 2 * π)) = Complex.exp (-circleLog a k s) := by
    simp [circleLog_add_period, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I]
  have hre : (circleLog a k (s + 2 * π)).re = (circleLog a k s).re := by
    simp [circleLog_add_period]
  have hq : angleRatio g ρ a k (s + 2 * π, w) = angleRatio g ρ a k (s, w) := by
    simp only [angleRatio, innerSide_add_period, hexp]
  have hV : sideDisc g ρ a k (s + 2 * π, w) = sideDisc g ρ a k (s, w) := by
    simp only [sideDisc, sideLog, innerSide_add_period, hq, Complex.add_re, hre]
  refine Prod.ext ?_ ?_
  · simp only [transition, hq, circleLog_add_period, Prod.fst_add]
    simp
    ring
  · simp only [transition, hV, normalFactor, hre, Prod.snd_add, add_zero]

theorem contDiffAt_angleRatio {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ / 2 * ρ) :
    ContDiffAt ℝ ∞ (angleRatio g ρ a k) p :=
  ((H.smooth _ (norm_innerSide H.pos hp)).comp p contDiff_innerSide.contDiffAt).fst.mul
    (contDiffAt_circleLog contDiffAt_const contDiffAt_fst H.norm_fst).neg.cexp

theorem contDiffAt_sideLog {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ / 2 * ρ)
    (hq : angleRatio g ρ a k p ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ (sideLog g ρ a k) p :=
  (contDiffAt_circleLog contDiffAt_const contDiffAt_fst H.norm_fst).add
    (ContDiffAt.comp (g := Complex.log) p ((Complex.contDiffAt_log hq).restrict_scalars ℝ)
      (H.contDiffAt_angleRatio hp))

/-- The family is smooth near the zero section. -/
theorem eventually_contDiffAt_transition {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    ∀ᶠ z in 𝓝 ((u, s, 0) : ℝ × ℝ × ℂ), ContDiffAt ℝ ∞ (transition g ρ a k b m) z := by
  have h1 : ∀ᶠ z in 𝓝 ((u, s, 0) : ℝ × ℝ × ℂ), ‖((1 - z.1 : ℝ) : ℂ) * k‖ < 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (norm_smul_param hu H.norm_fst)
  have hp : ‖((s, 0) : ℝ × ℂ).2‖ < ρ / 2 * ρ := by simpa using H.window_pos
  have h2 : ∀ᶠ z in 𝓝 ((u, s, 0) : ℝ × ℝ × ℂ), ‖z.2.2‖ < ρ / 2 * ρ :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hp
  have hmem : angleRatio g ρ a k (s, 0) ∈ Complex.slitPlane := by
    rw [H.angleRatio_core]; exact Or.inl (by simpa using H.pos)
  have h3 : ∀ᶠ z in 𝓝 ((u, s, 0) : ℝ × ℝ × ℂ), angleRatio g ρ a k z.2 ∈ Complex.slitPlane :=
    (continuous_snd.tendsto ((u, s, 0) : ℝ × ℝ × ℂ)).eventually
      ((H.contDiffAt_angleRatio hp).continuousAt.preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds hmem))
  filter_upwards [h1, h2, h3] with z hk hn hq
  have huz : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℂ => 1 - z.1) z :=
    contDiffAt_const.sub contDiffAt_fst
  have huc : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℂ => ((1 - z.1 : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z huz
  have hw : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℂ => z.2.2) z := contDiffAt_snd.snd
  have hwc : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℂ => conj z.2.2) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z hw
  have he : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℂ => Real.exp (circleLog a k z.2.1).re) z :=
    (Complex.reCLM.contDiff.contDiffAt.comp z
      (contDiffAt_circleLog contDiffAt_const contDiffAt_snd.fst H.norm_fst)).exp
  have hE : ContDiffAt ℝ ∞
      (fun z : ℝ × ℝ × ℂ => (circleLog a (((1 - z.1 : ℝ) : ℂ) * k) z.2.1).im) z :=
    Complex.imCLM.contDiff.contDiffAt.comp z
      (contDiffAt_circleLog (huc.mul contDiffAt_const) contDiffAt_snd.fst hk)
  have hL : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℂ => linearPath b m z.1 z.2.2) z := by
    simp only [linearPath_apply]
    exact (huc.mul contDiffAt_const).cexp.mul (hw.add ((huc.mul contDiffAt_const).mul hwc))
  have hV : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℂ => sideDisc g ρ a k z.2) z := by
    have h : ContDiffAt ℝ ∞ (sideDisc g ρ a k) z.2 :=
      (Complex.reCLM.contDiff.contDiffAt.comp _ (H.contDiffAt_sideLog hn hq)).exp.smul
        ((H.smooth _ (norm_innerSide H.pos hn)).comp _ contDiff_innerSide.contDiffAt).snd
    exact h.comp z contDiffAt_snd
  have hl : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℂ => (Complex.log (angleRatio g ρ a k z.2)).im) z :=
    Complex.imCLM.contDiff.contDiffAt.comp z
      ((ContDiffAt.comp (g := Complex.log) z.2 ((Complex.contDiffAt_log hq).restrict_scalars ℝ)
        (H.contDiffAt_angleRatio hn)).comp z contDiffAt_snd)
  exact ((huz.mul hl).add hE).prodMk
    ((huz.smul (hV.sub (he.smul ((normalLinearPart b m).contDiff.contDiffAt.comp z hw)))).add
      (((huz.mul he).add contDiffAt_fst).smul hL))

/-- On the core the differential of the normal coordinate of the side is the normal part. -/
theorem hasFDerivAt_sideDisc (s : ℝ) :
    HasFDerivAt (sideDisc g ρ a k)
      (Real.exp (circleLog a k s).re • (normalLinearPart b m).comp (.snd ℝ ℝ ℂ)) (s, 0) := by
  have hp : ‖((s, 0) : ℝ × ℂ).2‖ < ρ / 2 * ρ := by simpa using H.window_pos
  have hq : angleRatio g ρ a k (s, 0) ∈ Complex.slitPlane := by
    rw [H.angleRatio_core]; exact Or.inl (by simpa using H.pos)
  have hJ : innerSide ρ (s, 0) = ((ρ / 2) • (Circle.exp s : ℂ), 0) := by simp [innerSide]
  have hJd := ((contDiff_innerSide (ρ := ρ)).differentiable (by simp) (s, 0)).hasFDerivAt
  have hJ2 : HasFDerivAt (fun y : ℝ × ℂ => (innerSide ρ y).2) ((ρ / 2)⁻¹ • .snd ℝ ℝ ℂ) (s, 0) :=
    hasFDerivAt_snd.fun_const_smul (ρ / 2)⁻¹
  have hgd : HasFDerivAt g (fderiv ℝ g (innerSide ρ (s, 0))) (innerSide ρ (s, 0)) :=
    ((H.smooth _ (norm_innerSide H.pos hp)).differentiableAt (by simp)).hasFDerivAt
  have h := hasFDerivAt_smul_of_eq_zero
    (r := fun y : ℝ × ℂ => Real.exp (sideLog g ρ a k y).re)
    ((Complex.reCLM.contDiff.contDiffAt.comp _
      (H.contDiffAt_sideLog hp hq)).exp.differentiableAt (by simp))
    (hgd.comp (s, 0) hJd).snd (show (g (innerSide ρ (s, 0))).2 = 0 by rw [H.innerSide_core])
  refine h.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
  obtain ⟨x, hx⟩ : ∃ x, fderiv ℝ (innerSide ρ) (s, 0) y = (x, (ρ / 2)⁻¹ • y.2) :=
    ⟨_, Prod.ext rfl (DFunLike.congr_fun (hJd.snd.unique hJ2) y)⟩
  show Real.exp (sideLog g ρ a k (s, 0)).re •
      (fderiv ℝ g (innerSide ρ (s, 0)) (fderiv ℝ (innerSide ρ) (s, 0) y)).2 =
    Real.exp (circleLog a k s).re • normalLinearPart b m y.2
  rw [hx, hJ, H.normal _ _ _ (H.norm_core s), ← normalLinearPart_apply, map_smul, smul_smul]
  congr 1
  rw [sideLog, H.log_angleRatio_core, Complex.add_re, Complex.ofReal_re, Real.exp_add,
    Real.exp_log H.half_pos', mul_assoc, mul_inv_cancel₀ H.half_pos'.ne', mul_one]

/-- On the zero section the differential of each member is injective. -/
theorem injective_fderiv_transition {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    Injective ((fderiv ℝ (transition g ρ a k b m) (u, s, 0)).comp (.inr ℝ ℝ (ℝ × ℂ))) := by
  set D := (fderiv ℝ (transition g ρ a k b m) (u, s, 0)).comp (.inr ℝ ℝ (ℝ × ℂ))
  have hD : HasFDerivAt (fun y : ℝ × ℂ => transition g ρ a k b m (u, y)) D (s, 0) :=
    ((H.eventually_contDiffAt_transition hu s).self_of_nhds.differentiableAt
      (by simp)).hasFDerivAt.comp (s, 0) (hasFDerivAt_prodMk_right u (s, 0))
  have hdre : DifferentiableAt ℝ (fun y : ℝ × ℂ => Real.exp (circleLog a k y.1).re) (s, 0) :=
    (Complex.reCLM.contDiff.contDiffAt.comp _
      (contDiffAt_circleLog contDiffAt_const contDiffAt_fst H.norm_fst)).exp.differentiableAt
        (by simp)
  have hr : DifferentiableAt ℝ (fun y : ℝ × ℂ => normalFactor a k u y.1) (s, 0) :=
    (hdre.const_mul (1 - u)).add_const u
  have h2 : HasFDerivAt (fun y : ℝ × ℂ => (transition g ρ a k b m (u, y)).2)
      (normalFactor a k u s • (linearPath b m u).comp (.snd ℝ ℝ ℂ)) (s, 0) := by
    have ha := hasFDerivAt_smul_of_eq_zero hdre
      ((normalLinearPart b m).hasFDerivAt.comp ((s, 0) : ℝ × ℂ) hasFDerivAt_snd) (by simp)
    have hb := hasFDerivAt_smul_of_eq_zero hr
      ((linearPath b m u).hasFDerivAt.comp ((s, 0) : ℝ × ℂ) hasFDerivAt_snd) (by simp)
    exact ((((H.hasFDerivAt_sideDisc s).fun_sub ha).fun_const_smul (1 - u)).fun_add
      hb).congr_fderiv (ContinuousLinearMap.ext fun y => by simp)
  obtain ⟨d, hd, hθ⟩ := deriv_circleLog_im_pos a (norm_smul_param hu H.norm_fst) s
  have hcurve : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℂ)) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℂ))
  have h1 : HasDerivAt (fun t : ℝ => (transition g ρ a k b m (u, t, 0)).1) (D (1, 0)).1 s :=
    HasFDerivAt.comp_hasDerivAt (l := fun y : ℝ × ℂ => (transition g ρ a k b m (u, y)).1)
      (l' := (ContinuousLinearMap.fst ℝ ℝ ℂ).comp D) s hD.fst hcurve
  have hθ' : (D (1, 0)).1 = d := h1.unique (hθ.congr_of_eventuallyEq (Eventually.of_forall fun t =>
    congrArg Prod.fst (H.transition_core u t)))
  refine (injective_iff_map_eq_zero D).2 fun y hy => ?_
  obtain ⟨σ, w⟩ := y
  have e2 : normalFactor a k u s • linearPath b m u w = 0 := by
    have := DFunLike.congr_fun (hD.snd.unique h2) (σ, w)
    simpa [hy] using this.symm
  have hr0 : 0 < normalFactor a k u s := by
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · simp [normalFactor, ← h0, Real.exp_pos]
    · have := mul_nonneg (sub_nonneg.2 hu.2) (Real.exp_pos (circleLog a k s).re).le
      simp only [normalFactor]; linarith
  have e3 : w + ((1 - u : ℝ) : ℂ) * m * conj w = 0 := by
    have e4 := (smul_eq_zero.1 e2).resolve_left hr0.ne'
    rw [linearPath_apply] at e4
    exact (mul_eq_zero.1 e4).resolve_left (Complex.exp_ne_zero _)
  have hw0 : w = 0 := by
    by_contra hne
    have := congrArg norm (eq_neg_of_add_eq_zero_left e3)
    rw [norm_neg, norm_mul, Complex.norm_conj] at this
    nlinarith [norm_pos_iff.2 hne, norm_smul_param hu H.norm_snd]
  subst hw0
  have e1 : σ * d = 0 := by
    rw [show ((σ, 0) : ℝ × ℂ) = σ • (1, 0) by simp, map_smul] at hy
    rw [← hθ', ← smul_eq_mul, ← Prod.smul_fst, hy]
    rfl
  rw [(mul_eq_zero.1 e1).resolve_right hd.ne']
  rfl

/-- On the zero section each member is injective up to the period. -/
theorem injective_transition {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s t : ℝ) (j : ℤ)
    (hj : (transition g ρ a k b m (u, s, 0)).1 - (transition g ρ a k b m (u, t, 0)).1 =
      j * (2 * π)) : s - t = j * (2 * π) := by
  have e := congrArg Prod.fst (apply_add_int_period
    (G := transition g ρ a k b m) transition_add_period u t 0 j)
  rw [Prod.fst_add, H.transition_core, H.transition_core] at e
  rw [H.transition_core, H.transition_core] at hj
  have : s = t + j * (2 * π) :=
    (strictMono_circleLog_im a (norm_smul_param hu H.norm_fst)).injective (by
      show (circleLog a _ s).im = (circleLog a _ (t + j * (2 * π))).im
      linarith)
  linarith

/-- The first coordinate of a side in the second box does not vanish near the core. -/
theorem exists_ne_zero : ∃ δ > 0, ∀ s w, ‖w‖ < δ → (g (innerSide ρ (s, w))).1 ≠ 0 := by
  have hne : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z ∈ (univ : Set Circle),
      (g ((ρ / 2) • (z : ℂ), (ρ / 2)⁻¹ • w)).1 ≠ 0 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun w (z : Circle) => (g ((ρ / 2) • (z : ℂ), (ρ / 2)⁻¹ • w)).1 ≠ 0) fun z _ => ?_
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
    have hn := norm_innerSide (p := ((s, 0) : ℝ × ℂ)) H.pos (by simpa using H.window_pos)
    have hc0 : ContinuousAt (fun y : ℂ × Circle => (g ((ρ / 2) • (y.2 : ℂ), (ρ / 2)⁻¹ • y.1)).1)
        (0, Circle.exp s) :=
      (ContinuousAt.comp (f := fun y : ℂ × Circle => ((ρ / 2) • (y.2 : ℂ), (ρ / 2)⁻¹ • y.1))
        (x := ((0 : ℂ), Circle.exp s)) (H.smooth _ hn).continuousAt (by fun_prop)).fst
    refine hc0.eventually_ne ?_
    show (g (innerSide ρ (s, 0))).1 ≠ 0
    rw [H.innerSide_core]
    exact smul_ne_zero H.half_pos'.ne' (Complex.exp_ne_zero _)
  obtain ⟨δ, hδ, hne'⟩ := Metric.eventually_nhds_iff.1 hne
  exact ⟨δ, hδ, fun s w hw => hne' (by rwa [dist_zero_right]) (Circle.exp s) (mem_univ _)⟩

end IsLinearGerm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ}

/-- A change of coordinates between two crossed boxes with orientation-preserving linear parts is
joined to a rotation by a family which embeds a cylinder of one radius. -/
theorem exists_transition (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {c c' : ℂ × ℂ → M}
    (hc : IsFlowBox φ c) (hc' : IsFlowBox φ c') (hs : IsCrossedSide φ h c)
    (hs' : IsCrossedSide φ h c') (H : IsLinearGerm g ρ a k b m)
    (hg : ∀ z, ‖z‖ < ρ → g z ∈ boxDomain ∧ c' (g z) = c z) :
    ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (∀ s w, ‖w‖ < δ₀ →
          ContDiffAt ℝ ∞ (transition g ρ a k b m) (u, s, w) ∧
          ‖(transition g ρ a k b m (u, s, w)).2‖ < 1 ∧
          Injective ((fderiv ℝ (transition g ρ a k b m) (u, s, w)).comp (.inr ℝ ℝ (ℝ × ℂ)))) ∧
        ∀ s t w w', ‖w‖ < δ₀ → ‖w'‖ < δ₀ →
          (transition g ρ a k b m (u, s, w)).2 = (transition g ρ a k b m (u, t, w')).2 → ∀ j : ℤ,
          (transition g ρ a k b m (u, s, w)).1 - (transition g ρ a k b m (u, t, w')).1 =
            j * (2 * π) → w = w' ∧ ∃ i : ℤ, s - t = i * (2 * π)) ∧
      (∀ s w, transition g ρ a k b m (1, s, w) = ((Complex.log a).im + s, w)) ∧
      ∀ s w, ‖w‖ < δ₀ → crossPoint φ h (c ((Circle.exp s : ℂ), w)) =
        crossPoint φ h (c' ((Circle.exp (transition g ρ a k b m (0, s, w)).1 : ℂ),
          (transition g ρ a k b m (0, s, w)).2)) := by
  obtain ⟨δ, hδ, hrad⟩ := exists_radius_embedding (G := transition g ρ a k b m)
    IsLinearGerm.transition_add_period (fun u hu s => H.eventually_contDiffAt_transition hu s)
    (fun u _ s => congrArg Prod.snd (H.transition_core u s))
    (fun u hu => H.injective_transition hu) fun u hu => H.injective_fderiv_transition hu
  obtain ⟨δ', hδ', hne⟩ := H.exists_ne_zero
  refine ⟨min (min δ δ') (min (ρ / 2 * ρ) 1),
    lt_min (lt_min hδ hδ') (lt_min H.window_pos one_pos),
    (min_le_right _ _).trans (min_le_right _ _),
    fun u hu => ⟨fun s w hw => (hrad u hu).1 s w (hw.trans_le ((min_le_left _ _).trans
      (min_le_left _ _))), fun s t w w' hw hw' => (hrad u hu).2 s t w w'
      (hw.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (hw'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))⟩, fun s w => ?_, fun s w hw => ?_⟩
  · simp [transition, normalFactor, linearPath_apply, circleLog_zero, add_comm]
  have hwδ := hw.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hwρ := hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hw1 := hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hP1 := hne s w (hw.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  set Q := sideLog g ρ a k (s, w) with hQdef
  set V := sideDisc g ρ a k (s, w) with hVdef
  have hQ : Complex.exp Q = (g (innerSide ρ (s, w))).1 := by
    rw [hQdef, sideLog, Complex.exp_add, angleRatio,
      Complex.exp_log (mul_ne_zero hP1 (Complex.exp_ne_zero _)), Complex.exp_neg,
      mul_comm (g _).1, ← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
  have hG0 : transition g ρ a k b m (0, s, w) = (Q.im, V) := by
    refine Prod.ext ?_ ?_
    · simp [transition, Q, sideLog, add_comm]
    · simp [transition, normalFactor, linearPath_apply, normalLinearPart_apply,
        Complex.exp_log H.ne_zero_snd, V]
  have hv1 : ‖V‖ < 1 := by
    have := ((hrad 0 (left_mem_Icc.2 zero_le_one)).1 s w hwδ).2.1
    rwa [hG0] at this
  have hn := norm_innerSide (p := (s, w)) H.pos hwρ
  obtain ⟨hgd, hgc⟩ := hg _ hn
  have hx : boxFlow (-Real.log (ρ / 2)) (((Circle.exp s : Circle) : ℂ), w) =
      innerSide ρ (s, w) := by
    simp only [boxFlow_apply, neg_neg, Real.exp_log H.half_pos', Real.exp_neg, innerSide]
  have hy : boxFlow (-Q.re) (((Circle.exp Q.im : Circle) : ℂ), V) = g (innerSide ρ (s, w)) := by
    refine Prod.ext ?_ ?_
    · rw [boxFlow_apply, neg_neg]
      show Real.exp Q.re • ((Circle.exp Q.im : Circle) : ℂ) = _
      rw [Circle.coe_exp, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add,
        Complex.re_add_im, hQ]
    · rw [boxFlow_apply]
      show Real.exp (-Q.re) • Real.exp Q.re • (g (innerSide ρ (s, w))).2 = _
      rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hxd : (((Circle.exp s : Circle) : ℂ), w) ∈ boxDomain :=
    ⟨(Circle.norm_coe _).trans_lt one_lt_two, hw1.trans one_lt_two⟩
  have hyd : (((Circle.exp Q.im : Circle) : ℂ), V) ∈ boxDomain :=
    ⟨(Circle.norm_coe _).trans_lt one_lt_two, hv1.trans one_lt_two⟩
  have hJd : innerSide ρ (s, w) ∈ boxDomain :=
    ⟨((norm_fst_le _).trans_lt hn).trans_le (by linarith [H.le_one]),
      ((norm_snd_le _).trans_lt hn).trans_le (by linarith [H.le_one])⟩
  rw [hG0, ← crossPoint_flow hh hφ (hs _ (Circle.norm_coe _) hw1) (-Real.log (ρ / 2)),
    ← crossPoint_flow hh hφ (hs' _ (Circle.norm_coe _) hv1) (-Q.re),
    hc.flow_eq _ hxd _ (hx.symm ▸ hJd), hc'.flow_eq _ hyd _ (hy.symm ▸ hgd), hx, hy]
  exact congrArg (crossPoint φ h) hgc.symm

end HandleCalculus.Cerf

end
