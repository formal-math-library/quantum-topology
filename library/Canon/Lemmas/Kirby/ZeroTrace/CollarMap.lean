/-
The coordinates of a handle, carried by a tube into a shell around the sphere.
-/
import Canon.Kirby.Surgery
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold.AdaptedChart
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The collar map of a tube

For the `i`-th solid torus of a tube `T` in the 3-sphere the map
`(a, b) ↦ (2 - ‖a‖) • T i (arg a, b)` carries the
points with `0 < ‖a‖ < 2` of `ℂ × ℂ` injectively into `ℝ⁴`, the points with `1 ≤ ‖a‖` into the
ball, and it is the attaching map on `‖a‖ = 1`.  It is smooth with bijective differential there.

## Main definitions

* `Kirby.collarMap T i`: the map.
* `Kirby.shell`: the points with `3/4 < ‖a‖ < 5/4`.

## Main results

* `Kirby.contDiffAt_collarMap`, `Kirby.bijective_fderiv_collarMap`, `Kirby.injOn_collarMap`.
* `Kirby.isOpen_image_collarMap`, `Kirby.contDiffAt_invFunOn_collarMap`: its inverse on the image
  of the shell.
-/

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  (T : Knot.Tube K) (i : Fin n)

/-- The collar map `(a, b) ↦ (2 - ‖a‖) • T i (arg a, b)`. -/
def collarMap (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  (2 - ‖q.1‖) • (T i (Complex.arg q.1, q.2) : EuclideanSpace ℝ (Fin 4))

/-- The shell `3/4 < ‖a‖ < 5/4` of the handle coordinates. -/
def shell : Set (ℂ × ℂ) := {q | 3 / 4 < ‖q.1‖ ∧ ‖q.1‖ < 5 / 4}

/-- The shell is open. -/
theorem isOpen_shell : IsOpen shell :=
  (isOpen_lt continuous_const continuous_fst.norm).inter
    (isOpen_lt continuous_fst.norm continuous_const)

/-- The first coordinate is not `0` on the shell. -/
theorem ne_zero_of_mem_shell {q : ℂ × ℂ} (hq : q ∈ shell) : q.1 ≠ 0 :=
  norm_ne_zero_iff.1 (by linarith [hq.1])

/-- The collar map sends `(a, b)` to the sphere of radius `2 - ‖a‖` for `‖a‖ ≤ 2`. -/
theorem norm_collarMap {q : ℂ × ℂ} (hq : ‖q.1‖ ≤ 2) : ‖collarMap T i q‖ = 2 - ‖q.1‖ := by
  rw [collarMap, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hq),
    mem_sphere_zero_iff_norm.1 (T i _).2, mul_one]

/-- Where `‖a‖ = 1` the collar map is the attaching map. -/
theorem collarMap_of_norm_eq_one (a : Circle) (b : closedBall (0 : ℂ) 1) :
    collarMap T i ((a : ℂ), (b : ℂ)) = (attachingMap T i (a, b) : EuclideanSpace ℝ (Fin 4)) := by
  rw [collarMap, a.norm_coe, show (2 : ℝ) - 1 = 1 by norm_num, one_smul]
  rfl

/-- The collar map is injective on `0 < ‖a‖ < 2`. -/
theorem injOn_collarMap : InjOn (collarMap T i) {q | 0 < ‖q.1‖ ∧ ‖q.1‖ < 2} := by
  intro q hq q' hq' h
  have hx : ‖q.1‖ = ‖q'.1‖ := by
    have := congrArg norm h
    rw [norm_collarMap T i hq.2.le, norm_collarMap T i hq'.2.le] at this
    linarith
  unfold collarMap at h
  rw [← hx] at h
  obtain ⟨-, hb, k, hk⟩ :=
    T.injective (Subtype.ext (smul_right_injective _ (by linarith [hq.2]) h))
  refine Prod.ext ?_ hb
  rw [← Complex.norm_mul_exp_arg_mul_I q.1, ← Complex.norm_mul_exp_arg_mul_I q'.1, hx]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by
    rw [show Complex.arg q.1 = Complex.arg q'.1 + k * (2 * Real.pi) by linarith]
    push_cast
    ring⟩

/-- The collar map is injective on the shell. -/
theorem injOn_collarMap_shell : InjOn (collarMap T i) shell :=
  (injOn_collarMap T i).mono (show shell ⊆ {q | 0 < ‖q.1‖ ∧ ‖q.1‖ < 2} from fun p hp =>
    ⟨by linarith [hp.1], by linarith [hp.2]⟩)

/-- The polar coordinates of the handle about the direction of `a₀`, in the order of the cone
map. -/
def polarChart (a₀ : ℂ) (p : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  (2 - ‖p.1‖) • EuclideanSpace.single 0 1 +
    (Complex.arg a₀ + Complex.arg (p.1 / a₀)) • EuclideanSpace.single 1 1 +
    p.2.re • EuclideanSpace.single 2 1 + p.2.im • EuclideanSpace.single 3 1

/-- The radial entry of the polar coordinates is `2 - ‖a‖`. -/
theorem polarChart_zero (a₀ : ℂ) (p : ℂ × ℂ) : polarChart a₀ p 0 = 2 - ‖p.1‖ := by
  simp [polarChart]

/-- The entries of the polar coordinates seen by the tube. -/
theorem coneProj_polarChart (a₀ : ℂ) (p : ℂ × ℂ) :
    Knot.Tube.coneProj (polarChart a₀ p) = (Complex.arg a₀ + Complex.arg (p.1 / a₀), p.2) := by
  rw [Knot.Tube.coneProj_apply]
  simp [polarChart]

/-- In polar coordinates the collar map is the cone of the tube. -/
theorem collarMap_eq_cone {a₀ : ℂ} (h₀ : a₀ ≠ 0) {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    collarMap T i p = T.cone i (polarChart a₀ p) := by
  simp only [Knot.Tube.cone_eq, polarChart_zero, coneProj_polarChart, collarMap]
  refine congrArg (fun z : EuclideanSpace ℝ (Fin 4) => (2 - ‖p.1‖) • z)
    (congrArg Subtype.val (T.apply_eq_iff.2 ⟨rfl, rfl, ?_⟩))
  have h1 : ((Complex.arg p.1 : ℝ) : Real.Angle) =
      ((Complex.arg a₀ + Complex.arg (p.1 / a₀) : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add, ← Complex.arg_mul_coe_angle h₀ (div_ne_zero hp h₀),
      mul_div_cancel₀ _ h₀]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h1
  exact ⟨k, by rw [hk]; ring⟩

/-- The polar coordinates are smooth where `a / a₀` lies in the slit plane. -/
theorem contDiffAt_polarChart {a₀ : ℂ} {p : ℂ × ℂ} (hp : p.1 ≠ 0)
    (hs : p.1 / a₀ ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ (polarChart a₀) p := by
  have harg : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => Complex.arg (z.1 / a₀)) p := by
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => z.1 / a₀) p := contDiffAt_fst.div_const a₀
    have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log z).im) (p.1 / a₀) :=
      Complex.imCLM.contDiff.contDiffAt.comp _ ((Complex.contDiffAt_log hs).restrict_scalars ℝ)
    simpa [Function.comp_def, Complex.log_im] using h2.comp p h1
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => ‖z.1‖) p :=
    (contDiffAt_norm ℝ hp).comp p contDiffAt_fst
  exact ((((contDiffAt_const.sub hn).smul contDiffAt_const).add
    ((contDiffAt_const.add harg).smul contDiffAt_const)).add
    ((Complex.reCLM.contDiff.contDiffAt.comp p contDiffAt_snd).smul contDiffAt_const)).add
    ((Complex.imCLM.contDiff.contDiffAt.comp p contDiffAt_snd).smul contDiffAt_const)

/-- Near each point with `a ≠ 0` the collar map is the cone of the tube in polar coordinates. -/
theorem eventually_collarMap_eq {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    collarMap T i =ᶠ[𝓝 q] fun p => T.cone i (polarChart q.1 p) := by
  filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hq] with p hp
  exact collarMap_eq_cone T i hq hp

/-- The collar map is smooth where `a ≠ 0`. -/
theorem contDiffAt_collarMap {q : ℂ × ℂ} (hq : q.1 ≠ 0) : ContDiffAt ℝ ∞ (collarMap T i) q := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (eventually_collarMap_eq T i hq)
  have hcone : ContDiff ℝ ∞ (T.cone i) := by
    rw [Knot.Tube.cone_eq]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.smul
      ((T.contDiff_coe i).comp Knot.Tube.coneProj.contDiff)
  exact hcone.contDiffAt.comp q
    (contDiffAt_polarChart hq (by rw [div_self hq]; exact Complex.one_mem_slitPlane))

/-- The cone of the tube has injective differential at nonzero radius. -/
theorem injective_fderiv_cone {u : EuclideanSpace ℝ (Fin 4)} (hu : u 0 ≠ 0) :
    Injective (fderiv ℝ (T.cone i) u) := by
  have hd : DifferentiableAt ℝ (T.cone i) u := by
    rw [Knot.Tube.cone_eq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt).smul
      (((T.contDiff_coe i).differentiable (by simp) _).comp u
        Knot.Tube.coneProj.differentiableAt)
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hdet : IsUnit (T.coneJacobian i u).det := by
    rw [Knot.Tube.det_coneJacobian]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hu) (T.frameDet_ne_zero i _))
  have hJ : (T.coneJacobian i u).mulVec v.ofLp = 0 := by
    funext j
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp u hd.hasFDerivAt).unique
      (T.hasFDerivAt_cone_apply i u j)
    have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => L v) h1
    simpa [Matrix.mulVec, dotProduct, hv, sum_apply] using h2.symm
  exact PiLp.ext fun i => congrFun
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hdet)
      (hJ.trans (Matrix.mulVec_zero _).symm)) i

/-- The collar map has bijective differential where `0 < ‖a‖ < 2`. -/
theorem bijective_fderiv_collarMap {q : ℂ × ℂ} (hq : q.1 ≠ 0) (hq2 : ‖q.1‖ < 2) :
    Bijective (fderiv ℝ (collarMap T i) q) := by
  suffices hinj : Injective (fderiv ℝ (collarMap T i) q) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (collarMap T i) q).toLinearMap)
      (by rw [Module.finrank_prod, Complex.finrank_real_complex,
        finrank_euclideanSpace_fin])).1 hinj⟩
  set C := polarChart q.1 with hC
  have hs : q.1 / q.1 ∈ Complex.slitPlane := by
    rw [div_self hq]; exact Complex.one_mem_slitPlane
  have hCd := ((contDiffAt_polarChart hq hs).differentiableAt (by simp)).hasFDerivAt
  -- a left inverse of the polar coordinates
  let B : EuclideanSpace ℝ (Fin 4) → ℂ × ℂ := fun v =>
    ((((2 - v 0 : ℝ) : ℂ) * Complex.exp ((v 1 : ℂ) * Complex.I)), ⟨v 2, v 3⟩)
  have hB : ContDiff ℝ ∞ B := by
    have hp : ∀ i : Fin 4, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 4) => v i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine ContDiff.prodMk ?_ (Complex.equivRealProdCLM.symm.contDiff.comp ((hp 2).prodMk (hp 3)))
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (hp 0))).mul
      (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (hp 1)).mul contDiff_const))
  have hBC : B ∘ C =ᶠ[𝓝 q] id := by
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hq] with p hp
    refine Prod.ext ?_ (by simp [B, C, polarChart])
    have e : C p 1 = Complex.arg q.1 + Complex.arg (p.1 / q.1) := by simp [C, polarChart]
    show (((2 - C p 0 : ℝ) : ℂ) * Complex.exp ((C p 1 : ℂ) * Complex.I)) = p.1
    rw [hC, polarChart_zero, ← hC, e, sub_sub_cancel]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I p.1]
    congr 1
    have h1 : ((Complex.arg q.1 + Complex.arg (p.1 / q.1) : ℝ) : Real.Angle) =
        ((Complex.arg p.1 : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add, ← Complex.arg_mul_coe_angle hq (div_ne_zero hp hq),
        mul_div_cancel₀ _ hq]
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h1
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by
      rw [show Complex.arg q.1 + Complex.arg (p.1 / q.1) =
        Complex.arg p.1 + 2 * Real.pi * k by linarith]
      push_cast
      ring⟩
  have hid := ((hB.differentiable (by simp) _).hasFDerivAt.comp q hCd).congr_of_eventuallyEq
    hBC.symm
  have hkey : ∀ v, fderiv ℝ B (C q) (fderiv ℝ C q v) = v := fun v =>
    congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => L v) (hid.unique (hasFDerivAt_id q))
  have hcone : DifferentiableAt ℝ (T.cone i) (C q) := by
    rw [Knot.Tube.cone_eq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt).smul
      (((T.contDiff_coe i).differentiable (by simp) _).comp _
        Knot.Tube.coneProj.differentiableAt)
  rw [(eventually_collarMap_eq T i hq).fderiv_eq]
  change Injective (fderiv ℝ (T.cone i ∘ C) q)
  rw [(hcone.hasFDerivAt.comp q hCd).fderiv]
  intro v w h
  have := injective_fderiv_cone T i (u := C q) (by rw [hC, polarChart_zero]; linarith) h
  rw [← hkey v, ← hkey w]
  exact congrArg (fderiv ℝ B (C q)) this

/-- Near a point of the shell the inverse of the collar map is a local inverse. -/
theorem exists_nhds_invFunOn_collarMap {q : ℂ × ℂ} (hq : q ∈ shell) :
    collarMap T i '' shell ∈ 𝓝 (collarMap T i q) ∧
      ContDiffAt ℝ ∞ (invFunOn (collarMap T i) shell) (collarMap T i q) := by
  have hinj := injOn_collarMap_shell T i
  let A : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (LinearEquiv.ofBijective (fderiv ℝ (collarMap T i) q).toLinearMap
      (bijective_fderiv_collarMap T i (ne_zero_of_mem_shell hq)
        (by linarith [hq.2]))).toContinuousLinearEquiv
  have hA : HasFDerivAt (collarMap T i) (A : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4)) q := by
    refine ((contDiffAt_collarMap T i (ne_zero_of_mem_shell hq)).differentiableAt
      (by simp)).hasFDerivAt.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => rfl
  obtain ⟨Γ, hqΓ, hΓ, hΓf, -, hΓs⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn
    isOpen_shell hq (fun p hp =>
      (contDiffAt_collarMap T i (ne_zero_of_mem_shell hp)).contDiffWithinAt) hA
  have hy : collarMap T i q ∈ Γ.target := hΓf q ▸ Γ.map_source hqΓ
  have hev : ∀ᶠ y in 𝓝 (collarMap T i q),
      y ∈ collarMap T i '' shell ∧ invFunOn (collarMap T i) shell y = Γ.symm y := by
    filter_upwards [Γ.open_target.mem_nhds hy] with y hy
    have h1 : collarMap T i (Γ.symm y) = y := (hΓf _).symm.trans (Γ.right_inv hy)
    have h2 : y ∈ collarMap T i '' shell := ⟨_, hΓ (Γ.map_target hy), h1⟩
    exact ⟨h2, hinj (invFunOn_mem h2) (hΓ (Γ.map_target hy)) ((invFunOn_eq h2).trans h1.symm)⟩
  exact ⟨hev.mono fun y hy => hy.1, (hΓs.contDiffAt
    (Γ.open_target.mem_nhds hy)).congr_of_eventuallyEq
    (hev.mono fun y hy => hy.2)⟩

/-- The image of the shell under the collar map is open. -/
theorem isOpen_image_collarMap : IsOpen (collarMap T i '' shell) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨q, hq, rfl⟩
  exact (exists_nhds_invFunOn_collarMap T i hq).1

/-- The inverse of the collar map on the shell undoes it. -/
theorem invFunOn_collarMap {q : ℂ × ℂ} (hq : q ∈ shell) :
    invFunOn (collarMap T i) shell (collarMap T i q) = q :=
  (injOn_collarMap_shell T i).leftInvOn_invFunOn hq

/-- The inverse of the collar map is smooth on the image of the shell. -/
theorem contDiffAt_invFunOn_collarMap {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ collarMap T i '' shell) : ContDiffAt ℝ ∞ (invFunOn (collarMap T i) shell) p := by
  obtain ⟨q, hq, rfl⟩ := hp
  exact (exists_nhds_invFunOn_collarMap T i hq).2

end Kirby

end
