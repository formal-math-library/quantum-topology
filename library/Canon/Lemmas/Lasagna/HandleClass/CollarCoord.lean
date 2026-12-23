/-
Coordinates along the cones of the solid tori in the 0-handle, and the profiles of the readings.
-/
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Lasagna.CoreFilling.HandleMaps
import Canon.Lemmas.Lasagna.HandleClass.PlaneCollapse
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Inversion

/-!
# Coordinates on the cones of the solid tori

Inside the 0-handle `(ρ, t, ζ) ↦ g (ρ • T i (t, ζ))` has an inverse near each point.  A strand
at the disc coordinate `p` is there the plane `ζ = p` with coordinate `ρ + t i`, which the reading
of the handle sends to the collapse of `Lasagna.shellPlaneMap p c (ρ + t i)`.

## Main results

* `Lasagna.IsHandleMaps.exists_collarCoord`: the local inverse.
* `Lasagna.preservesAt_neg_planeCollapse_shellPlaneMap`: the orientation of the profile.
-/

open Set Metric Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The coordinates `(ρ, t, ζ)` as a point of `ℝ⁴`. -/
def collarPoint (w ζ : ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[w.re, w.im, ζ.re, ζ.im]

theorem cone_collarPoint (T : Knot.Tube L) (i : Fin m) (w ζ : ℂ) :
    T.cone i (collarPoint w ζ) = w.re • (T i (w.im, ζ) : EuclideanSpace ℝ (Fin 4)) := by
  simp [Knot.Tube.cone, collarPoint]

theorem contDiff_collarPoint (ζ : ℂ) : ContDiff ℝ ∞ fun w : ℂ => collarPoint w ζ := by
  refine (PiLp.contDiff_toLp).comp (contDiff_pi.2 fun i => ?_)
  fin_cases i <;> simp
  · exact Complex.reCLM.contDiff
  · exact Complex.imCLM.contDiff
  all_goals exact contDiff_const

/-- The plane coordinate `ρ + t i` of collar coordinates. -/
def planeCoord : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 4)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 4)).smulRight Complex.I

theorem planeCoord_apply (v : EuclideanSpace ℝ (Fin 4)) : planeCoord v = ⟨v 0, v 1⟩ := by
  apply Complex.ext <;> simp [planeCoord]

theorem planeCoord_collarPoint (w ζ : ℂ) : planeCoord (collarPoint w ζ) = w := by
  rw [planeCoord_apply]
  apply Complex.ext <;> simp [collarPoint]

/-- The disc coordinate of collar coordinates. -/
def discCoord (v : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨v 2, v 3⟩

theorem discCoord_collarPoint (w ζ : ℂ) : discCoord (collarPoint w ζ) = ζ := by
  apply Complex.ext <;> simp [discCoord, collarPoint]

theorem continuous_discCoord : Continuous discCoord :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun v : EuclideanSpace ℝ (Fin 4) => (v 2, v 3))
    ((PiLp.continuous_apply 2 _ (2 : Fin 4)).prodMk (PiLp.continuous_apply 2 _ (3 : Fin 4)))

theorem collarPoint_planeCoord (v : EuclideanSpace ℝ (Fin 4)) :
    collarPoint (planeCoord v) (discCoord v) = v := by
  ext i
  fin_cases i <;> simp [collarPoint, planeCoord_apply, discCoord]

theorem cone_eq_smul_planeCoord (T : Knot.Tube L) (i : Fin m) (v : EuclideanSpace ℝ (Fin 4)) :
    T.cone i v = (planeCoord v).re •
      (T i ((planeCoord v).im, discCoord v) : EuclideanSpace ℝ (Fin 4)) := by
  conv_lhs => rw [← collarPoint_planeCoord v]
  exact cone_collarPoint T i _ _

/-- The differential of the cone map is injective off the apex. -/
theorem injective_fderiv_cone (T : Knot.Tube L) (i : Fin m) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v 0 ≠ 0) : Injective (fderiv ℝ (T.cone i) v) := by
  set f := fun q => (T i q : EuclideanSpace ℝ (Fin 4))
  set D := fderiv ℝ f (Knot.Tube.coneProj v)
  have hd : HasFDerivAt (T.cone i) (v 0 • D.comp Knot.Tube.coneProj +
      (EuclideanSpace.proj (0 : Fin 4)).smulRight (f (Knot.Tube.coneProj v))) v := by
    rw [Knot.Tube.cone_eq]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.smul
      ((((T.contDiff_coe i).differentiable (by simp)) _).hasFDerivAt.comp v
        Knot.Tube.coneProj.hasFDerivAt)
  rw [hd.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
  have hh' : v 0 • D (Knot.Tube.coneProj h) + h 0 • f (Knot.Tube.coneProj v) = 0 := by
    simpa using hh
  have h0 : h 0 = 0 := by
    have := congrArg (fun u => inner ℝ (f (Knot.Tube.coneProj v)) u) hh'
    simp only [inner_add_right, inner_smul_right, inner_zero_right] at this
    rw [T.inner_coe_fderiv_coe i, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at this
    simpa using this
  rw [h0, zero_smul, add_zero, smul_eq_zero] at hh'
  have h1 : Knot.Tube.coneProj h = 0 :=
    T.fderiv_coe_injective i _ ((hh'.resolve_left hv).trans (map_zero D).symm)
  rw [Knot.Tube.coneProj_apply, Prod.mk_eq_zero] at h1
  ext j
  fin_cases j
  · simpa using h0
  · simpa using h1.1
  · simpa using congrArg Complex.re h1.2
  · simpa using congrArg Complex.im h1.2

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {T : Knot.Tube L}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- **Collar coordinates.**  Near the point `g (ρ₀ • T i (t₀, p))` of the inside of the 0-handle
there is a smooth inverse `Λ` of `(ρ, t, ζ) ↦ g (ρ • T i (t, ζ))`. -/
theorem IsHandleMaps.exists_collarCoord (h : IsHandleMaps o T g η) (i : Fin m) {w₀ : ℂ}
    (hw : w₀.re ∈ Ioo (0 : ℝ) 1) (p : ℂ) :
    ∃ Λ : W → EuclideanSpace ℝ (Fin 4),
      ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ Λ
        (g (w₀.re • (T i (w₀.im, p) : EuclideanSpace ℝ (Fin 4)))) ∧
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) (g ∘ T.cone i)
        (collarPoint w₀ p) ∧
      (∀ᶠ v in 𝓝 (collarPoint w₀ p), Λ (g (T.cone i v)) = v) ∧
      ∀ᶠ x in 𝓝 (g (w₀.re • (T i (w₀.im, p) : EuclideanSpace ℝ (Fin 4)))),
        g (T.cone i (Λ x)) = x := by
  obtain ⟨φ, -, -, hgd, -⟩ := h
  set v₀ := collarPoint w₀ p
  have hball : T.cone i v₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [cone_collarPoint, mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg hw.1.le]
    exact hw.2
  have hoff : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Kirby.IsLocalDiffeomorphWithinAt (𝓡∂ 4) g (closedBall 0 1) y := fun y hy =>
    hgd y ⟨ball_subset_closedBall hy, by
      simp only [mem_iUnion, not_exists]
      rintro j ⟨z, -, rfl⟩
      exact (mem_ball_zero_iff.1 hy).ne (norm_eq_of_mem_sphere z)⟩
  have hn : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∈ 𝓝 y := fun y hy =>
    mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall
  have hcone : ContDiff ℝ ∞ (T.cone i) := by
    rw [Knot.Tube.cone_eq]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.smul
      ((T.contDiff_coe i).comp Knot.Tube.coneProj.contDiff)
  have hsm : ∀ᶠ v in 𝓝 v₀,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ (g ∘ T.cone i) v := by
    have hO : IsOpen (T.cone i ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 4)))).preimage hcone.continuous
    have hv₀ : v₀ ∈ T.cone i ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := hball
    filter_upwards [hO.mem_nhds hv₀] with v hv
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ g (T.cone i v) :=
      (hoff _ hv).1.contMDiffAt (hn _ hv)
    have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        (T.cone i) v := hcone.contMDiff.contMDiffAt
    exact h1.comp v h2
  obtain ⟨hs, A, hA, hAb⟩ := hoff _ hball
  have hbij : Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) (g ∘ T.cone i) v₀) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) g (T.cone i v₀) A :=
      hA.hasMFDerivAt (hn _ hball)
    have h2 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (T.cone i) v₀ (fderiv ℝ (T.cone i) v₀) :=
      ((hcone.differentiable (by simp)) v₀).hasFDerivAt.hasMFDerivAt
    rw [(h1.comp v₀ h2).mfderiv]
    have hi := injective_fderiv_cone T i (v := v₀) (by simpa [v₀, collarPoint] using hw.1.ne')
    exact hAb.comp ⟨hi, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (T.cone i) v₀).toLinearMap)).1 hi⟩
  have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint hsm hbij
  have hx₀ : g (w₀.re • (T i (w₀.im, p) : EuclideanSpace ℝ (Fin 4))) = (g ∘ T.cone i) v₀ := by
    rw [comp_apply, cone_collarPoint]
  rw [hx₀]
  exact ⟨hloc.localInverse, hloc.localInverse_contMDiffAt, hloc.mdifferentiableAt (by simp),
    hloc.localInverse_eventuallyEq_left, hloc.localInverse_eventuallyEq_right⟩

/-- The radius at the height `ρ` of a strand at the disc coordinate `p` in the reading shrunk by
`c`. -/
def shellRadius (p : ℂ) (c ρ : ℝ) : ℝ := 2 - ρ * (1 - ‖p‖) + c * (1 - ρ)

/-- The profile of a reading along a strand. -/
def shellPlaneMap (p : ℂ) (c : ℝ) (w : ℂ) : ℂ :=
  shellRadius p c w.re • (Circle.exp w.im : ℂ)

theorem shellRadius_pos {p : ℂ} {c ρ : ℝ} (hc : 0 ≤ c) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    0 < shellRadius p c ρ := by
  rw [shellRadius]
  nlinarith [norm_nonneg p, hρ.1, hρ.2]

theorem norm_shellPlaneMap {p : ℂ} {c : ℝ} {w : ℂ} (hc : 0 ≤ c) (hw : w.re ∈ Icc (0 : ℝ) 1) :
    ‖shellPlaneMap p c w‖ = shellRadius p c w.re := by
  rw [shellPlaneMap, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (shellRadius_pos hc hw).le]

theorem contDiff_shellPlaneMap (p : ℂ) (c : ℝ) : ContDiff ℝ ∞ (shellPlaneMap p c) := by
  have hre := Complex.reCLM.contDiff (n := ∞)
  have h1 : ContDiff ℝ ∞ fun w : ℂ => shellRadius p c w.re :=
    (contDiff_const.sub (hre.mul contDiff_const)).add
      (contDiff_const.mul (contDiff_const.sub hre))
  have h2 : ContDiff ℝ ∞ fun w : ℂ => Complex.exp ((w.im : ℂ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const).cexp
  rw [show shellPlaneMap p c =
    fun w => shellRadius p c w.re • Complex.exp ((w.im : ℂ) * Complex.I) from
      funext fun w => by simp [shellPlaneMap, Circle.coe_exp]]
  exact h1.smul h2

/-- Along a strand the collapse of the profile reverses orientation: it moves inwards. -/
theorem preservesAt_neg_planeCollapse_shellPlaneMap {o' : Manifold.Orientation (𝓡 2) S2}
    (ho' : ∀ u : ℂ, u ≠ 0 → ‖u‖ < 2 → planeOrientation.PreservesAt o' planeCollapse u)
    {p : ℂ} {c : ℝ} {w : ℂ} (hc : 0 ≤ c) (hp : ‖p‖ < 1) (hw : w.re ∈ Icc (0 : ℝ) 1)
    (h2 : shellRadius p c w.re < 2) :
    planeOrientation.PreservesAt (-o') (planeCollapse ∘ shellPlaneMap p c) w := by
  have hn := norm_shellPlaneMap (p := p) hc hw
  have hR := shellRadius_pos (p := p) hc hw
  have hne : shellPlaneMap p c w ≠ 0 := norm_ne_zero_iff.1 (hn ▸ hR.ne')
  set a : ℝ := -(1 - ‖p‖) - c
  have hr : HasFDerivAt (fun z : ℂ => shellRadius p c z.re) (a • Complex.reCLM) w := by
    have : (fun z : ℂ => shellRadius p c z.re) = fun z => a • z.re + (2 + c) := by
      funext z; simp only [shellRadius, a, smul_eq_mul]; ring
    rw [this]
    exact ((Complex.reCLM.hasFDerivAt (x := w)).const_smul a).add_const _
  have he : HasFDerivAt (fun z : ℂ => Complex.exp ((z.im : ℂ) * Complex.I))
      (Complex.exp ((w.im : ℂ) * Complex.I) •
        (Complex.imCLM.smulRight Complex.I)) w := by
    have h := (Complex.imCLM.smulRight Complex.I).hasFDerivAt (x := w) |>.cexp
    simpa using h
  have hu : HasFDerivAt (shellPlaneMap p c)
      (shellRadius p c w.re • (Complex.exp ((w.im : ℂ) * Complex.I) •
        (Complex.imCLM.smulRight Complex.I)) +
        (a • Complex.reCLM).smulRight (Complex.exp ((w.im : ℂ) * Complex.I))) w := by
    have := hr.smul he
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun z => by
      simp [shellPlaneMap, Circle.coe_exp])
  have hmd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (shellPlaneMap p c) w = _ := hu.hasMFDerivAt.mfderiv
  have hneg : planeOrientation.PreservesAt (-planeOrientation) (shellPlaneMap p c) w := by
    refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl hmd ?_
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.basisOneI]
    nlinarith [Real.sin_sq_add_cos_sq w.im,
      show a * shellRadius p c w.re < 0 from mul_neg_of_neg_of_pos (by linarith) hR]
  exact (ho' _ hne (hn ▸ h2)).neg.comp hneg
    ((contMDiffAt_planeCollapse hne (hn ▸ h2)).mdifferentiableAt (by simp))
    hu.hasMFDerivAt.mdifferentiableAt

end Lasagna

end
