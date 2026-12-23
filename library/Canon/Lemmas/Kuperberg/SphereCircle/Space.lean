/-
Punctured space as a covering of the product of the 2-sphere and the circle.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Punctured space over the product of the 2-sphere and the circle

The product of the 2-sphere and the circle is `ℝ³` without the origin modulo the dilation by `64`.
The covering map `Kuperberg.SphereCircle.proj` sends `u` to its direction and to the point of the
circle with the angle `log ‖u‖` times `2π / log 64`. The product is charted over `ℝ³` through
`Kuperberg.SphereCircle.model` and oriented so that the covering map preserves orientation.

## Main definitions

* `Kuperberg.SphereCircle.Space`, `Kuperberg.SphereCircle.model`: the manifold and its model.
* `Kuperberg.SphereCircle.proj`, `Kuperberg.SphereCircle.lift`: the covering map and its section
  with values in the shell `1/8 < ‖u‖ ≤ 8`.
* `Kuperberg.SphereCircle.orientation`: the orientation.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Module

namespace Kuperberg.SphereCircle

/-- The product of the unit sphere of `ℝ³` and the circle. -/
abbrev Space : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle

/-- A linear identification of `ℝ² × ℝ` with `ℝ³`. -/
noncomputable def modelEquiv :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The model with corners of the product of the 2-sphere and the circle, with values in `ℝ³`. -/
noncomputable abbrev model :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3))
      (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))) :=
  ((𝓡 2).prod (𝓡 1)).transContinuousLinearEquiv modelEquiv

/-- The product of the 2-sphere and the circle has no boundary for this model. -/
theorem boundarylessManifold : BoundarylessManifold model Space := by
  have : model.Boundaryless :=
    ⟨by rw [ModelWithCorners.transContinuousLinearEquiv_range, ModelWithCorners.range_eq_univ,
      image_univ, modelEquiv.surjective.range_eq]⟩
  infer_instance

/-- The period of the logarithm of the radius, per radian of the circle. -/
noncomputable def logRate : ℝ := Real.log 64 / (2 * π)

/-- The rate `Kuperberg.SphereCircle.logRate` is positive. -/
theorem logRate_pos : 0 < logRate := div_pos (Real.log_pos (by norm_num)) (by positivity)

/-- A point of the unit sphere in the direction of a non-zero vector, and an arbitrary point for
the zero vector. -/
noncomputable def direction (u : EuclideanSpace ℝ (Fin 3)) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  if hu : u = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖u‖⁻¹ • u, by simp [norm_smul, hu]⟩

/-- The direction of a non-zero vector, as a vector. -/
theorem coe_direction {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    (direction u : EuclideanSpace ℝ (Fin 3)) = ‖u‖⁻¹ • u := by
  simp [direction, hu]

/-- The covering map from punctured space to the product of the 2-sphere and the circle. -/
noncomputable def proj (u : EuclideanSpace ℝ (Fin 3)) : Space :=
  (direction u, Circle.exp (Real.log ‖u‖ / logRate))

/-- The radius of the section of the covering map over a point. -/
noncomputable def radius (p : Space) : ℝ := Real.exp (logRate * Complex.arg (p.2 : ℂ))

/-- The section of the covering map with values in the shell `1/8 < ‖u‖ ≤ 8`. -/
noncomputable def lift (p : Space) : EuclideanSpace ℝ (Fin 3) :=
  radius p • (p.1 : EuclideanSpace ℝ (Fin 3))

/-- The radius of the section is positive. -/
theorem radius_pos (p : Space) : 0 < radius p := Real.exp_pos _

/-- The radius of the section is in the range from `1/8` to `8`. -/
theorem radius_mem (p : Space) : radius p ∈ Ioc (1 / 8 : ℝ) 8 := by
  have h8 : Real.log 64 = 2 * Real.log 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have e : ∀ t, logRate * t = Real.log 8 * (t / π) := by
    intro t
    rw [logRate, h8]
    field_simp
  have hl : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have h1 := Complex.neg_pi_lt_arg (p.2 : ℂ)
  have h2 := Complex.arg_le_pi (p.2 : ℂ)
  have hπ := Real.pi_pos
  constructor
  · have : -Real.log 8 < logRate * Complex.arg (p.2 : ℂ) := by
      rw [e]
      have : -1 < Complex.arg (p.2 : ℂ) / π := by rw [lt_div_iff₀ hπ]; linarith
      nlinarith
    have h := Real.exp_lt_exp.2 this
    rwa [Real.exp_neg, Real.exp_log (by norm_num), ← one_div] at h
  · have : logRate * Complex.arg (p.2 : ℂ) ≤ Real.log 8 := by
      rw [e]
      exact mul_le_of_le_one_right hl.le ((div_le_one hπ).2 h2)
    have h := Real.exp_le_exp.2 this
    rwa [Real.exp_log (by norm_num)] at h

/-- The length of the section is its radius. -/
theorem norm_lift (p : Space) : ‖lift p‖ = radius p := by
  rw [lift, norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.norm_eq_abs,
    abs_of_pos (radius_pos p)]

/-- The section does not take the value zero. -/
theorem lift_ne_zero (p : Space) : lift p ≠ 0 := by
  rw [← norm_pos_iff, norm_lift]
  exact radius_pos p

/-- The covering map has the section `Kuperberg.SphereCircle.lift`. -/
theorem proj_lift (p : Space) : proj (lift p) = p := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [proj, coe_direction (lift_ne_zero p), norm_lift, lift, smul_smul,
      inv_mul_cancel₀ (radius_pos p).ne', one_smul]
  · simp only [proj, norm_lift, radius, Real.log_exp]
    rw [mul_div_cancel_left₀ _ logRate_pos.ne', Circle.exp_arg]

/-- Two non-zero vectors have the same image exactly when one is the other times a power of
`64`. -/
theorem proj_eq_proj_iff {u v : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) (hv : v ≠ 0) :
    proj u = proj v ↔ ∃ m : ℤ, v = ((64 : ℝ) ^ m) • u := by
  constructor
  · intro h
    have h1 : ‖u‖⁻¹ • u = ‖v‖⁻¹ • v := by
      rw [← coe_direction hu, ← coe_direction hv]
      exact congrArg (fun p : Space => (p.1 : EuclideanSpace ℝ (Fin 3))) h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    refine ⟨-m, ?_⟩
    have hlog : Real.log ‖v‖ = Real.log ((64 : ℝ) ^ (-m) * ‖u‖) := by
      rw [Real.log_mul (zpow_ne_zero _ (by norm_num)) (norm_ne_zero_iff.2 hu), Real.log_zpow]
      rw [div_eq_iff logRate_pos.ne'] at hm
      have : (m : ℝ) * (2 * π) * logRate = m * Real.log 64 := by
        rw [logRate]
        field_simp
      rw [add_mul, div_mul_cancel₀ _ logRate_pos.ne', this] at hm
      push_cast
      linarith
    have hnorm : ‖v‖ = (64 : ℝ) ^ (-m) * ‖u‖ :=
      Real.log_injOn_pos (norm_pos_iff.2 hv)
        (mul_pos (zpow_pos (by norm_num) _) (norm_pos_iff.2 hu)) hlog
    calc v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ (by simp [hv]), one_smul]
      _ = ((64 : ℝ) ^ (-m) * ‖u‖) • (‖u‖⁻¹ • u) := by rw [← h1, ← hnorm]
      _ = ((64 : ℝ) ^ (-m)) • u := by
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (by simp [hu]), mul_one]
  · rintro ⟨m, rfl⟩
    have hm : (0 : ℝ) < (64 : ℝ) ^ m := zpow_pos (by norm_num) m
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp only [proj]
      rw [coe_direction hu, coe_direction hv, norm_smul, Real.norm_eq_abs, abs_of_pos hm,
        smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hm.ne', mul_one]
    · simp only [proj, norm_smul, Real.norm_eq_abs, abs_of_pos hm]
      refine Circle.exp_eq_exp.2 ⟨-m, ?_⟩
      rw [Real.log_mul hm.ne' (norm_ne_zero_iff.2 hu), Real.log_zpow, logRate]
      have : Real.log 64 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      push_cast
      field_simp
      ring

/-- Dilations by powers of `64` do not change the image. -/
theorem proj_zpow_smul {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) (m : ℤ) :
    proj (((64 : ℝ) ^ m) • u) = proj u :=
  ((proj_eq_proj_iff hu (smul_ne_zero (zpow_ne_zero m (by norm_num)) hu)).2 ⟨m, rfl⟩).symm

/-- Two vectors with the same image whose lengths differ by a factor below `64` are equal. -/
theorem eq_of_proj_eq {u v : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : proj u = proj v) (h1 : ‖v‖ < 64 * ‖u‖) (h2 : ‖u‖ < 64 * ‖v‖) : u = v := by
  obtain ⟨m, rfl⟩ := (proj_eq_proj_iff hu hv).1 h
  have hm : (0 : ℝ) < (64 : ℝ) ^ m := zpow_pos (by norm_num) m
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm] at h1 h2
  have h3 : (64 : ℝ) ^ m < 64 := lt_of_mul_lt_mul_right h1 (norm_nonneg u)
  have h4 : 1 < 64 * (64 : ℝ) ^ m := by
    rw [← mul_assoc] at h2
    exact (lt_mul_iff_one_lt_left (norm_pos_iff.2 hu)).1 h2
  have h5 : m < 1 := by
    by_contra hc
    have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 64 by norm_num) (not_lt.1 hc)
    rw [zpow_one] at this
    linarith
  have h6 : -1 < m := by
    by_contra hc
    have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 64 by norm_num) (not_lt.1 hc)
    rw [zpow_neg_one] at this
    linarith
  obtain rfl : m = 0 := by omega
  simp

/-- The covering map is smooth away from the origin. -/
theorem contMDiffAt_proj {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    ContMDiffAt (𝓡 3) model ∞ proj u := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have h1 : ContMDiffAt (𝓡 3) (𝓡 2) ∞ direction u := by
    refine (contMDiffAt_subtype_iff (U := U) (x := ⟨u, hu⟩)).1 ?_
    have e : (fun x : U => direction (x : EuclideanSpace ℝ (Fin 3))) =
        Set.codRestrict (fun x : U => ‖(x : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (x : EuclideanSpace ℝ
          (Fin 3))) _ (fun x => by simp [norm_smul, show (x : EuclideanSpace ℝ (Fin 3)) ≠ 0
            from x.2]) := by
      funext x
      exact Subtype.ext (coe_direction x.2)
    rw [e]
    refine (ContMDiff.codRestrict_sphere (fun x => ?_) _).contMDiffAt
    have hx : (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := x.2
    refine (contMDiffAt_subtype_iff
      (f := fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖⁻¹ • y)).2 ?_
    exact (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id).contMDiffAt
  have h2 : ContMDiffAt (𝓡 3) (𝓡 1) ∞
      (fun y : EuclideanSpace ℝ (Fin 3) => Circle.exp (Real.log ‖y‖ / logRate)) u :=
    contMDiff_circleExp.contMDiffAt.comp u
      (((contDiffAt_norm ℝ hu).log (norm_ne_zero_iff.2 hu)).div_const _).contMDiffAt
  exact (ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_right modelEquiv).2 (h1.prodMk h2)

/-- The covering map is differentiable away from the origin. -/
theorem mdifferentiableAt_proj {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    MDifferentiableAt (𝓡 3) model proj u :=
  (contMDiffAt_proj hu).mdifferentiableAt (by simp)

/-- The inverse of the covering map near the image of the point `u`: its direction part is kept
and the radius is read on the branch of the logarithm which contains `‖u‖`. -/
noncomputable def branch (u : EuclideanSpace ℝ (Fin 3)) (p : Space) :
    EuclideanSpace ℝ (Fin 3) :=
  (‖u‖ * Real.exp (logRate *
    (Complex.log ((p.2 : ℂ) * (Circle.exp (-(Real.log ‖u‖ / logRate)) : ℂ))).im)) •
      (p.1 : EuclideanSpace ℝ (Fin 3))

/-- The branch is smooth at the image of its point. -/
theorem contMDiffAt_branch {u : EuclideanSpace ℝ (Fin 3)} :
    ContMDiffAt model (𝓡 3) ∞ (branch u) (proj u) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h1 : ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞
      (fun p : Space => (p.1 : EuclideanSpace ℝ (Fin 3))) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  have h2 : ContMDiff ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (fun p : Space => (p.2 : ℂ)) :=
    contMDiff_coe_sphere.comp contMDiff_snd
  have hval : ((proj u).2 : ℂ) * (Circle.exp (-(Real.log ‖u‖ / logRate)) : ℂ) = 1 := by
    rw [← Circle.coe_mul, proj, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one]
  have hg : ContDiffAt ℝ ∞ (fun z : ℂ => ‖u‖ * Real.exp (logRate *
      (Complex.log (z * (Circle.exp (-(Real.log ‖u‖ / logRate)) : ℂ))).im))
      ((proj u).2 : ℂ) := by
    refine contDiffAt_const.mul (Real.contDiff_exp.contDiffAt.comp _ (contDiffAt_const.mul ?_))
    refine ContDiffAt.comp (g := Complex.im) (f := fun z : ℂ =>
      Complex.log (z * (Circle.exp (-(Real.log ‖u‖ / logRate)) : ℂ))) _
      Complex.imCLM.contDiff.contDiffAt ?_
    refine ContDiffAt.comp (g := Complex.log) _ ?_ (contDiffAt_id.mul contDiffAt_const)
    rw [hval]
    exact (analyticAt_clog Complex.one_mem_slitPlane).restrictScalars.contDiffAt (𝕜 := ℝ)
  have h3 : ContMDiffAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (branch u) (proj u) :=
    ContMDiffAt.smul (hg.contMDiffAt.comp (proj u) h2.contMDiffAt) h1.contMDiffAt
  have h4 : ContMDiffAt model ((𝓡 2).prod (𝓡 1)) ∞ (id : Space → Space) (proj u) :=
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv ((𝓡 2).prod (𝓡 1)) Space (n := ∞)
      modelEquiv).symm.contMDiff.contMDiffAt
  exact ContMDiffAt.comp (g := branch u) (f := (id : Space → Space)) (proj u) h3 h4

/-- Near its point the branch inverts the covering map on the right. -/
theorem proj_branch {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) (p : Space) :
    proj (branch u p) = p := by
  set c : Circle := Circle.exp (-(Real.log ‖u‖ / logRate))
  have hr : 0 < ‖u‖ * Real.exp (logRate * (Complex.log ((p.2 : ℂ) * (c : ℂ))).im) :=
    mul_pos (norm_pos_iff.2 hu) (Real.exp_pos _)
  have hne : branch u p ≠ 0 :=
    smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere p.1)
  have hn : ‖branch u p‖ =
      ‖u‖ * Real.exp (logRate * (Complex.log ((p.2 : ℂ) * (c : ℂ))).im) := by
    rw [branch, norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.norm_eq_abs,
      abs_of_pos hr]
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp only [proj]
    rw [coe_direction hne, hn, branch, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  · simp only [proj, hn]
    rw [Real.log_mul (norm_ne_zero_iff.2 hu) (Real.exp_pos _).ne', Real.log_exp, add_div,
      mul_div_cancel_left₀ _ logRate_pos.ne', Circle.exp_add, Complex.log_im,
      ← Circle.coe_mul, Circle.exp_arg]
    simp [c, Circle.exp_neg]

/-- Near its point the branch inverts the covering map on the left. -/
theorem eventually_branch_proj {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    ∀ᶠ v in 𝓝 u, branch u (proj v) = v := by
  have h0 : branch u (proj u) = u := by
    have : (Circle.exp (Real.log ‖u‖ / logRate) : ℂ) *
        (Circle.exp (-(Real.log ‖u‖ / logRate)) : ℂ) = 1 := by
      rw [← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one]
    simp only [branch, proj, this, Complex.log_one, Complex.zero_im, mul_zero, Real.exp_zero,
      mul_one, coe_direction hu, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu), one_smul]
  have hc : ContinuousAt (fun v => branch u (proj v)) u :=
    ContinuousAt.comp (g := branch u) contMDiffAt_branch.continuousAt
      (contMDiffAt_proj hu).continuousAt
  have hpos := norm_pos_iff.2 hu
  filter_upwards [isOpen_compl_singleton.mem_nhds hu,
    hc.norm.eventually (isOpen_Ioo.mem_nhds (show ‖branch u (proj u)‖ ∈
      Ioo (‖u‖ / 2) (2 * ‖u‖) by rw [h0]; exact ⟨by linarith, by linarith⟩)),
    continuous_norm.continuousAt.eventually (isOpen_Ioo.mem_nhds (show ‖u‖ ∈
      Ioo (‖u‖ / 2) (2 * ‖u‖) from ⟨by linarith, by linarith⟩))] with v hv hb hn
  have hb' : branch u (proj v) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hb
    linarith [hb.1]
  exact eq_of_proj_eq hb' hv (proj_branch hu _) (by linarith [hn.2, hb.1]) (by linarith [hb.2, hn.1])

/-- The differential of the covering map is bijective away from the origin. -/
theorem bijective_mfderiv_proj {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    Function.Bijective (mfderiv (𝓡 3) model proj u) := by
  have hb : MDifferentiableAt model (𝓡 3) (branch u) (proj u) :=
    contMDiffAt_branch.mdifferentiableAt (by simp)
  have e : (mfderiv model (𝓡 3) (branch u) (proj u)).comp (mfderiv (𝓡 3) model proj u) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) u) := by
    rw [← mfderiv_comp u hb (mdifferentiableAt_proj hu)]
    exact ((show branch u ∘ proj =ᶠ[𝓝 u] id from eventually_branch_proj hu).mfderiv_eq).trans
      mfderiv_id
  have hinj : Function.Injective (mfderiv (𝓡 3) model proj u) :=
    Function.LeftInverse.injective (g := mfderiv model (𝓡 3) (branch u) (proj u))
      fun w => congrArg (fun f : TangentSpace (𝓡 3) u →L[ℝ] TangentSpace (𝓡 3) u => f w) e
  let f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡 3) model proj u).toLinearMap
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := f)).1 hinj⟩

/-- The differential of the covering map as a linear equivalence. -/
noncomputable def projTangent (u : EuclideanSpace ℝ (Fin 3)) (hu : u ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace model (proj u) :=
  LinearEquiv.ofBijective (mfderiv (𝓡 3) model proj u).toLinearMap (bijective_mfderiv_proj hu)

/-- The differential of the covering map commutes with the dilations. -/
theorem mfderiv_proj_smul {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) (m : ℤ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) model proj (((64 : ℝ) ^ m) • u) (((64 : ℝ) ^ m) • w) =
      (mfderiv (𝓡 3) model proj u w : EuclideanSpace ℝ (Fin 3)) := by
  have hu' : ((64 : ℝ) ^ m) • u ≠ 0 := smul_ne_zero (zpow_ne_zero m (by norm_num)) hu
  have hd : HasMFDerivAt (𝓡 3) (𝓡 3) (fun v : EuclideanSpace ℝ (Fin 3) => ((64 : ℝ) ^ m) • v) u
      (((64 : ℝ) ^ m) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
    (((64 : ℝ) ^ m) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.hasMFDerivAt
  have h1 : mfderiv (𝓡 3) model (proj ∘ fun v => ((64 : ℝ) ^ m) • v) u =
      mfderiv (𝓡 3) model proj u := by
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hu] with v hv
    exact proj_zpow_smul hv m
  rw [← h1, mfderiv_comp u (mdifferentiableAt_proj hu') hd.mdifferentiableAt, hd.mfderiv]
  rfl

/-- The image of a neighbourhood under the covering map is a neighbourhood. -/
theorem image_mem_nhds {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : U ∈ 𝓝 u) : proj '' U ∈ 𝓝 (proj u) := by
  have h0 : branch u (proj u) = u := (eventually_branch_proj hu).self_of_nhds
  have hc : ContinuousAt (branch u) (proj u) := contMDiffAt_branch.continuousAt
  filter_upwards [hc.preimage_mem_nhds (by rw [h0]; exact hU)] with p hp
  exact ⟨_, hp, proj_branch hu p⟩

/-- The orientation of the tangent space at a point: the image of the standard one under the
differential of the covering map at the section. -/
noncomputable def orientationAt (p : Space) :
    _root_.Orientation ℝ (TangentSpace model p) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
  _root_.Orientation.map _ (projTangent (lift p) (lift_ne_zero p))
    ((Manifold.Orientation.euclidean 3).toFun 0)

/-- At every non-zero vector the differential of the covering map carries the standard
orientation to the orientation of the image. -/
theorem map_projTangent {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    _root_.Orientation.map _ (projTangent u hu) ((Manifold.Orientation.euclidean 3).toFun 0) =
      orientationAt (proj u) := by
  obtain ⟨m, hm⟩ := (proj_eq_proj_iff (lift_ne_zero (proj u)) hu).1 (proj_lift (proj u))
  set s : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.smulOfNeZero ℝ _ ((64 : ℝ) ^ m) (zpow_ne_zero m (by norm_num))
  have hs : _root_.Orientation.map _ s ((Manifold.Orientation.euclidean 3).toFun 0) =
      (Manifold.Orientation.euclidean 3).toFun 0 := by
    refine (_root_.Orientation.map_eq_iff_det_pos _ s (by simp)).2 ?_
    have : (s : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        ((64 : ℝ) ^ m) • LinearMap.id := by
      ext v
      simp [s]
    rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  have e : ∀ v, projTangent u hu (s v) =
      (projTangent (lift (proj u)) (lift_ne_zero _) v : EuclideanSpace ℝ (Fin 3)) := by
    intro v
    have := mfderiv_proj_smul (lift_ne_zero (proj u)) m v
    rw [← hm] at this
    exact this
  have e' : s.trans (projTangent u hu) = projTangent (lift (proj u)) (lift_ne_zero _) :=
    LinearEquiv.ext e
  unfold orientationAt
  conv_lhs => rw [← hs]
  rw [← e']
  exact (Manifold.Orientation.map_trans_apply _ _ _).symm

/-- The orientation of the product of the 2-sphere and the circle for which the covering map
preserves orientation. -/
noncomputable def orientation : Manifold.Orientation model Space where
  toFun := orientationAt
  locally_const p := by
    have h := Manifold.Orientation.eventually_map_tangentCoordChange_of_congr
      (Manifold.Orientation.euclidean 3)
      ((contMDiffAt_proj (lift_ne_zero p)).of_le (by simp))
      (fun U hU => image_mem_nhds (lift_ne_zero p) hU) orientationAt ?_
    · rwa [proj_lift] at h
    · filter_upwards [isOpen_compl_singleton.mem_nhds (lift_ne_zero p)] with u hu
      exact ⟨projTangent u hu, fun v => rfl, map_projTangent hu⟩

/-- The covering map preserves orientation at every non-zero vector. -/
theorem preservesAt_proj {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    (Manifold.Orientation.euclidean 3).PreservesAt orientation proj u :=
  ⟨projTangent u hu, fun v => rfl, by
    refine Eq.trans ?_ (map_projTangent hu)
    exact Manifold.Orientation.reindex_finCongr_self _ _⟩

end Kuperberg.SphereCircle
