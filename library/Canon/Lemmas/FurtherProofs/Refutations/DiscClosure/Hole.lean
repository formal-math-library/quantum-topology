/-
A surface with a function that is zero outside of a disc.
-/
import Canon.Lemmas.CassonGordon.Filling.Direction
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Surface.PlanarPoint
import Canon.Lemmas.Surface.StandardSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Surfaces with a hole

A smooth function on a surface is zero outside of a disc, and in the disc it increases towards the
centre.  Its sublevel sets are the surface with a disc removed.

## Main definitions

* `FurtherProofs.DiscClosure.Hole`: such a function, with polar coordinates of the disc.

## Main results

* `FurtherProofs.DiscClosure.nonempty_hole`: closed surfaces have one.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Topology Pointwise

noncomputable section

namespace FurtherProofs.DiscClosure

/-- A smooth function on a closed surface of genus `g` that is positive in a disc only, with the
values from `0` to `8` as one of two coordinates of an annulus, the other one an angle. -/
structure Hole (g : ℕ) (A : Type) [TopologicalSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A] where
  /-- The function. -/
  depth : A → ℝ
  /-- The point of the annulus with the given angle and value. -/
  point : Circle × ℝ → A
  /-- The angle of a point of the annulus. -/
  angle : A → Circle
  contMDiff_depth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ depth
  depth_nonneg : ∀ x, 0 ≤ depth x
  contMDiffOn_point : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ point {p | p.2 ∈ Ioo 0 8}
  contMDiffOn_angle : ContMDiffOn (𝓡 2) (𝓡 1) ∞ angle {x | depth x ∈ Ioo 0 8}
  depth_point : ∀ z, ∀ u ∈ Ioo (0 : ℝ) 8, depth (point (z, u)) = u
  angle_point : ∀ z, ∀ u ∈ Ioo (0 : ℝ) 8, angle (point (z, u)) = z
  point_angle : ∀ x, depth x ∈ Ioo (0 : ℝ) 8 → point (angle x, depth x) = x
  isOfType : ∀ u ∈ Ioo (0 : ℝ) 8, Surface.IsOfType {x | depth x ≤ u} g 1 0
  exists_disc : ∀ u ∈ Ioo (0 : ℝ) 8, ∃ D : EuclideanSpace ℝ (Fin 2) → A, IsOpenEmbedding D ∧
    {x | depth x ≤ u} = (D '' ball 0 1)ᶜ

namespace Hole

variable {g : ℕ} {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
  {h : Hole g A}

open Classical in
variable (h) in
/-- The retraction to the surface with a hole `f ≤ 1`. -/
def push (x : A) : A := if h.depth x ≤ 1 then x else h.point (h.angle x, 1)

/-- The retraction goes to the surface with a hole. -/
theorem depth_push_le (x : A) : h.depth (h.push x) ≤ 1 := by
  rw [push]
  split_ifs with h1
  · exact h1
  · exact (h.depth_point _ _ (by norm_num)).le

/-- The retraction fixes the surface with a hole. -/
theorem push_of_le {x : A} (hx : h.depth x ≤ 1) : h.push x = x := if_pos hx

/-- The retraction is continuous off the points with the value `8` or more. -/
theorem continuousOn_push : ContinuousOn h.push {x | h.depth x < 8} := by
  classical
  have h1 : ContinuousOn h.depth {x | h.depth x < 8} := h.contMDiff_depth.continuous.continuousOn
  rw [continuousOn_iff_continuous_domRestrict] at h1 ⊢
  refine continuous_if_le h1 continuous_const continuous_subtype_val.continuousOn ?_ fun x hx => ?_
  · exact h.contMDiffOn_point.continuousOn.comp ((h.contMDiffOn_angle.continuousOn.comp
      continuous_subtype_val.continuousOn fun x hx => ⟨one_pos.trans_le hx, x.2⟩).prodMk
        continuousOn_const) fun x _ => by norm_num
  · have h2 : h.depth x = 1 := hx
    have h3 := h.point_angle x (by norm_num [h2])
    rw [h2] at h3
    exact h3.symm

/-- The points with the greatest value are on the boundary. -/
theorem not_isPlanarAt {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 8) {x : A} (hx : h.depth x = v) :
    ¬ Surface.IsPlanarAt (⟨x, hx.le⟩ : {x | h.depth x ≤ v}) := by
  refine Surface.not_isPlanarAt_of_mem_closure_compl _
    ⟨chartAt (EuclideanSpace ℝ (Fin 2)) x, mem_chart_source _ x⟩ ?_
  have h1 : Tendsto (fun u : ℝ => h.point (h.angle x, u)) (𝓝[>] v) (𝓝 x) := by
    have h2 : ContinuousAt (fun u : ℝ => h.point (h.angle x, u)) v :=
      (h.contMDiffOn_point.continuousOn.continuousAt ((isOpen_Ioo.preimage continuous_snd).mem_nhds
        hv)).comp (continuousAt_const.prodMk continuousAt_id)
    have h3 : h.point (h.angle x, v) = x := hx ▸ h.point_angle x (hx ▸ hv)
    have h4 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi v))
    rwa [h3] at h4
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT hv.2] with u hu h4
  rw [mem_ofPred, h.depth_point _ _ ⟨hv.1.trans hu.1, hu.2⟩] at h4
  exact hu.1.not_ge h4

end Hole

/-! ### The profile -/

/-- The value at the square `q` of the distance from the centre. -/
def profile (q : ℝ) : ℝ := 8 * Real.exp 2 * expNegInvGlue (1 - q)

/-- The distance from the centre with the value `u`. -/
def radius (u : ℝ) : ℝ := √(1 - (2 + Real.log 8 - Real.log u)⁻¹)

/-- The profile is zero off the unit disc. -/
theorem profile_of_one_le {q : ℝ} (h : 1 ≤ q) : profile q = 0 := by
  rw [profile, expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]

/-- The profile in the unit disc. -/
theorem profile_of_lt {q : ℝ} (h : q < 1) :
    profile q = Real.exp (2 + Real.log 8 - (1 - q)⁻¹) := by
  rw [profile, expNegInvGlue, if_neg (by linarith), Real.exp_sub, Real.exp_add,
    Real.exp_log (by norm_num), Real.exp_neg]
  ring

variable {u : ℝ}

/-- The logarithm that gives the distance is greater than `2`. -/
theorem two_lt_of_mem (hu : u ∈ Ioo (0 : ℝ) 8) : 2 < 2 + Real.log 8 - Real.log u := by
  have := Real.log_lt_log hu.1 hu.2
  linarith

/-- The square of the distance with a given value. -/
theorem radius_sq (hu : u ∈ Ioo (0 : ℝ) 8) :
    radius u ^ 2 = 1 - (2 + Real.log 8 - Real.log u)⁻¹ := by
  refine Real.sq_sqrt (sub_nonneg.2 (inv_le_one_of_one_le₀ ?_))
  linarith [two_lt_of_mem hu]

/-- The value at the distance `radius u` is `u`. -/
theorem profile_radius (hu : u ∈ Ioo (0 : ℝ) 8) : profile (radius u ^ 2) = u := by
  have h := two_lt_of_mem hu
  rw [radius_sq hu, profile_of_lt (sub_lt_self _ (by positivity)), sub_sub_cancel, inv_inv,
    sub_sub_cancel, Real.exp_log hu.1]

/-- The distance lies between `0` and `1`. -/
theorem radius_mem (hu : u ∈ Ioo (0 : ℝ) 8) : radius u ∈ Ioo (0 : ℝ) 1 := by
  have h := two_lt_of_mem hu
  have h1 : (2 + Real.log 8 - Real.log u)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h0 : 0 < radius u := Real.sqrt_pos.2 (by linarith)
  refine ⟨h0, ?_⟩
  have h2 : radius u ^ 2 < 1 := by
    rw [radius_sq hu]
    exact sub_lt_self _ (by positivity)
  nlinarith

/-- The distance depends smoothly on the value. -/
theorem contDiffAt_radius (hu : u ∈ Ioo (0 : ℝ) 8) : ContDiffAt ℝ ∞ radius u := by
  have h := two_lt_of_mem hu
  refine ContDiffAt.sqrt (contDiffAt_const.sub (ContDiffAt.inv ?_ (by linarith))) ?_
  · exact contDiffAt_const.sub (Real.contDiffAt_log.2 hu.1.ne')
  · have h1 : (2 + Real.log 8 - Real.log u)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact (sub_pos.2 h1).ne'

/-- The distance is determined by the value. -/
theorem radius_profile {r : ℝ} (hr : 0 ≤ r) (h : profile (r ^ 2) ∈ Ioo (0 : ℝ) 8) :
    radius (profile (r ^ 2)) = r := by
  have h1 : r ^ 2 < 1 := by
    by_contra! h1
    exact h.1.ne' (profile_of_one_le h1)
  rw [radius, profile_of_lt h1, Real.log_exp, sub_sub_cancel, inv_inv, sub_sub_cancel,
    Real.sqrt_sq hr]

/-- The profile is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

/-! ### The function of a disc -/

section Disc

variable {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]

/-- Every point of a surface lies in a chart that is defined on the whole plane. -/
theorem exists_planeChart [IsManifold (𝓡 2) ∞ A] (x : A) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ℂ A ∞, Φ.source = univ ∧ Φ 0 = x := by
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) x
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.1
    (c.open_target.mem_nhds (mem_chart_target (EuclideanSpace ℝ (Fin 2)) x))
  let b := OpenPartialHomeomorph.univBall (c x) r
  let ι := Complex.orthonormalBasisOneI.repr
  have hb : b.target = ball (c x) r := OpenPartialHomeomorph.univBall_target _ hr
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hmem (z : ℂ) : b (ι z) ∈ c.target := hsub (hb ▸ b.map_source (hbs ▸ mem_univ _))
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ℂ A ∞ :=
    { toFun := fun z => c.symm (b (ι z))
      invFun := fun y => ι.symm (b.symm (c y))
      source := univ
      target := c.source ∩ c ⁻¹' ball (c x) r
      map_source' := fun z _ => by
        refine ⟨c.map_target (hmem z), ?_⟩
        rw [mem_preimage, c.right_inv (hmem z), ← hb]
        exact b.map_source (hbs ▸ mem_univ _)
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun z _ => by
        rw [c.right_inv (hmem z), b.left_inv (hbs ▸ mem_univ _), ι.symm_apply_apply]
      right_inv' := fun y hy => by
        rw [ι.apply_symm_apply, b.right_inv (hb ▸ hy.2), c.left_inv hy.1]
      open_source := isOpen_univ
      open_target := c.isOpen_inter_preimage isOpen_ball
      contMDiffOn_toFun := (contMDiffOn_chart_symm (x := x)).comp
        (OpenPartialHomeomorph.contDiff_univBall.comp
          ι.toContinuousLinearEquiv.contDiff).contMDiff.contMDiffOn fun z _ => hmem z
      contMDiffOn_invFun := ι.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
        (OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn.comp
          ((contMDiffOn_chart (x := x)).mono inter_subset_left) fun y hy => hy.2) }
  refine ⟨Φ, rfl, ?_⟩
  change c.symm (b (ι 0)) = x
  rw [map_zero, OpenPartialHomeomorph.univBall_apply_zero]
  exact c.left_inv (mem_chart_source _ x)

variable (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ℂ A ∞)

open Classical in
/-- The function that is `profile` of the square of the distance from the centre in a chart. -/
def discDepth (x : A) : ℝ :=
  if x ∈ Φ.target then profile (‖Φ.symm x‖ ^ 2) else 0

variable {Φ}

/-- The function in the chart. -/
theorem discDepth_apply (hΦ : Φ.source = univ) (w : ℂ) : discDepth Φ (Φ w) = profile (‖w‖ ^ 2) := by
  have h : w ∈ Φ.source := hΦ ▸ mem_univ w
  rw [discDepth, if_pos (Φ.map_source h)]
  exact congrArg (fun w => profile (‖w‖ ^ 2)) (Φ.left_inv h)

/-- The function is zero off the unit disc of the chart. -/
theorem discDepth_of_notMem {x : A} (h : x ∉ Φ '' closedBall 0 1) : discDepth Φ x = 0 := by
  rw [discDepth]
  split_ifs with hx
  · refine profile_of_one_le (one_le_pow₀ (le_of_not_ge fun h1 => h ⟨Φ.symm x, ?_, ?_⟩))
    exacts [mem_closedBall_zero_iff.2 h1, Φ.right_inv hx]
  · rfl

/-- The function is positive only in the domain of the chart. -/
theorem exists_eq_of_discDepth_pos {x : A} (h : 0 < discDepth Φ x) :
    x ∈ Φ.target ∧ 0 < profile (‖Φ.symm x‖ ^ 2) := by
  rw [discDepth] at h
  split_ifs at h with hx
  exacts [⟨hx, h⟩, absurd h (lt_irrefl _)]

/-- The function of a disc is smooth. -/
theorem contMDiff_discDepth [T2Space A] (hΦ : Φ.source = univ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (discDepth Φ) := by
  intro x
  by_cases hx : x ∈ Φ '' closedBall 0 1
  · have hx' : x ∈ Φ.target := by
      obtain ⟨w, -, rfl⟩ := hx
      exact Φ.map_source (hΦ ▸ mem_univ w)
    have h1 := Φ.open_target.mem_nhds hx'
    refine ((contDiff_profile.comp (contDiff_norm_sq ℝ)).contMDiff.contMDiffAt.comp x
      (Φ.contMDiffOn_invFun.contMDiffAt h1)).congr_of_eventuallyEq ?_
    filter_upwards [h1] with y hy
    exact if_pos hy
  · have hc : IsClosed (Φ '' closedBall 0 1) := ((isCompact_closedBall 0 1).image_of_continuousOn
      (Φ.contMDiffOn_toFun.continuousOn.mono (hΦ ▸ subset_univ _))).isClosed
    refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
    exact discDepth_of_notMem hy

/-- The sublevel sets are the complements of round discs of the chart. -/
theorem setOf_discDepth_le (hΦ : Φ.source = univ) (hu : u ∈ Ioo (0 : ℝ) 8) :
    {x | discDepth Φ x ≤ u} = (Φ '' ball 0 (radius u))ᶜ := by
  ext x
  rw [mem_ofPred, mem_compl_iff, ← not_lt, not_iff_not]
  have hlt {r : ℝ} (hr : 0 ≤ r) : u < profile (r ^ 2) ↔ r < radius u := by
    have h1 := radius_mem hu
    have hm {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
        profile (b ^ 2) < profile (a ^ 2) := by
      have h2 : a ^ 2 < b ^ 2 := by gcongr
      have h3 : b ^ 2 < 1 := by nlinarith
      rw [profile_of_lt h3, profile_of_lt (h2.trans h3)]
      gcongr
    have h2 := profile_radius hu
    refine ⟨fun h => ?_, fun h => h2.symm.trans_lt (hm hr h h1.2)⟩
    by_contra! h3
    rcases h3.eq_or_lt with h3 | h3
    · exact h.ne' (h3 ▸ h2)
    · rcases lt_or_ge r 1 with h4 | h4
      · linarith [hm h1.1.le h3 h4]
      · linarith [profile_of_one_le (one_le_pow₀ h4 : 1 ≤ r ^ 2), hu.1]
  constructor
  · intro h
    obtain ⟨hx, -⟩ := exists_eq_of_discDepth_pos (hu.1.trans h)
    rw [discDepth, if_pos hx, hlt (norm_nonneg _)] at h
    exact ⟨_, mem_ball_zero_iff.2 h, Φ.right_inv hx⟩
  · rintro ⟨w, hw, rfl⟩
    rw [discDepth_apply hΦ, hlt (norm_nonneg _)]
    exact mem_ball_zero_iff.1 hw

end Disc

/-- The complement of a sublevel set is a disc. -/
theorem exists_disc_eq_setOf_discDepth_le {A : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A] {Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ℂ A ∞}
    (hΦ : Φ.source = univ) (hu : u ∈ Ioo (0 : ℝ) 8) :
    ∃ D : EuclideanSpace ℝ (Fin 2) → A, IsOpenEmbedding D ∧
      {x | discDepth Φ x ≤ u} = (D '' ball 0 1)ᶜ := by
  have hr := (radius_mem hu).1
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.trans
    (Homeomorph.smulOfNeZero (radius u) hr.ne')
  have h2 : e '' ball 0 1 = ball 0 (radius u) := by
    refine (image_comp (radius u • ·) Complex.orthonormalBasisOneI.repr.symm _).trans ?_
    rw [LinearIsometryEquiv.image_ball, map_zero, image_smul, _root_.smul_ball hr.ne', smul_zero,
      Real.norm_of_nonneg hr.le, mul_one]
  refine ⟨Φ ∘ e, (Φ.toOpenPartialHomeomorph.isOpenEmbedding hΦ).comp e.isOpenEmbedding, ?_⟩
  rw [setOf_discDepth_le hΦ hu, image_comp, h2]

/-- The hole of a chart that is defined on the whole plane. -/
def holeOfChart {g : ℕ} (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ℂ (Surface.standard g) ∞)
    (hΦ : Φ.source = univ) : Hole g (Surface.standard g) where
  depth := discDepth Φ
  point p := Φ (radius p.2 • (p.1 : ℂ))
  angle x := Complex.circleArg (Φ.symm x)
  contMDiff_depth := contMDiff_discDepth hΦ
  depth_nonneg x := by
    rw [discDepth]
    split_ifs
    · exact mul_nonneg (by positivity) (expNegInvGlue.nonneg _)
    · rfl
  contMDiffOn_point := by
    refine Φ.contMDiffOn_toFun.comp (t := Φ.source) (fun p hp => ?_) fun p _ => hΦ ▸ mem_univ _
    have h1 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : Circle × ℝ => radius p.2) p :=
      (contDiffAt_radius hp).contMDiffAt.comp p contMDiffAt_snd
    exact (h1.smul (Manifold.contMDiff_circle_coe.contMDiffAt.comp p
      contMDiffAt_fst)).contMDiffWithinAt
  contMDiffOn_angle x hx := by
    obtain ⟨h, h1⟩ := exists_eq_of_discDepth_pos hx.1
    refine ((Complex.contMDiffAt_circleArg fun h0 => ?_).comp x (Φ.contMDiffOn_invFun.contMDiffAt
      (Φ.open_target.mem_nhds h))).contMDiffWithinAt
    have h2 : discDepth Φ x = profile (‖Φ.symm x‖ ^ 2) := if_pos h
    have h3 : Φ.symm x = 0 := h0
    rw [mem_ofPred, h2] at hx
    have h4 := (radius_mem hx).1.ne'
    rw [radius_profile (norm_nonneg _) hx, h3, norm_zero] at h4
    exact h4 rfl
  depth_point z u hu := by
    rw [discDepth_apply hΦ, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (radius_mem hu).1.le, profile_radius hu]
  angle_point z u hu := by
    have h : Φ.symm (Φ (radius u • (z : ℂ))) = radius u * z :=
      (Φ.left_inv (hΦ ▸ mem_univ _)).trans Complex.real_smul
    exact (congrArg Complex.circleArg h).trans
      (Complex.circleArg_ofReal_mul_coe (radius_mem hu).1 z)
  point_angle x hx := by
    obtain ⟨h, h1⟩ := exists_eq_of_discDepth_pos hx.1
    have h2 : discDepth Φ x = profile (‖Φ.symm x‖ ^ 2) := if_pos h
    rw [h2] at hx ⊢
    simp only [radius_profile (norm_nonneg _) hx, Complex.real_smul, Complex.norm_mul_circleArg]
    exact Φ.right_inv h
  isOfType u hu := by
    obtain ⟨D, hD, h⟩ := exists_disc_eq_setOf_discDepth_le hΦ hu
    refine ⟨fun _ => D, ∅, fun _ => hD, fun i j h => absurd (Subsingleton.elim i j) h,
      fun _ => by simp, rfl, ⟨Homeomorph.setCongr ?_⟩⟩
    rw [h, iUnion_const, Finset.coe_empty, union_empty]
  exists_disc u hu := exists_disc_eq_setOf_discDepth_le hΦ hu

/-- The standard closed surface of genus `g` has a hole. -/
theorem nonempty_hole (g : ℕ) : Nonempty (Hole g (Surface.standard g)) := by
  obtain ⟨x⟩ := Surface.nonempty_standard g
  obtain ⟨Φ, hΦ, -⟩ := exists_planeChart x
  exact ⟨holeOfChart Φ hΦ⟩

end FurtherProofs.DiscClosure

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
