/-
The round circle with a hemisphere for state surface, an exterior, and the exterior cut along it.
-/
import Canon.Knot.AdaptedExterior
import Canon.Knot.Standard
import Canon.Knot.StateSurface
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.TubeOpenEmbedding
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Corner
import Canon.Manifold3.CutAlongSurface
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The state surface of the round circle, cut open

The round circle of the plane has the lower unit hemisphere for all-`A` state surface. In the
sphere the circle is `x₂ = x₃ = 0`, the hemisphere is `x₃ = 0 ≥ x₂`, and the solid torus
`1/2 ≤ x₂² + x₃²` is an exterior adapted to it. Cut along the hemisphere it is the cylinder
`D² × [0, 1]`, the second coordinate being the angle in the `(x₂, x₃)`-plane.

## Main results

* `Knot.RoundCircleCut.isAllAStateSurface_bowl`
* `Knot.RoundCircleCut.isExteriorAdaptedTo_exterior`
* `Knot.RoundCircleCut.isCutAlongSurface_cutMap`
* `Knot.RoundCircleCut.connectedComponentIn_below`: the two regions below the plane.
-/

open scoped Manifold Real
open Metric Set Topology

noncomputable section

namespace Knot.RoundCircleCut

/-- The 3-sphere. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The cylinder `D² × [0, 1]`. -/
abbrev Cylinder : Type := closedBall (0 : ℂ) 1 × unitInterval

/-- The lower unit hemisphere of space. -/
def bowl : Set (EuclideanSpace ℝ (Fin 3)) := {q | ‖q‖ = 1 ∧ q 2 ≤ 0}

/-- The lower hemisphere over the unit disc. -/
def bowlMap (z : closedBall (0 : ℂ) 1) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(z : ℂ).re, (z : ℂ).im, -√(1 - ‖(z : ℂ)‖ ^ 2)]

theorem norm_bowlMap (z : closedBall (0 : ℂ) 1) : ‖bowlMap z‖ = 1 := by
  have h1 := mem_closedBall_zero_iff.1 z.2
  have h2 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = ‖(z : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h3 := Real.sq_sqrt (show 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 by nlinarith [norm_nonneg (z : ℂ)])
  have h := norm_sq_eq_sum_three (bowlMap z)
  simp [bowlMap] at h
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [show ‖bowlMap z‖ ^ 2 = (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 + √(1 - ‖(z : ℂ)‖ ^ 2) ^ 2 from h,
    h2, h3]
  ring

theorem range_bowlMap : range bowlMap = bowl := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨norm_bowlMap z, by simp [bowlMap]⟩
  · rintro ⟨hq, h2⟩
    have hsum := norm_sq_eq_sum_three q
    rw [hq] at hsum
    have hz : ‖(⟨q 0, q 1⟩ : ℂ)‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]; ring
    refine ⟨⟨⟨q 0, q 1⟩, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
    · nlinarith [norm_nonneg (⟨q 0, q 1⟩ : ℂ)]
    · ext i
      fin_cases i <;> simp [bowlMap]
      rw [hz, show 1 - (q 0 ^ 2 + q 1 ^ 2) = (-(q 2)) ^ 2 by linarith, Real.sqrt_sq (by linarith),
        neg_neg]

/-- The hemisphere is a state surface of the round circle. -/
theorem isAllAStateSurface_bowl :
    Diagram.Example.roundPlane.IsAllAStateSurface Knot.unknot bowl := by
  have : IsEmpty Diagram.Example.roundPlane.crossings :=
    isEmpty_coe_sort.2 Diagram.Example.roundPlane_crossings
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨⟨fun i t => ?_, fun i j s t h hne => ?_⟩, fun x => isEmptyElim x, fun x => isEmptyElim x,
    fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x, ?_, 1, fun _ => bowlMap,
    fun _ => ?_, fun _ => ?_, fun j k h => absurd (Subsingleton.elim j k) h, fun _ z => ?_, ?_,
    fun _ x => isEmptyElim x, ?_⟩
  · ext k
    fin_cases k
    · show Real.cos t = Diagram.vertProj (unknotCurve t) 0
      simp [Diagram.vertProj, unknotCurve]
    · show Real.sin t = Diagram.vertProj (unknotCurve t) 1
      simp [Diagram.vertProj, unknotCurve]
  · exact absurd ⟨Subsingleton.elim i j, Diagram.roundCurve_injective h⟩ hne
  · intro p hp _
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    rw [Subsingleton.elim i 0, show Knot.unknot 0 t = unknotCurve t from rfl]
    simp [unknotCurve]
  · refine (Continuous.isClosedEmbedding ?_ fun z w h => Subtype.ext (Complex.ext
      (congrFun (congrArg WithLp.ofLp h) 0) (congrFun (congrArg WithLp.ofLp h) 1))).isEmbedding
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop
  · let T : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun w => !₂[w.1.re, w.1.im, -√(1 - ‖w.1‖ ^ 2) + w.2]
        invFun := fun p => ((p 0 : ℝ) + (p 1 : ℝ) * Complex.I,
          p 2 + √(1 - ‖((p 0 : ℝ) : ℂ) + (p 1 : ℝ) * Complex.I‖ ^ 2))
        left_inv := fun w => by
          refine Prod.ext ?_ ?_ <;> simp [Complex.re_add_im]
        right_inv := fun p => by ext i; fin_cases i <;> simp
        continuous_toFun := by
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
          fin_cases i <;> simp <;> fun_prop
        continuous_invFun := by fun_prop }
    exact ⟨T, T.isOpenEmbedding, fun z => by ext i; fin_cases i <;> simp [T, bowlMap]⟩
  · have h1 := mem_closedBall_zero_iff.1 z.2
    have h0 : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
    refine ⟨show -√_ ≤ (0 : ℝ) from neg_nonpos.2 (Real.sqrt_nonneg _), ?_⟩
    show -√_ = (0 : ℝ) ↔ _
    rw [neg_eq_zero, Real.sqrt_eq_zero h0, sub_eq_zero, eq_comm,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  · simp only [iUnion_of_empty (ι := Diagram.Example.roundPlane.crossings), iUnion_const,
      sdiff_empty, union_empty]
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h0 : (z : ℂ) ≠ 0 := fun h0 => by simp [h0] at hz
      refine ⟨!₂[(z : ℂ).re, (z : ℂ).im], mem_iUnion.2 ⟨0, Complex.arg z, ?_⟩, ?_⟩
      · rw [Diagram.Example.roundPlane_apply]
        ext k
        fin_cases k <;>
          simp [Diagram.roundCurve, Complex.cos_arg h0, Complex.sin_arg,
            show ‖(z : ℂ)‖ = 1 from hz]
      · ext k
        fin_cases k <;>
          simp [Diagram.PlaneDiagram.lift, bowlMap, show ‖(z : ℂ)‖ = 1 from hz]
    · rintro ⟨_, hq, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      have hn : ‖(⟨Real.cos t, Real.sin t⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]
      refine ⟨⟨⟨Real.cos t, Real.sin t⟩, mem_closedBall_zero_iff.2 hn.le⟩, hn, ?_⟩
      ext k
      fin_cases k <;>
        simp [Diagram.PlaneDiagram.lift, bowlMap, hn, Diagram.Example.roundPlane_apply,
          Diagram.roundCurve]
  · rw [iUnion_const, iUnion_of_empty, union_empty, range_bowlMap]

theorem stereoInv_image_below :
    stereoInv '' {q | q 2 < 0} = {x : S3 | x.1 2 < 0} := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    show (stereoInv q : EuclideanSpace ℝ (Fin 4)) 2 < 0
    rw [stereoInv_apply]
    simp only [Matrix.cons_val]
    exact div_neg_of_neg_of_pos (by have : q 2 < 0 := hq; linarith) (by positivity)
  · intro hx
    have hx3 : x.1 3 ≠ 1 := by
      intro h
      have := norm_sq_eq_sum_four x.1
      rw [mem_sphere_zero_iff_norm.1 x.2, h] at this
      have h2 : x.1 2 < 0 := hx
      nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), mul_pos_of_neg_of_neg h2 h2]
    obtain ⟨q, rfl⟩ := (range_stereoInv ▸ hx3 : x ∈ range stereoInv)
    refine ⟨q, ?_, rfl⟩
    have h : (stereoInv q : EuclideanSpace ℝ (Fin 4)) 2 < 0 := hx
    rw [stereoInv_apply] at h
    simp only [Matrix.cons_val] at h
    show q 2 < 0
    by_contra hq
    exact absurd h (not_lt.2 (div_nonneg (by linarith [not_lt.1 hq]) (by positivity)))

theorem stereoInv_image_bowl :
    stereoInv '' bowl = {x : S3 | x.1 3 = 0 ∧ x.1 2 ≤ 0} := by
  ext x
  constructor
  · rintro ⟨q, ⟨hq, h2⟩, rfl⟩
    show (stereoInv q : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧ _
    rw [stereoInv_of_norm_eq_one hq]
    exact ⟨by simp, by simpa using h2⟩
  · rintro ⟨h3, h2⟩
    have hx3 : x.1 3 ≠ 1 := by rw [h3]; exact zero_ne_one
    obtain ⟨q, rfl⟩ := (range_stereoInv ▸ hx3 : x ∈ range stereoInv)
    rw [stereoInv_apply] at h3
    simp only [Matrix.cons_val] at h3
    have hp : (0 : ℝ) < ‖q‖ ^ 2 + 1 := by positivity
    rw [div_eq_zero_iff, or_iff_left hp.ne', sub_eq_zero,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h3
    refine ⟨q, ⟨h3, ?_⟩, rfl⟩
    rw [stereoInv_of_norm_eq_one h3] at h2
    simpa using h2

theorem range_toSphere_unknot (i : Fin 1) :
    range (Knot.unknot.toSphere i) = SphereTube.greatCircle.carrier := by
  have h : ∀ t, Knot.unknot.toSphere i t = SphereTube.greatCircle 0 t := by
    intro t
    refine Subtype.ext ?_
    rw [Link.toSphere_apply, SphereTube.coe_greatCircle, Subsingleton.elim i 0,
      show Knot.unknot 0 t = unknotCurve t from rfl]
    have hn : ‖unknotCurve t‖ = 1 := by
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [norm_sq_eq_sum_three]
      simp [unknotCurve]
    rw [stereoInv_of_norm_eq_one hn]
    simp [unknotCurve]
  rw [show range (Knot.unknot.toSphere i) = range (SphereTube.greatCircle 0) from
    congrArg range (funext h)]
  exact ((iUnion_congr fun j => by rw [Subsingleton.elim j 0]).trans
    (iUnion_const (ι := Fin 1) _)).symm

/-- The solid torus about the axis circle of the round circle. -/
def exterior : Set S3 := {x | 1 ≤ 2 * (x.1 2 ^ 2 + x.1 3 ^ 2)}

/-- The exterior is the one of the standard tube. -/
theorem tube_exterior : (SphereTube.tube 0).exterior = exterior := by
  have hu := Tube.image_apply_arg_unitTube (SphereTube.tube 0)
  ext x
  rw [Tube.exterior, mem_compl_iff, ← hu]
  have hx := norm_sq_eq_sum_four x.1
  rw [mem_sphere_zero_iff_norm.1 x.2] at hx
  have key : ∀ p : ℝ × ℂ, SphereTube.tubeFun 0 p 2 ^ 2 + SphereTube.tubeFun 0 p 3 ^ 2 =
      ‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2) := by
    intro p
    rw [SphereTube.tubeFun_apply_two, SphereTube.tubeFun_apply_three, mul_pow, mul_pow, ← mul_add,
      SphereTube.twist_re_sq_add_im_sq, inv_pow, SphereTube.rho_sq, inv_mul_eq_div]
  constructor
  · intro h
    by_contra hlt
    have hlt : 2 * (x.1 2 ^ 2 + x.1 3 ^ 2) < 1 := not_le.1 hlt
    have hz : SphereTube.zCoord x.1 ≠ 0 := by
      intro h0
      have e0 : x.1 0 = 0 := congrArg Complex.re h0
      have e1 : x.1 1 = 0 := congrArg Complex.im h0
      rw [e0, e1] at hx
      nlinarith
    have hzn : 0 < ‖SphereTube.zCoord x.1‖ := norm_pos_iff.2 hz
    have hz2 : ‖SphereTube.zCoord x.1‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := by
      rw [Complex.sq_norm, SphereTube.zCoord, Complex.normSq_mk]; ring
    set r := ‖SphereTube.zCoord x.1‖
    set w : ℂ := SphereTube.wCoord x.1 / (r : ℂ) with hw
    have hw2 : ‖w‖ ^ 2 = (x.1 2 ^ 2 + x.1 3 ^ 2) / r ^ 2 := by
      rw [hw, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzn, div_pow,
        Complex.sq_norm, SphereTube.wCoord, Complex.normSq_mk]
      ring
    have hw1 : ‖w‖ < 1 := by
      have : ‖w‖ ^ 2 < 1 := by rw [hw2, div_lt_one (by positivity)]; linarith
      nlinarith [norm_nonneg w]
    set t := Complex.arg (SphereTube.zCoord x.1)
    refine h ⟨(Circle.exp t, w), hw1, ?_⟩
    have htt : Complex.arg ((Circle.exp t : Circle) : ℂ) = t :=
      Circle.arg_exp (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
    show SphereTube.tube 0 0 (Complex.arg ((Circle.exp t : Circle) : ℂ), w) = x
    rw [htt]
    refine Subtype.ext ?_
    show SphereTube.tubeFun 0 (t, w) = x.1
    have hρ : SphereTube.rho (t, w) = r⁻¹ := by
      refine (sq_eq_sq₀ (SphereTube.rho_pos _).le (inv_pos.2 hzn).le).1 ?_
      rw [SphereTube.rho_sq, inv_pow, hw2]
      field_simp
      linarith
    ext i
    fin_cases i
    · simp [SphereTube.tubeFun_apply_zero, hρ, t, Complex.cos_arg hz]
      field_simp
      simp [r, SphereTube.zCoord]
    · simp [SphereTube.tubeFun_apply_one, hρ, t, Complex.sin_arg]
      field_simp
      simp [r, SphereTube.zCoord]
    · show SphereTube.tubeFun 0 (t, w) 2 = x.1 2
      rw [SphereTube.tubeFun_apply_two, hρ, inv_inv]
      simp [SphereTube.twist, hw, SphereTube.wCoord, Complex.div_ofReal_re]
      field_simp
    · show SphereTube.tubeFun 0 (t, w) 3 = x.1 3
      rw [SphereTube.tubeFun_apply_three, hρ, inv_inv]
      simp [SphereTube.twist, hw, SphereTube.wCoord, Complex.div_ofReal_im]
      field_simp
  · rintro hE ⟨⟨z, w⟩, hw, rfl⟩
    have hw : ‖w‖ < 1 := hw
    have hE : 1 ≤ 2 * (SphereTube.tubeFun 0 (Complex.arg (z : ℂ), w) 2 ^ 2 +
        SphereTube.tubeFun 0 (Complex.arg (z : ℂ), w) 3 ^ 2) := hE
    rw [key, ← mul_div_assoc, le_div_iff₀ (by positivity)] at hE
    nlinarith [norm_nonneg w]

/-- The solid torus is an exterior of the round circle adapted to the hemisphere. -/
theorem isExteriorAdaptedTo_exterior :
    Knot.unknot.toSphere.IsExteriorAdaptedTo (stereoInv '' bowl) exterior := by
  refine ⟨fun _ p => SphereTube.tube 0 0 (Complex.arg (p.1 : ℂ), p.2),
    fun _ => Tube.isOpenEmbedding_apply_arg _, fun i => ?_,
    fun i j h => absurd (Subsingleton.elim i j) h,
    fun _ => ⟨ContinuousMap.const _ (Circle.exp π), fun z w _ => ?_⟩, ?_⟩
  · rw [Tube.image_apply_arg_core, range_toSphere_unknot]
  · rw [stereoInv_image_bowl]
    have hr := SphereTube.rho_pos (Complex.arg (z : ℂ), w)
    show (SphereTube.tubeFun 0 (Complex.arg (z : ℂ), w) 3 = 0 ∧
      SphereTube.tubeFun 0 (Complex.arg (z : ℂ), w) 2 ≤ 0) ↔ _
    rw [SphereTube.tubeFun_apply_three, SphereTube.tubeFun_apply_two, mul_eq_zero,
      or_iff_right (inv_ne_zero hr.ne')]
    have e : SphereTube.twist 0 (Complex.arg (z : ℂ), w) = w := by simp [SphereTube.twist]
    rw [e, ContinuousMap.const_apply, Circle.coe_exp, Complex.exp_pi_mul_I, mul_neg_one]
    constructor
    · rintro ⟨hi, hre⟩
      have hre : w.re ≤ 0 := nonpos_of_mul_nonpos_right hre (inv_pos.2 hr)
      rw [← (Complex.abs_re_eq_norm).2 hi, abs_of_nonpos hre]
      refine Complex.ext ?_ ?_ <;> simp [hi]
    · intro h
      rw [h]
      exact ⟨by simp, mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (SphereTube.rho_pos _).le) (by simp)⟩
  · rw [iUnion_const, Tube.image_apply_arg_unitTube, ← tube_exterior]
    rfl

/-- The modulus in the `(x₂, x₃)`-plane over a point of the disc. -/
def radius (u : ℂ) : ℝ := √(1 - ‖u‖ ^ 2 / 2)

theorem radius_sq {u : closedBall (0 : ℂ) 1} :
    radius u ^ 2 = 1 - ‖(u : ℂ)‖ ^ 2 / 2 ∧ 0 < radius u := by
  have h := mem_closedBall_zero_iff.1 u.2
  have h0 : 0 < 1 - ‖(u : ℂ)‖ ^ 2 / 2 := by nlinarith [norm_nonneg (u : ℂ)]
  exact ⟨Real.sq_sqrt h0.le, Real.sqrt_pos.2 h0⟩

/-- The coordinates of the image of a point of the cylinder. -/
def coords (p : Cylinder) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(p.1 : ℂ).re / √2, (p.1 : ℂ).im / √2, -(radius p.1 * Real.cos (2 * π * p.2)),
    -(radius p.1 * Real.sin (2 * π * p.2))]

theorem coords_two_three (p : Cylinder) :
    coords p 2 ^ 2 + coords p 3 ^ 2 = radius p.1 ^ 2 := by
  simp [coords]
  linear_combination radius (p.1 : ℂ) ^ 2 * Real.cos_sq_add_sin_sq (2 * π * (p.2 : ℝ))

theorem norm_coords (p : Cylinder) : ‖coords p‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_eq_sum_four, add_assoc, coords_two_three, (radius_sq).1]
  have h2 : (p.1 : ℂ).re ^ 2 + (p.1 : ℂ).im ^ 2 = ‖(p.1 : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp [coords, div_pow]
  linarith

/-- The gluing map of the cylinder onto the exterior. -/
def cutMap (p : Cylinder) : exterior :=
  ⟨⟨coords p, mem_sphere_zero_iff_norm.2 (norm_coords p)⟩, by
    show 1 ≤ 2 * (coords p 2 ^ 2 + coords p 3 ^ 2)
    rw [coords_two_three, (radius_sq).1]
    have h := mem_closedBall_zero_iff.1 p.1.2
    nlinarith [norm_nonneg (p.1 : ℂ)]⟩

theorem coe_cutMap (p : Cylinder) :
    ((cutMap p : S3) : EuclideanSpace ℝ (Fin 4)) = coords p := rfl

theorem continuous_cutMap : Continuous cutMap := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp [radius] <;> fun_prop

theorem eq_of_coords_eq {p q : Cylinder} (h : coords p = coords q) :
    p.1 = q.1 ∧ ∃ m : ℤ, (p.2 : ℝ) = q.2 + m := by
  have h0 : (p.1 : ℂ).re / √2 = (q.1 : ℂ).re / √2 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (p.1 : ℂ).im / √2 = (q.1 : ℂ).im / √2 := congrFun (congrArg WithLp.ofLp h) 1
  have hs : (√2 : ℝ) ≠ 0 := by positivity
  obtain ⟨u, s⟩ := p
  obtain ⟨v, t⟩ := q
  obtain rfl : u = v := Subtype.ext
    (Complex.ext ((div_left_inj' hs).1 h0) ((div_left_inj' hs).1 h1))
  refine ⟨rfl, ?_⟩
  have h2 : -(radius u * Real.cos (2 * π * s)) = -(radius u * Real.cos (2 * π * t)) :=
    congrFun (congrArg WithLp.ofLp h) 2
  have h3 : -(radius u * Real.sin (2 * π * s)) = -(radius u * Real.sin (2 * π * t)) :=
    congrFun (congrArg WithLp.ofLp h) 3
  have hr := (radius_sq (u := u)).2.ne'
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hr (neg_inj.1 h2))
      (mul_left_cancel₀ hr (neg_inj.1 h3)))
  exact ⟨m, by nlinarith [Real.pi_pos]⟩

/-- The hemisphere in the exterior. -/
abbrev cutSurface : Set exterior := Subtype.val ⁻¹' (stereoInv '' bowl)

/-- The part of the cylinder over the hemisphere is its two ends. -/
theorem preimage_cutSurface : cutMap ⁻¹' cutSurface = {p | p.2 = 0 ∨ p.2 = 1} := by
  ext p
  rw [mem_preimage, cutSurface, mem_preimage, stereoInv_image_bowl, mem_ofPred_eq, coe_cutMap]
  have hr := (radius_sq (u := p.1)).2
  have hπ := Real.pi_pos
  have t0 := p.2.2.1
  have t1 := p.2.2.2
  constructor
  · rintro ⟨h3, h2⟩
    simp [coords, hr.ne'] at h3 h2
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h3
    have hm' : (m : ℝ) = 2 * p.2 := by nlinarith
    have a1 : (0 : ℤ) ≤ m := by exact_mod_cast (show (0 : ℝ) ≤ m by linarith)
    have a2 : m ≤ (2 : ℤ) := by exact_mod_cast (show (m : ℝ) ≤ 2 by linarith)
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
    · exact Or.inl (Subtype.ext (by simp at hm'; simpa using hm'))
    · rw [show 2 * π * (p.2 : ℝ) = π by push_cast at hm'; nlinarith, Real.cos_pi] at h2
      nlinarith
    · exact Or.inr (Subtype.ext (show (p.2 : ℝ) = 1 by push_cast at hm'; linarith))
  · rintro (h | h) <;> simp [coords, h, hr.le]

theorem boundary_eq :
    TopManifold.boundary 3 Cylinder = {p | ‖(p.1 : ℂ)‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1} :=
  TopManifold.boundary_closedBall_prod_unitInterval

/-- **The cylinder is the exterior cut along the hemisphere.** -/
theorem isCutAlongSurface_cutMap : Manifold3.IsCutAlongSurface cutSurface cutMap := by
  have hsurj : Function.Surjective cutMap := by
    rintro ⟨x, hx⟩
    have hx4 := norm_sq_eq_sum_four x.1
    rw [mem_sphere_zero_iff_norm.1 x.2] at hx4
    have hE : 1 ≤ 2 * (x.1 2 ^ 2 + x.1 3 ^ 2) := hx
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs : (√2 : ℝ) ≠ 0 := by positivity
    let u : ℂ := ⟨√2 * x.1 0, √2 * x.1 1⟩
    have hu : ‖u‖ ^ 2 = 2 * (x.1 0 ^ 2 + x.1 1 ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      linear_combination (x.1 0 ^ 2 + x.1 1 ^ 2) * h2
    have hu1 : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
    let U : closedBall (0 : ℂ) 1 := ⟨u, mem_closedBall_zero_iff.2 hu1⟩
    have hr := radius_sq (u := U)
    let v : ℂ := ⟨-x.1 2, -x.1 3⟩
    have hv : ‖v‖ ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]; ring
    have hv0 : v ≠ 0 := fun h => by rw [h, norm_zero] at hv; nlinarith
    have hvn : ‖v‖ = radius U := by
      refine (sq_eq_sq₀ (norm_nonneg _) hr.2.le).1 ?_
      rw [hv, hr.1, show ((U : ℂ)) = u from rfl, hu]
      linarith
    let a := Complex.arg v / (2 * π)
    let t : unitInterval := ⟨Int.fract a, Int.fract_nonneg a, (Int.fract_lt_one a).le⟩
    refine ⟨(U, t), Subtype.ext (Subtype.ext ?_)⟩
    show coords (U, t) = x.1
    have hang : 2 * π * (t : ℝ) = Complex.arg v - (⌊a⌋ : ℤ) * (2 * π) := by
      show 2 * π * (a - ⌊a⌋) = _
      simp only [a]
      field_simp
    have hc : Real.cos (2 * π * (t : ℝ)) = v.re / ‖v‖ := by
      rw [hang, Real.cos_sub_int_mul_two_pi, Complex.cos_arg hv0]
    have hsn : Real.sin (2 * π * (t : ℝ)) = v.im / ‖v‖ := by
      rw [hang, Real.sin_sub_int_mul_two_pi, Complex.sin_arg]
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
    ext i
    fin_cases i <;> simp [coords, U, u, ← hvn]
    · rw [hc]; field_simp; simp [v]
    · rw [hsn]; field_simp; simp [v]
  have hK : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨inferInstance, TopManifold.isTopologicalManifold_complexClosedBall.prod_one
    TopManifold.isTopologicalManifold_unitInterval, continuous_cutMap, hsurj, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq h
    rw [preimage_cutSurface, mem_compl_iff, mem_ofPred_eq, not_or] at hp hq
    obtain ⟨e, m, hm⟩ := eq_of_coords_eq
      (congrArg (fun y : exterior => ((y : S3) : EuclideanSpace ℝ (Fin 4))) h)
    have := p.2.2.1; have := p.2.2.2; have := q.2.2.1; have := q.2.2.2
    have p0 : (p.2 : ℝ) ≠ 0 := fun h => hp.1 (Subtype.ext h)
    have p1 : (p.2 : ℝ) ≠ 1 := fun h => hp.2 (Subtype.ext h)
    have p0' : 0 < (p.2 : ℝ) := lt_of_le_of_ne (p.2.2.1) (Ne.symm p0)
    have p1' : (p.2 : ℝ) < 1 := lt_of_le_of_ne (p.2.2.2) p1
    have a1 : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
    have a2 : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
    obtain rfl : m = 0 := by omega
    exact Prod.ext e (Subtype.ext (by simpa using hm))
  · rw [preimage_cutSurface, boundary_eq]
    exact fun p hp => Or.inr hp
  · intro y hy
    obtain ⟨⟨u, t⟩, rfl⟩ := hsurj y
    have ht : (u, t) ∈ cutMap ⁻¹' cutSurface := hy
    rw [preimage_cutSurface] at ht
    have e : cutMap ⁻¹' {cutMap (u, t)} = {(u, (0 : unitInterval)), (u, 1)} := by
      ext ⟨v, s⟩
      constructor
      · intro h
        obtain ⟨e, m, hm⟩ := eq_of_coords_eq
          (congrArg (fun y : exterior => ((y : S3) : EuclideanSpace ℝ (Fin 4))) h)
        have hs : (v, s) ∈ cutMap ⁻¹' cutSurface := by
          show cutMap (v, s) ∈ cutSurface
          rw [show cutMap (v, s) = cutMap (u, t) from h]
          exact hy
        rw [preimage_cutSurface] at hs
        rw [show v = u from e]
        rcases hs with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · intro h
        refine Subtype.ext (Subtype.ext ?_)
        show coords (v, s) = coords (u, t)
        rcases h with h | h <;> rw [h] <;> rcases ht with rfl | rfl <;> ext i <;>
          fin_cases i <;> simp [coords]
    rw [e, ncard_pair fun h => zero_ne_one (congrArg Prod.snd h)]
  · intro p
    refine ⟨{q | |(q.2 : ℝ) - p.2| < 1 / 2}, IsOpen.mem_nhds (isOpen_lt (by fun_prop)
      continuous_const) (by simp), ?_⟩
    intro a ha b hb h
    obtain ⟨e, m, hm⟩ := eq_of_coords_eq
      (congrArg (fun y : exterior => ((y : S3) : EuclideanSpace ℝ (Fin 4))) h)
    have ha' := abs_lt.1 (show |(a.2 : ℝ) - p.2| < 1 / 2 from ha)
    have hb' := abs_lt.1 (show |(b.2 : ℝ) - p.2| < 1 / 2 from hb)
    have a1 : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
    have a2 : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
    obtain rfl : m = 0 := by omega
    exact Prod.ext e (Subtype.ext (by simpa using hm))

/-- The region below the plane less the hemisphere. -/
def below : Set S3 := stereoInv '' {q | q 2 < 0} \ stereoInv '' bowl

theorem below_eq : below = {x : S3 | x.1 2 < 0 ∧ x.1 3 ≠ 0} := by
  rw [below, stereoInv_image_below, stereoInv_image_bowl]
  ext x
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, fun h0 => h' ⟨h0, le_of_lt h⟩⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, fun hh => h' hh.1⟩

/-- One of the two quarters, according to the sign `s` of the last coordinate. -/
def quarter (s : ℝ) : Set S3 := {x | x.1 2 < 0 ∧ 0 < s * x.1 3}

theorem isPreconnected_quarter (s : ℝ) : IsPreconnected (quarter s) := by
  let C : Set (EuclideanSpace ℝ (Fin 4)) := {y | y 2 < 0 ∧ 0 < s * y 3}
  have hC : Convex ℝ C := by
    refine (convex_halfSpace_lt (f := fun y : EuclideanSpace ℝ (Fin 4) => y 2)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0).inter
      (convex_halfSpace_gt (f := fun y : EuclideanSpace ℝ (Fin 4) => s * y 3)
        ⟨fun a b => mul_add s (a 3) (b 3), fun c a => ?_⟩ 0)
    show s * (c * a 3) = c * (s * a 3)
    ring
  have hne : ∀ y ∈ C, y ≠ 0 := fun y hy h => by
    have := hy.1
    rw [h] at this
    simp at this
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hC.isPreconnected
  let f : C → S3 := fun y => ⟨‖y.1‖⁻¹ • y.1, mem_sphere_zero_iff_norm.2
    (norm_smul_inv_norm (𝕜 := ℝ) (hne _ y.2))⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ (by fun_prop) fun y =>
      norm_ne_zero_iff.2 (hne _ y.2)) continuous_subtype_val) _
  suffices range f = quarter s from this ▸ isPreconnected_range hf
  ext x
  constructor
  · rintro ⟨⟨y, hy1, hy2⟩, rfl⟩
    have hp : 0 < ‖y‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hne y ⟨hy1, hy2⟩))
    refine ⟨show ‖y‖⁻¹ * y 2 < 0 from mul_neg_of_pos_of_neg hp hy1, ?_⟩
    show 0 < s * (‖y‖⁻¹ * y 3)
    rw [mul_left_comm]
    exact mul_pos hp hy2
  · intro hx
    refine ⟨⟨x.1, hx⟩, Subtype.ext ?_⟩
    show ‖x.1‖⁻¹ • x.1 = x.1
    rw [mem_sphere_zero_iff_norm.1 x.2, inv_one, one_smul]

/-- The two quarters are the components of the region below the plane less the hemisphere. -/
theorem connectedComponentIn_below {s : ℝ} {p : S3} (hp : p ∈ quarter s) :
    connectedComponentIn below p = quarter s := by
  have hsub : quarter s ⊆ below := by
    rw [below_eq]
    exact fun x hx => ⟨hx.1, fun h => by
      have := hx.2
      rw [h, mul_zero] at this
      exact lt_irrefl _ this⟩
  refine subset_antisymm (fun x hx => ?_)
    ((isPreconnected_quarter s).subset_connectedComponentIn hp hsub)
  have hxb : x.1 2 < 0 ∧ x.1 3 ≠ 0 := below_eq.subset (connectedComponentIn_subset below p hx)
  refine ⟨hxb.1, ?_⟩
  by_contra hs
  obtain ⟨z, hz, hz0⟩ := isPreconnected_connectedComponentIn.intermediate_value hx
    (mem_connectedComponentIn (hsub hp))
    (f := fun y : S3 => s * y.1 3) (by fun_prop) ⟨not_lt.1 hs, hp.2.le⟩
  have hzb : z.1 2 < 0 ∧ z.1 3 ≠ 0 := below_eq.subset (connectedComponentIn_subset below p hz)
  rcases mul_eq_zero.1 hz0 with h | h
  · have := hp.2
    rw [h, zero_mul] at this
    exact lt_irrefl _ this
  · exact hzb.2 h

/-- The point of the cylinder at height `t` on the axis, the height brought into `[0, 1]`. -/
def point (t : ℝ) : Cylinder := (⟨0, mem_closedBall_self zero_le_one⟩, projIcc 0 1 zero_le_one t)

theorem coe_point_snd {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((point t).2 : ℝ) = t := by
  simp [point, projIcc_of_mem _ ht]

/-- A point goes into a quarter according to the signs of the cosine and sine of its angle. -/
theorem cutMap_mem_quarter {s : ℝ} {p : Cylinder} : (cutMap p : S3) ∈ quarter s ↔
    0 < Real.cos (2 * π * p.2) ∧ s * Real.sin (2 * π * p.2) < 0 := by
  have hr := (radius_sq (u := p.1)).2
  show coords p 2 < 0 ∧ 0 < s * coords p 3 ↔ _
  simp only [coords, Matrix.cons_val, mul_neg, neg_pos, neg_lt_zero, mul_pos_iff_of_pos_left hr,
    mul_left_comm s]
  exact and_congr_right fun _ => ⟨fun h => neg_of_mul_neg_right h hr.le,
    fun h => mul_neg_of_pos_of_neg hr h⟩

theorem cos_pos_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < Real.cos (2 * π * t) ↔ t < 1 / 4 ∨ 3 / 4 < t := by
  have hπ := Real.pi_pos
  obtain ⟨h0, h1⟩ := ht
  constructor
  · intro h
    by_contra! hc
    exact not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)) h
  · rintro (h | h)
    · exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    · rw [← Real.cos_sub_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩

/-- Over the quarter behind the hemisphere lie the heights between `0` and `1 / 4`. -/
theorem preimage_quarter_neg : (fun p => (cutMap p : S3)) ⁻¹' quarter (-1) =
    univ ×ˢ {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) (1 / 4)} := by
  have hπ := Real.pi_pos
  ext ⟨u, t, ht⟩
  simp only [mem_preimage, cutMap_mem_quarter, cos_pos_iff ht, neg_one_mul, neg_lt_zero, mem_prod,
    mem_univ, true_and, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨h | h, hs⟩
    · refine ⟨lt_of_le_of_ne ht.1 fun e => ?_, h⟩
      rw [← e] at hs
      simp at hs
    · rw [← Real.sin_sub_two_pi] at hs
      exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [ht.2]) (by nlinarith))
        (not_le.2 hs)
  · exact fun h => ⟨Or.inl h.2, Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)⟩

/-- Over the quarter before the hemisphere lie the heights between `3 / 4` and `1`. -/
theorem preimage_quarter_pos : (fun p => (cutMap p : S3)) ⁻¹' quarter 1 =
    univ ×ˢ {t : unitInterval | (t : ℝ) ∈ Ioo (3 / 4 : ℝ) 1} := by
  have hπ := Real.pi_pos
  ext ⟨u, t, ht⟩
  simp only [mem_preimage, cutMap_mem_quarter, cos_pos_iff ht, one_mul, mem_prod, mem_univ,
    true_and, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨h | h, hs⟩
    · exact absurd (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1]) (by nlinarith))
        (not_le.2 hs)
    · refine ⟨h, lt_of_le_of_ne ht.2 fun e => ?_⟩
      rw [e] at hs
      simp at hs
  · refine fun h => ⟨Or.inr h.1, ?_⟩
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)

end Knot.RoundCircleCut
