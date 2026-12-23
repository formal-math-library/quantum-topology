/-
Coordinates on a tube in which its screw motion is a shift.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.ThickTriangulation.Frames
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The chart of a tube

The real line times the plane is carried onto the inside of a tube, the line onto the axis, so
that the diagonal matrices with eigenvalue squared `exp (k c)` shift the line by `k`.

## Main results

* `Hyperbolic.ThickTriangulation.tubePoint`, `isOpenMap_tubePoint`, `tubePoint_injective`,
  `exists_tubePoint_eq`: the chart.
* `Hyperbolic.ThickTriangulation.diagHom_smul_tubePoint`: the shift.
-/

noncomputable section

open Complex Matrix MatrixGroups Set

namespace Hyperbolic.ThickTriangulation

open Jorgensen

variable (P : SL(2, ℂ)) (R : ℝ) (c : ℂ)

/-- The point of the tube of radius `R` about the axis of a frame with given coordinates. -/
def tubePoint (x : ℝ × ℂ) : UpperHalfSpace :=
  P⁻¹ • UpperHalfSpace.mk (exp ((x.1 : ℂ) * c) * OpenPartialHomeomorph.univBall (0 : ℂ) R x.2)
    (Real.exp (x.1 * c.re)) (Real.exp_pos _)

/-- The coordinates of a point of the tube. -/
def tubeCoord (q : UpperHalfSpace) : ℝ × ℂ :=
  (Real.log (P • q).t / c.re, (OpenPartialHomeomorph.univBall (0 : ℂ) R).symm
    ((P • q).z * exp (-((Real.log (P • q).t / c.re : ℝ) : ℂ) * c)))

variable {P R c}

/-- The modulus of the exponential of a real multiple. -/
theorem norm_exp_ofReal_mul (s : ℝ) (c : ℂ) : ‖exp ((s : ℂ) * c)‖ = Real.exp (s * c.re) := by
  rw [Complex.norm_exp, Complex.re_ofReal_mul]

/-- The radius at a point of the chart. -/
theorem radius_tubePoint (x : ℝ × ℂ) :
    radius (P • tubePoint P R c x) = ‖OpenPartialHomeomorph.univBall (0 : ℂ) R x.2‖ := by
  rw [tubePoint, smul_inv_smul, radius, UpperHalfSpace.mk_t, UpperHalfSpace.mk_z, norm_mul,
    norm_exp_ofReal_mul, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- The chart lands in the tube. -/
theorem radius_tubePoint_lt (hR : 0 < R) (x : ℝ × ℂ) : radius (P • tubePoint P R c x) < R := by
  have h : OpenPartialHomeomorph.univBall (0 : ℂ) R x.2 ∈
      (OpenPartialHomeomorph.univBall (0 : ℂ) R).target :=
    OpenPartialHomeomorph.map_source _ (by simp)
  rw [OpenPartialHomeomorph.univBall_target _ hR, mem_ball_zero_iff] at h
  rwa [radius_tubePoint]

/-- The coordinates of a point of the chart. -/
theorem tubeCoord_tubePoint (hc : c.re ≠ 0) (x : ℝ × ℂ) :
    tubeCoord P R c (tubePoint P R c x) = x := by
  have hlog : Real.log (P • tubePoint P R c x).t / c.re = x.1 := by
    rw [tubePoint, smul_inv_smul, UpperHalfSpace.mk_t, Real.log_exp, mul_div_cancel_right₀ _ hc]
  refine Prod.ext hlog ?_
  simp only [tubeCoord, hlog]
  rw [tubePoint, smul_inv_smul, UpperHalfSpace.mk_z, mul_right_comm, ← Complex.exp_add,
    show (x.1 : ℂ) * c + -(x.1 : ℂ) * c = 0 by ring, Complex.exp_zero, one_mul,
    OpenPartialHomeomorph.left_inv _ (by simp)]

/-- The chart is injective. -/
theorem tubePoint_injective (hc : c.re ≠ 0) : Function.Injective (tubePoint P R c) :=
  Function.LeftInverse.injective (tubeCoord_tubePoint hc)

/-- The argument of the inverse ball map has the radius as modulus. -/
theorem norm_coord_arg (hc : c.re ≠ 0) (q : UpperHalfSpace) :
    ‖(P • q).z * exp (-((Real.log (P • q).t / c.re : ℝ) : ℂ) * c)‖ = radius (P • q) := by
  rw [norm_mul, ← ofReal_neg, norm_exp_ofReal_mul, neg_mul, div_mul_cancel₀ _ hc, Real.exp_neg,
    Real.exp_log (P • q).t_pos, radius, div_eq_mul_inv]

/-- **The chart fills the tube.** -/
theorem exists_tubePoint_eq (hc : c.re ≠ 0) {q : UpperHalfSpace} (hq : radius (P • q) < R) :
    tubePoint P R c (tubeCoord P R c q) = q := by
  have hR : 0 < R := (radius_nonneg _).trans_lt hq
  have hmem : (P • q).z * exp (-((Real.log (P • q).t / c.re : ℝ) : ℂ) * c) ∈
      (OpenPartialHomeomorph.univBall (0 : ℂ) R).target := by
    rw [OpenPartialHomeomorph.univBall_target _ hR, mem_ball_zero_iff, norm_coord_arg hc]
    exact hq
  rw [tubePoint, eq_comm, eq_inv_smul_iff]
  refine UpperHalfSpace.ext ?_ ?_
  · simp only [tubeCoord, UpperHalfSpace.mk_z, OpenPartialHomeomorph.right_inv _ hmem]
    rw [mul_left_comm, ← Complex.exp_add,
      show ((Real.log (P • q).t / c.re : ℝ) : ℂ) * c +
        -((Real.log (P • q).t / c.re : ℝ) : ℂ) * c = 0 by ring, Complex.exp_zero, mul_one]
  · simp only [tubeCoord, UpperHalfSpace.mk_t]
    rw [div_mul_cancel₀ _ hc, Real.exp_log (P • q).t_pos]

/-- The chart is continuous. -/
theorem continuous_tubePoint : Continuous (tubePoint P R c) := by
  refine (continuous_const_smul P⁻¹).comp ?_
  have h : Continuous fun x : ℝ × ℂ =>
      (exp ((x.1 : ℂ) * c) * OpenPartialHomeomorph.univBall (0 : ℂ) R x.2,
        Real.exp (x.1 * c.re)) :=
    (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul
      continuous_const)).mul ((OpenPartialHomeomorph.continuous_univBall _ _).comp
        continuous_snd))).prodMk (Real.continuous_exp.comp (continuous_fst.mul continuous_const))
  exact UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff.2 h

/-- The inside of a tube is open. -/
theorem isOpen_radius_lt : IsOpen {q : UpperHalfSpace | radius (P • q) < R} :=
  isOpen_lt (continuous_radius.comp (continuous_const_smul P)) continuous_const

/-- The coordinates are continuous on the tube. -/
theorem continuousOn_tubeCoord (hc : c.re ≠ 0) :
    ContinuousOn (tubeCoord P R c) {q | radius (P • q) < R} := by
  have hz : Continuous fun q : UpperHalfSpace => (P • q).z :=
    continuous_fst.comp (UpperHalfSpace.continuous_coords.comp (continuous_const_smul P))
  have ht : Continuous fun q : UpperHalfSpace => (P • q).t :=
    continuous_snd.comp (UpperHalfSpace.continuous_coords.comp (continuous_const_smul P))
  have hs : Continuous fun q : UpperHalfSpace => Real.log (P • q).t / c.re :=
    (ht.log fun q => (P • q).t_pos.ne').div_const _
  refine hs.continuousOn.prodMk
    ((OpenPartialHomeomorph.continuousOn_univBall_symm (0 : ℂ) R).comp
      (hz.mul (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp hs).neg).mul continuous_const))).continuousOn
      fun q hq => ?_)
  rw [mem_ball_zero_iff]
  exact (norm_coord_arg hc q).trans_lt hq

/-- **The chart is open.** -/
theorem isOpenMap_tubePoint (hR : 0 < R) (hc : c.re ≠ 0) : IsOpenMap (tubePoint P R c) := by
  intro U hU
  convert (continuousOn_tubeCoord (P := P) hc).isOpen_inter_preimage isOpen_radius_lt hU using 1
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨radius_tubePoint_lt hR x, by rwa [mem_preimage, tubeCoord_tubePoint hc]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h2, exists_tubePoint_eq hc h1⟩

/-- **The screw motion shifts the chart.** -/
theorem diagHom_smul_tubePoint {u : ℂˣ} {k : ℤ} (hu : (u : ℂ) ^ 2 = exp (k * c)) (x : ℝ × ℂ) :
    (P⁻¹ * diagHom u * P) • tubePoint P R c x = tubePoint P R c (x.1 + k, x.2) := by
  rw [tubePoint, tubePoint, mul_smul, mul_smul, smul_inv_smul]
  congr 1
  have hn : ‖(u : ℂ)‖ ^ 2 = Real.exp (k * c.re) := by
    rw [← norm_pow, hu, show ((k : ℂ) * c) = ((k : ℝ) : ℂ) * c by push_cast; rfl,
      norm_exp_ofReal_mul]
  refine UpperHalfSpace.ext ?_ ?_
  · rw [(diagHom_smul u _).1, UpperHalfSpace.mk_z, UpperHalfSpace.mk_z, hu, ← mul_assoc,
      ← Complex.exp_add]
    push_cast
    ring_nf
  · rw [(diagHom_smul u _).2, UpperHalfSpace.mk_t, UpperHalfSpace.mk_t, hn, ← Real.exp_add]
    ring_nf

end Hyperbolic.ThickTriangulation
