/-
The boundary circle of the closed disc as a curve in the disc.
-/
import Canon.Lemmas.SkeinCount.DiscModel

/-!
# The boundary circle of the closed disc

## Main definition

* `SkeinCount.discLoop`: the curve `t ↦ exp (2 π i t)` in the closed disc.

## Main results

* `SkeinCount.contMDiff_discLoop`: it is smooth.
* `SkeinCount.boundarySpeed_discLoop_pos`: the disc lies on its left.
* `SkeinCount.existsUnique_discLoop`: it runs once along the boundary.
-/

noncomputable section

open Set SkeinsOnBranes Canon.Models.CayleyDisc
open scoped Manifold ContDiff Real

namespace SkeinCount

/-- The point `exp (2 π i t)` of the plane. -/
def rim (t : ℝ) : ℂ := Complex.exp (2 * π * t * Complex.I)

/-- The points of the rim have absolute value one. -/
theorem norm_rim (t : ℝ) : ‖rim t‖ = 1 := by
  rw [rim, show (2 * π * t * Complex.I : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I by push_cast; rfl,
    Complex.norm_exp_ofReal_mul_I]

/-- The points of the rim by cosine and sine. -/
theorem rim_eq (t : ℝ) : rim t = ⟨Real.cos (2 * π * t), Real.sin (2 * π * t)⟩ := by
  rw [rim, show (2 * π * t * Complex.I : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I by push_cast; rfl]
  exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)

/-- The boundary circle of the closed disc. -/
def discLoop (t : ℝ) : Surface := ⟨rim t, mem_closedBall_zero_iff.2 (norm_rim t).le⟩

/-- The boundary circle of the disc is the rim. -/
theorem val_discLoop (t : ℝ) : val (discLoop t) = rim t := rfl

/-- The boundary circle lies in the boundary of the disc. -/
theorem discLoop_mem_boundary (t : ℝ) : discLoop t ∈ (𝓡∂ 2).boundary Surface :=
  (mem_boundary_iff _).2 (norm_rim t)

/-- The derivative of the rim. -/
theorem hasDerivAt_rim (t : ℝ) : HasDerivAt rim (2 * π * Complex.I * rim t) t := by
  have h : HasDerivAt (fun t : ℝ => (2 * π * t * Complex.I : ℂ)) (2 * π * Complex.I) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * π : ℂ)).mul_const Complex.I
  exact h.cexp.congr_deriv (mul_comm _ _)

/-- The rim is smooth. -/
theorem contDiff_rim : ContDiff ℝ ∞ rim :=
  ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp

/-- The boundary circle has period one. -/
theorem periodic_discLoop : Function.Periodic discLoop 1 := fun t => val_injective (by
  rw [val_discLoop, val_discLoop, rim_eq, rim_eq, mul_add, mul_one, Real.cos_add_two_pi,
    Real.sin_add_two_pi])

/-- The coordinate of the circle in the chart at one of its points. -/
theorem extChartAt_discLoop (p : Surface) (t : ℝ) :
    extChartAt (𝓡∂ 2) p (discLoop t) =
      Disc.planeEquiv.symm (cayley (Disc.index p) (rim t)) := by
  refine Disc.planeEquiv.injective ?_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  simp only [extChartAt, OpenPartialHomeomorph.extend, Disc.chartAt_eq]
  show Disc.planeEquiv (chart (Disc.index p) (discLoop t)).val = _
  rw [Disc.planeEquiv_apply, planeCoord_apply]
  exact toComplex_chart _ _

/-- In the charts of the disc the rim is smooth. -/
theorem contDiffAt_cayley_rim {b : Bool} {t : ℝ} (h : rim t ≠ centre b) :
    ContDiffAt ℝ ∞ (fun t => cayley b (rim t)) t := by
  simp only [cayley, div_eq_mul_inv]
  exact (contDiffAt_const.mul (contDiffAt_const.add contDiff_rim.contDiffAt)).mul
    ((contDiffAt_const.sub contDiff_rim.contDiffAt).inv (sub_ne_zero.2 h.symm))

/-- The boundary circle is a smooth curve in the disc. -/
theorem contMDiff_discLoop : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ discLoop := by
  intro t
  rw [contMDiffAt_iff_target]
  refine ⟨(Continuous.subtype_mk contDiff_rim.continuous _).continuousAt, ?_⟩
  have h : extChartAt (𝓡∂ 2) (discLoop t) ∘ discLoop =
      fun u => Disc.planeEquiv.symm (cayley (Disc.index (discLoop t)) (rim u)) :=
    funext fun u => extChartAt_discLoop _ u
  rw [h]
  exact (Disc.planeEquiv.symm.contDiff.contDiffAt.comp t
    (contDiffAt_cayley_rim (Disc.val_ne_centre (discLoop t)))).contMDiffAt

/-- The circle has the disc on its left. -/
theorem boundarySpeed_discLoop_pos (t : ℝ) :
    0 < BorderedRiemannSurface.boundarySpeed discLoop univ t := by
  set b := Disc.index (discLoop t) with hb
  have hz : rim t ≠ centre b := Disc.val_ne_centre (discLoop t)
  have h0 : centre b - rim t ≠ 0 := sub_ne_zero.2 hz.symm
  have hc := centre_ne_zero b
  have hd : HasDerivAt (fun u => cayley b (rim u))
      ((4 * π / ‖centre b - rim t‖ ^ 2 : ℝ) : ℂ) t := by
    refine (((hasDerivAt_rim t).const_add (centre b)).const_mul Complex.I |>.div
      ((hasDerivAt_rim t).const_sub (centre b)) h0).congr_deriv ?_
    have hs := Disc.scale_boundary b (norm_rim t)
    have hn : (‖centre b - rim t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
    rw [Disc.scale] at hs
    push_cast at hs ⊢
    field_simp at hs ⊢
    linear_combination 4 * hs +
      4 * centre b * rim t * (‖centre b - rim t‖ : ℂ) ^ 2 * Complex.I_sq
  rw [BorderedRiemannSurface.boundarySpeed, derivWithin_univ]
  have h : (fun u => (chartAt (EuclideanHalfSpace 2) (discLoop t) (discLoop u)).val 1) =
      fun u => (cayley b (rim u)).re := by
    funext u
    rw [Disc.chartAt_eq]
    show (EuclideanHalfSpace.toComplex (chart b (discLoop u))).re = _
    rw [toComplex_chart, val_discLoop]
  have hre : HasDerivAt (fun u => (cayley b (rim u)).re) _ t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  rw [h, hre.deriv, Complex.reCLM_apply, Complex.ofReal_re]
  have := norm_pos_iff.2 h0
  positivity

/-- The circle runs once along the boundary. -/
theorem existsUnique_discLoop {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    ∃! t, t ∈ Ico (0 : ℝ) 1 ∧ discLoop t = p := by
  have h1 : rim ((val p).arg / (2 * π)) = val p := by
    have h := Complex.norm_mul_exp_arg_mul_I (val p)
    rw [(mem_boundary_iff p).1 hp, Complex.ofReal_one, one_mul] at h
    rw [rim]
    convert h using 2
    push_cast
    field_simp
  have h2 : discLoop ((val p).arg / (2 * π)) = p := val_injective h1
  have h3 : discLoop (Int.fract ((val p).arg / (2 * π))) = p := by
    have h := periodic_discLoop.sub_int_mul_eq (x := (val p).arg / (2 * π))
      ⌊(val p).arg / (2 * π)⌋
    rw [mul_one] at h
    exact h.trans h2
  have h4 := Int.fract_nonneg ((val p).arg / (2 * π))
  have h5 := Int.fract_lt_one ((val p).arg / (2 * π))
  refine ⟨Int.fract ((val p).arg / (2 * π)), ⟨⟨h4, h5⟩, h3⟩, fun t ht => ?_⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrArg val (ht.2.trans h3.symm))
  have hn' : t = Int.fract ((val p).arg / (2 * π)) + n := by
    have := congrArg Complex.im hn
    simp at this
    have hπ := Real.two_pi_pos
    nlinarith
  have hlt : |(n : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [ht.1.1, ht.1.2]
  have h0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  rw [hn', h0, Int.cast_zero, add_zero]

end SkeinCount
