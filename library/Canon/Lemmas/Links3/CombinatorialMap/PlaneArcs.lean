import Canon.Lemmas.Links3.CombinatorialMap.CyclicAngle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-!
# Some smooth arcs in the plane

The two lobes of a figure eight, each run through in both directions, and straight arcs through the
origin.  They serve as examples of plane drawings of graphs.

## Main definitions

* `Published3.PlaneArcs.lobePath`: the four arcs of the figure eight.
* `Published3.PlaneArcs.diameter`: straight arcs between opposite points.

## Main results

* `Published3.PlaneArcs.arg_lobePath_rotate`: the four arcs leave the origin at right angles, in
  counterclockwise order.
* `Published3.PlaneArcs.lobe_eq_lobe`: the lobes meet only in the origin.
-/

namespace Published3.PlaneArcs

open scoped unitInterval

/-! ### The lobes of a figure eight -/

/-- The signs of the real part of the velocity with which the four darts leave the vertex. -/
def reSign : Fin 4 → ℝ := ![1, -1, -1, 1]

/-- The signs of the imaginary part of the velocity with which the four darts leave the vertex. -/
def imSign : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- The four arcs of the figure eight, two for each lobe: `4 t (1 - t) (±1 ± i (1 - 2 t))`. -/
noncomputable def lobe (d : Fin 4) (t : ℝ) : ℂ :=
  4 * t * (1 - t) * (reSign d + (1 - 2 * t) * imSign d * Complex.I)

theorem re_lobe (d : Fin 4) (t : ℝ) : (lobe d t).re = 4 * t * (1 - t) * reSign d := by
  simp [lobe]

theorem im_lobe (d : Fin 4) (t : ℝ) :
    (lobe d t).im = 4 * t * (1 - t) * (1 - 2 * t) * imSign d := by
  simp [lobe]; ring

/-- The velocity of the arcs. -/
theorem hasDerivAt_lobe (d : Fin 4) (t : ℝ) :
    HasDerivAt (lobe d) (4 * (1 - 2 * t) * reSign d +
      4 * (1 - 6 * t + 6 * t ^ 2) * imSign d * Complex.I) t := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ => 4 * (t : ℂ) * (1 - t)) (4 * 1 * (1 - t) + 4 * t * (0 - 1)) t :=
    (h.const_mul 4).mul ((hasDerivAt_const t (1 : ℂ)).sub h)
  have h2 : HasDerivAt (fun t : ℝ => (reSign d : ℂ) + (1 - 2 * t) * imSign d * Complex.I)
      (0 + (0 - 2 * 1) * imSign d * Complex.I) t :=
    (hasDerivAt_const t (reSign d : ℂ)).add
      ((((hasDerivAt_const t (1 : ℂ)).sub (h.const_mul 2)).mul_const _).mul_const _)
  refine (h1.mul h2).congr_deriv ?_
  ring

theorem continuous_lobe (d : Fin 4) : Continuous (lobe d) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_lobe d t).continuousAt

/-- The lobes as loops at the vertex `0`. -/
noncomputable def lobePath (d : Fin 4) : Path (0 : ℂ) 0 where
  toFun t := lobe d t
  continuous_toFun := (continuous_lobe d).comp continuous_subtype_val
  source' := by simp [lobe]
  target' := by simp [lobe]

theorem extend_lobePath (d : Fin 4) : Set.EqOn (lobePath d).extend (lobe d) I := fun t ht => by
  rw [Path.extend_apply _ ht]; rfl

theorem derivWithin_lobePath (d : Fin 4) {t : ℝ} (ht : t ∈ I) :
    derivWithin (lobePath d).extend I t = 4 * (1 - 2 * t) * reSign d +
      4 * (1 - 6 * t + 6 * t ^ 2) * imSign d * Complex.I := by
  rw [derivWithin_congr (extend_lobePath d) (extend_lobePath d ht)]
  exact (hasDerivAt_lobe d t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)

/-- The four darts leave the vertex along the diagonals: the dart `d` at the angle
`π / 4 + d π / 2`. -/
theorem arg_lobePath (d : Fin 4) :
    ((derivWithin (lobePath d).extend I 0).arg : Real.Angle) =
      (Real.pi / 4 + d * (Real.pi / 2) : ℝ) := by
  have h : ∀ d : Fin 4, Real.cos (Real.pi / 4 + d * (Real.pi / 2)) = reSign d * (√2 / 2) ∧
      Real.sin (Real.pi / 4 + d * (Real.pi / 2)) = imSign d * (√2 / 2) := by
    have h2 : Real.pi / 4 + 2 * (Real.pi / 2) = Real.pi / 4 + Real.pi := by ring
    have h3 : Real.pi / 4 + 3 * (Real.pi / 2) = Real.pi / 4 + Real.pi / 2 + Real.pi := by ring
    intro d
    fin_cases d <;> simp [reSign, imSign, h2, h3, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have e : (4 * (1 - 2 * (0 : ℝ)) * reSign d + 4 * (1 - 6 * (0 : ℝ) + 6 * (0 : ℝ) ^ 2) * imSign d *
      Complex.I : ℂ) = (4 * √2 : ℝ) * (Real.Angle.cos ((Real.pi / 4 + d * (Real.pi / 2) : ℝ)) +
        Real.Angle.sin ((Real.pi / 4 + d * (Real.pi / 2) : ℝ)) * Complex.I) := by
    have h2 : (√2 : ℂ) * √2 = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
    rw [Real.Angle.cos_coe, Real.Angle.sin_coe, (h d).1, (h d).2]
    push_cast
    linear_combination (-2 * (reSign d + imSign d * Complex.I) : ℂ) * h2
  rw [derivWithin_lobePath d (by simp), e,
    Complex.arg_mul_cos_add_sin_mul_I_coe_angle (by positivity)]

/-- The next arc leaves the origin at a right angle to the left. -/
theorem arg_lobePath_rotate (d : Fin 4) :
    ((derivWithin (lobePath (finRotate 4 d)).extend I 0).arg : Real.Angle) =
      ((derivWithin (lobePath d).extend I 0).arg : Real.Angle) + (Real.pi / 2 : ℝ) := by
  rw [arg_lobePath, arg_lobePath, ← Real.Angle.coe_add,
    Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  fin_cases d
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp; ring⟩
  · exact ⟨0, by simp; ring⟩
  · exact ⟨-1, by simp; ring⟩

/-- Every dart is reached from a given one by turning. -/
theorem exists_rotate (d d' : Fin 4) :
    d' = d ∨ d' = finRotate 4 d ∨ d' = finRotate 4 (finRotate 4 d) ∨
      d' = finRotate 4 (finRotate 4 (finRotate 4 d)) := by
  revert d d'; decide

/-- The four arcs leave the origin in counterclockwise order. -/
theorem sbtw_arg_lobePath {d d' : Fin 4} (h0 : d' ≠ d) (h1 : d' ≠ finRotate 4 d) :
    sbtw ((derivWithin (lobePath d).extend I 0).arg : Real.Angle)
      (derivWithin (lobePath (finRotate 4 d)).extend I 0).arg
      (derivWithin (lobePath d').extend I 0).arg := by
  have hp := Real.pi_pos
  rcases exists_rotate d d' with h | h | h | h
  · exact (h0 h).elim
  · exact (h1 h).elim
  · rw [h, arg_lobePath_rotate (finRotate 4 d), arg_lobePath_rotate d, add_assoc,
      ← Real.Angle.coe_add]
    exact sbtw_add_angle _ (by linarith) (by linarith) (by linarith)
  · rw [h, arg_lobePath_rotate (finRotate 4 (finRotate 4 d)), arg_lobePath_rotate (finRotate 4 d),
      arg_lobePath_rotate d, add_assoc, add_assoc, ← Real.Angle.coe_add, ← Real.Angle.coe_add]
    exact sbtw_add_angle _ (by linarith) (by linarith) (by linarith)

/-- The lobes meet only at the vertex. -/
theorem lobe_eq_lobe {d d' : Fin 4} {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ I)
    (h : lobe d s = lobe d' t) : (d' = d ∧ t = s) ∨ (d' = d.rev ∧ t = 1 - s) := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  rw [re_lobe, re_lobe] at hr
  rw [im_lobe, im_lobe] at hi
  have h0 : 0 < 4 * s * (1 - s) := by nlinarith [hs.1, hs.2]
  have h1 : 0 ≤ 4 * t * (1 - t) := by nlinarith [ht.1, ht.2]
  have key : reSign d = reSign d' ∧ 4 * s * (1 - s) = 4 * t * (1 - t) := by
    fin_cases d <;> fin_cases d' <;> simp [reSign] at hr ⊢ <;> nlinarith
  have k2 : (1 - 2 * s) * imSign d = (1 - 2 * t) * imSign d' := by
    rw [← key.2, mul_assoc, mul_assoc (4 * s * (1 - s))] at hi
    exact mul_left_cancel₀ h0.ne' hi
  have k3 := key.1
  fin_cases d <;> fin_cases d' <;> simp [reSign, imSign] at k2 k3 ⊢ <;> linarith

/-- The four arcs leave the origin in different directions. -/
theorem arg_lobePath_injective :
    Function.Injective fun d => ((derivWithin (lobePath d).extend I 0).arg : Real.Angle) := by
  intro d d' h
  simp only [arg_lobePath] at h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have h1 : ((d : ℕ) : ℝ) - (d' : ℕ) = 4 * k := by
    have hp := Real.pi_pos
    refine mul_right_cancel₀ (b := Real.pi / 2) (by positivity) ?_
    linear_combination hk
  have h2 : ((d : ℕ) : ℤ) - (d' : ℕ) = 4 * k := by exact_mod_cast h1
  have := d.isLt
  have := d'.isLt
  exact Fin.ext (by omega)

/-! ### Straight arcs -/

/-- A straight arc through the origin, from a point to the opposite one. -/
noncomputable def diameter {n : ℕ} {p : Fin n → ℂ} (hp : ∀ d, p d.rev = -p d) (d : Fin n) :
    Path (p d) (p d.rev) where
  toFun t := (1 - 2 * (t : ℝ)) * p d
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by rw [hp]; push_cast; ring

theorem hasDerivAt_diameter (z : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (1 - 2 * (t : ℂ)) * z) (-2 * z) t := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  refine (((hasDerivAt_const t (1 : ℂ)).sub (h.const_mul 2)).mul_const z).congr_deriv ?_
  ring

theorem derivWithin_diameter {n : ℕ} {p : Fin n → ℂ} (hp : ∀ d, p d.rev = -p d) (d : Fin n) {t : ℝ}
    (ht : t ∈ I) : derivWithin (diameter hp d).extend I t = -2 * p d := by
  have h : Set.EqOn (diameter hp d).extend (fun t : ℝ => (1 - 2 * (t : ℂ)) * p d) I := fun t ht => by
    rw [Path.extend_apply _ ht]; rfl
  rw [derivWithin_congr h (h ht)]
  exact (hasDerivAt_diameter _ t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)

theorem contDiffOn_diameter {n : ℕ} {p : Fin n → ℂ} (hp : ∀ d, p d.rev = -p d) (d : Fin n) :
    ContDiffOn ℝ 1 (diameter hp d).extend I := by
  have h : ContDiff ℝ 1 fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
  refine ContDiffOn.congr (ContDiff.contDiffOn (f := fun t : ℝ => (1 - 2 * (t : ℂ)) * p d) ?_)
    fun t ht => by rw [Path.extend_apply _ ht]; rfl
  exact (contDiff_const.sub (contDiff_const.mul h)).mul contDiff_const

end Published3.PlaneArcs
