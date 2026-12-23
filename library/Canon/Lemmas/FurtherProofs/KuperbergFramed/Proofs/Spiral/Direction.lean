/-
The axis of the spiral at a base point.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Spiral.Bowl
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Spiral.Turn

/-!
# The axis of the spiral

Near a base point the normal of the surface, read in the frame, is a field `N` of directions of
three-space which is close to the first coordinate vector and equal to it at the base point only.
On the bowls about the base point the axis of the spiral is this normal below the surface; above the
surface it moves within a short distance to the opposite of the first coordinate vector.  So the
turn about the axis is trivial above the surface.

## Main results

* `FurtherProofs.KuperbergFramed.IsNormalField`: the fields of directions.
* `FurtherProofs.KuperbergFramed.spiralAxis`: the axis.
* `FurtherProofs.KuperbergFramed.hasLocalNumber_spiral`: the number of the turn about the axis.
-/

open Set Filter Module Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- In the ball of radius `3 r` the field `N` consists of unit vectors with positive first
coordinate, and in the plane it is the first coordinate vector at the origin only. -/
structure IsNormalField (N : VecThree → VecThree) (r : ℝ) : Prop where
  pos : 0 < r
  continuousOn : ContinuousOn N (Metric.closedBall 0 (3 * r))
  norm_eq : ∀ y ∈ Metric.closedBall (0 : VecThree) (3 * r), ‖N y‖ = 1
  apply_pos : ∀ y ∈ Metric.closedBall (0 : VecThree) (3 * r), 0 < N y 0
  lastTwo_ne : ∀ y ∈ Metric.closedBall (0 : VecThree) (3 * r), y 2 = 0 → y ≠ 0 → lastTwo (N y) ≠ 0

/-- The nearest point of the solid cylinder of height two. -/
def cylinderPoint (x : VecThree) : VecThree :=
  !₂[x 0 / max 1 ‖planeCoord x‖, x 1 / max 1 ‖planeCoord x‖, max (-1) (min 1 (x 2))]

variable {N : VecThree → VecThree} {r δ : ℝ} {x : VecThree}

/-- The nearest point depends continuously on the point. -/
theorem continuous_cylinderPoint : Continuous cylinderPoint := by
  have h : ∀ x : VecThree, max 1 ‖planeCoord x‖ ≠ 0 := fun x =>
    (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hm : Continuous fun x : VecThree => max 1 ‖planeCoord x‖ :=
    continuous_const.max planeCoord.continuous.norm
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Continuous.div (by fun_prop) hm h
  · exact Continuous.div (by fun_prop) hm h
  · exact continuous_const.max (continuous_const.min (by fun_prop))

/-- The projection of the nearest point. -/
theorem planeCoord_cylinderPoint (x : VecThree) :
    planeCoord (cylinderPoint x) = planeCoord x / (max 1 ‖planeCoord x‖ : ℝ) := by
  apply Complex.ext
  · rw [Complex.div_ofReal_re]
    rfl
  · rw [Complex.div_ofReal_im]
    rfl

/-- The length of the projection. -/
theorem norm_planeCoord_cylinderPoint (x : VecThree) :
    ‖planeCoord (cylinderPoint x)‖ = ‖planeCoord x‖ / max 1 ‖planeCoord x‖ := by
  rw [planeCoord_cylinderPoint, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]

/-- The nearest point is in the cylinder. -/
theorem norm_planeCoord_cylinderPoint_le (x : VecThree) : ‖planeCoord (cylinderPoint x)‖ ≤ 1 := by
  rw [norm_planeCoord_cylinderPoint]
  exact div_le_one_of_le₀ (le_max_right _ _) (zero_le_one.trans (le_max_left _ _))

/-- The nearest point of a point outside is on the cylinder. -/
theorem norm_planeCoord_cylinderPoint_eq (hx : 1 ≤ ‖planeCoord x‖) :
    ‖planeCoord (cylinderPoint x)‖ = 1 := by
  rw [norm_planeCoord_cylinderPoint, max_eq_right hx, div_self (zero_lt_one.trans_le hx).ne']

/-- The points of the cylinder are their own nearest points. -/
theorem cylinderPoint_eq (hx : ‖planeCoord x‖ ≤ 1) (hx2 : |x 2| ≤ 1) : cylinderPoint x = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx2
  ext i
  fin_cases i <;> simp [cylinderPoint, max_eq_left hx, min_eq_right h2, max_eq_right h1]

/-- The bowls of the cylinder are in the ball. -/
theorem bowl_cylinderPoint_mem (hr : 0 < r) (x : VecThree) :
    bowl r (cylinderPoint x) ∈ Metric.closedBall (0 : VecThree) (3 * r) := by
  rw [mem_closedBall_zero_iff]
  refine (norm_bowl_le hr (norm_planeCoord_cylinderPoint_le x)).trans ?_
  have h1 : Real.exp (-cylinderPoint x 2) ≤ Real.exp 1 :=
    Real.exp_le_exp.2 (by simp [cylinderPoint, neg_le])
  have h2 := Real.exp_one_lt_d9
  nlinarith

/-- The normal at the nearest point of the cylinder. -/
def cylinderNormal (N : VecThree → VecThree) (r : ℝ) (x : VecThree) : VecThree :=
  N (bowl r (cylinderPoint x))

/-- The part of the way which the axis has gone. -/
def axisRamp (δ : ℝ) (x : VecThree) : ℝ := max 0 (min 1 (1 - (‖planeCoord x‖ - 1) / δ))

/-- **The axis of the spiral.** -/
def spiralAxis (N : VecThree → VecThree) (r δ : ℝ) (x : VecThree) : VecThree :=
  hopfDir (axisRamp δ x * (1 + cylinderNormal N r x 0) : ℝ) (lastTwo (cylinderNormal N r x))

namespace IsNormalField

/-- The normal depends continuously on the point. -/
theorem continuous_cylinderNormal (hN : IsNormalField N r) : Continuous (cylinderNormal N r) :=
  hN.continuousOn.comp_continuous ((contDiff_bowl r).continuous.comp continuous_cylinderPoint)
    (bowl_cylinderPoint_mem hN.pos)

/-- The normal is a unit vector. -/
theorem norm_cylinderNormal (hN : IsNormalField N r) (x : VecThree) : ‖cylinderNormal N r x‖ = 1 :=
  hN.norm_eq _ (bowl_cylinderPoint_mem hN.pos x)

/-- Its first coordinate is positive. -/
theorem cylinderNormal_apply_pos (hN : IsNormalField N r) (x : VecThree) :
    0 < cylinderNormal N r x 0 :=
  hN.apply_pos _ (bowl_cylinderPoint_mem hN.pos x)

/-- Outside the open cylinder the normal is not the first coordinate vector. -/
theorem lastTwo_cylinderNormal_ne (hN : IsNormalField N r) (hx : 1 ≤ ‖planeCoord x‖) :
    lastTwo (cylinderNormal N r x) ≠ 0 :=
  hN.lastTwo_ne _ (bowl_cylinderPoint_mem hN.pos x)
    (by rw [bowl_apply_two, norm_planeCoord_cylinderPoint_eq hx]; ring) (bowl_ne_zero hN.pos _)

end IsNormalField

/-- Inside the cylinder the axis has not moved. -/
theorem axisRamp_of_le (hδ : 0 < δ) (hx : ‖planeCoord x‖ ≤ 1) : axisRamp δ x = 1 := by
  have h : (‖planeCoord x‖ - 1) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [axisRamp, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- Far from the cylinder the axis has gone the whole way. -/
theorem axisRamp_of_ge (hδ : 0 < δ) (hx : 1 + δ ≤ ‖planeCoord x‖) : axisRamp δ x = 0 := by
  have h : 1 ≤ (‖planeCoord x‖ - 1) / δ := (one_le_div hδ).2 (by linarith)
  exact max_eq_left (min_le_of_right_le (by linarith))

/-- The part is between zero and one. -/
theorem axisRamp_mem (δ : ℝ) (x : VecThree) : axisRamp δ x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

namespace IsNormalField

/-- The homogeneous coordinates of the axis do not vanish. -/
theorem axis_ne (hN : IsNormalField N r) (hδ : 0 < δ) (x : VecThree) :
    ((axisRamp δ x * (1 + cylinderNormal N r x 0) : ℝ) : ℂ) ≠ 0 ∨
      lastTwo (cylinderNormal N r x) ≠ 0 := by
  rcases le_total ‖planeCoord x‖ 1 with h | h
  · left
    rw [axisRamp_of_le hδ h, one_mul, Complex.ofReal_ne_zero]
    linarith [hN.cylinderNormal_apply_pos x]
  · exact Or.inr (hN.lastTwo_cylinderNormal_ne h)

/-- **The axis is a unit vector.** -/
theorem norm_spiralAxis (hN : IsNormalField N r) (hδ : 0 < δ) (x : VecThree) :
    ‖spiralAxis N r δ x‖ = 1 :=
  norm_hopfDir (hN.axis_ne hδ x)

/-- **The axis depends continuously on the point.** -/
theorem continuous_spiralAxis (hN : IsNormalField N r) (hδ : 0 < δ) :
    Continuous (spiralAxis N r δ) := by
  have h1 := hN.continuous_cylinderNormal
  have h2 : Continuous (axisRamp δ) := by
    unfold axisRamp
    have := planeCoord.continuous
    fun_prop
  rw [← continuousOn_univ]
  refine continuousOn_hopfDir (Continuous.continuousOn ?_)
    (continuous_lastTwo.comp h1).continuousOn fun x _ => hN.axis_ne hδ x
  exact Complex.continuous_ofReal.comp (h2.mul (continuous_const.add
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp h1)))

/-- **Below the surface the axis is the normal.** -/
theorem spiralAxis_of_le (hN : IsNormalField N r) (hδ : 0 < δ) (hx : ‖planeCoord x‖ ≤ 1) :
    spiralAxis N r δ x = cylinderNormal N r x := by
  have h1 := hN.cylinderNormal_apply_pos x
  have h2 : ((1 + cylinderNormal N r x 0 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by linarith)
  rw [spiralAxis, axisRamp_of_le hδ hx, one_mul]
  conv_rhs => rw [← hopfDir_one_lastTwo (hN.norm_cylinderNormal x) (by linarith),
    ← hopfDir_mul h2, mul_one, mul_div_cancel₀ _ h2]

/-- **Far above the surface the axis is the opposite of the first coordinate vector.** -/
theorem spiralAxis_of_ge (hN : IsNormalField N r) (hδ : 0 < δ) (hx : 1 + δ ≤ ‖planeCoord x‖) :
    spiralAxis N r δ x = -EuclideanSpace.single 0 1 := by
  rw [spiralAxis, axisRamp_of_ge hδ hx, zero_mul, Complex.ofReal_zero]
  exact hopfDir_zero (hN.lastTwo_cylinderNormal_ne (by linarith))

end IsNormalField

/-- The angle of the spiral: zero on the outer bowls and `π` on the inner ones. -/
def spiralAngle (s : ℝ) : ℝ := Real.pi * max 0 (min 1 (2 - Real.exp (-s)))

/-- The angle is continuous. -/
theorem continuous_spiralAngle : Continuous spiralAngle := by
  unfold spiralAngle
  fun_prop

/-- On the outer bowls nothing is turned. -/
theorem spiralAngle_of_le {s : ℝ} (hs : s ≤ -1) : spiralAngle s = 0 := by
  have h : 2 ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  rw [spiralAngle, max_eq_left (min_le_of_right_le (by linarith)), mul_zero]

/-- On the inner bowls the turn is complete. -/
theorem spiralAngle_of_ge {s : ℝ} (hs : 0 ≤ s) : spiralAngle s = Real.pi := by
  have h : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [spiralAngle, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]

/-- A unit vector with first coordinate one is the first coordinate vector. -/
theorem eq_single_of_apply_zero {u : VecThree} (hu : ‖u‖ = 1) (h : u 0 = 1) :
    u = EuclideanSpace.single 0 1 := by
  have h1 := norm_sq_three u
  rw [hu, h] at h1
  have h4 := sq_nonneg (u 1)
  have h5 := sq_nonneg (u 2)
  have h2 : u 1 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by linarith)
  have h3 : u 2 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by linarith)
  ext i
  fin_cases i <;> simp [h, h2, h3]

namespace IsNormalField

/-- **The number of the spiral.** -/
theorem hasLocalNumber_spiral (hN : IsNormalField N r) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) {w : ℤ}
    (hw : HasWinding (fun z => lastTwo (N (planePoint (r * z)))) w) :
    HasLocalNumber (fun x => rotor (screw (σ * spiralAngle (x 2)) (spiralAxis N r δ x)))
      (4 * (σ * w)) := by
  refine hasLocalNumber_signed_turn hσ continuous_spiralAngle (fun s hs => spiralAngle_of_le hs)
    (fun s hs => spiralAngle_of_ge (by linarith)) (hN.continuous_spiralAxis hδ)
    (hN.norm_spiralAxis hδ) (fun x hx => ?_) (fun x hx h1 => ?_) le_rfl
    (fun x hx => hN.spiralAxis_of_ge hδ (by linarith)) (hw.congr fun z hz => ?_)
  · rw [hN.spiralAxis_of_le hδ hx]
    linarith [hN.cylinderNormal_apply_pos x]
  · refine hN.lastTwo_cylinderNormal_ne hx ((hopfDir_eq_single_iff (hN.axis_ne hδ x)).1 ?_)
    exact eq_single_of_apply_zero (hN.norm_spiralAxis hδ x) h1
  · have hz1 : ‖planeCoord (planePoint z)‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    rw [hN.spiralAxis_of_le hδ hz1.le, cylinderNormal, cylinderPoint_eq hz1.le (by simp)]
    congr 2
    ext i
    fin_cases i
    · simp [bowl_apply, planePoint_apply]
    · simp [bowl_apply, planePoint_apply]
    · exact (bowl_apply_two _ _).trans (by simp [hz1])

end IsNormalField

/-- The axis makes a smaller angle with the normal than with the first coordinate vector. -/
theorem le_inner_hopfDir_sub {n : VecThree} (hn : ‖n‖ = 1) (hn0 : 0 < n 0) (hp : lastTwo n ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Complex.normSq (lastTwo n) ^ 2 / 10 ≤
      inner ℝ (hopfDir (t * (1 + n 0) : ℝ) (lastTwo n)) n -
        hopfDir (t * (1 + n 0) : ℝ) (lastTwo n) 0 := by
  have h1 := norm_sq_three n
  rw [hn] at h1
  have hP : Complex.normSq (lastTwo n) = n 1 ^ 2 + n 2 ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [lastTwo]
    ring
  have hP0 : 0 < Complex.normSq (lastTwo n) := Complex.normSq_pos.2 hp
  set P := Complex.normSq (lastTwo n) with hPdef
  set A := Complex.normSq ((t * (1 + n 0) : ℝ) : ℂ) + P with hA
  have hAeq : A = (t * (1 + n 0)) ^ 2 + P := by
    rw [hA, Complex.normSq_ofReal]
    ring
  have hA0 : 0 < A := by
    rw [hAeq]
    positivity
  have hPn : P = (1 - n 0) * (1 + n 0) := by
    rw [hP]
    linarith
  have e : inner ℝ (hopfDir (t * (1 + n 0) : ℝ) (lastTwo n)) n -
      hopfDir (t * (1 + n 0) : ℝ) (lastTwo n) 0 =
        A⁻¹ * (P * (1 - n 0 + (1 + n 0) * (2 * t - t ^ 2))) := by
    have e1 : hopfDir (t * (1 + n 0) : ℝ) (lastTwo n) = A⁻¹ •
        !₂[(t * (1 + n 0)) ^ 2 - P, 2 * (t * (1 + n 0) * n 1), 2 * (t * (1 + n 0) * n 2)] := by
      rw [hopfDir, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.normSq_ofReal, ← hPdef, hA, Complex.normSq_ofReal, ← sq]
      rfl
    rw [e1, inner_smul_left, PiLp.inner_apply, Fin.sum_univ_three]
    simp
    rw [← mul_sub]
    congr 1
    linear_combination t ^ 2 * (1 + n 0) * hPn - 2 * t * (1 + n 0) * hP
  have hn1 : n 0 < 1 := by
    by_contra! h
    nlinarith
  obtain ⟨ht0, ht1⟩ := ht
  have hA5 : A ≤ 5 := by
    have h2 : t * (1 + n 0) ≤ 2 := by nlinarith
    have h3 : 0 ≤ t * (1 + n 0) := by positivity
    rw [hAeq]
    nlinarith
  rw [e, inv_mul_eq_div, div_le_div_iff₀ (by norm_num) hA0]
  have h4 : P ≤ 2 * (1 - n 0) := by
    rw [hPn]
    nlinarith
  have h5 : P ≤ 2 * (1 - n 0 + (1 + n 0) * (2 * t - t ^ 2)) := by
    have : 0 ≤ (1 + n 0) * (2 * t - t ^ 2) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  have h6 : P ^ 2 * A ≤ P ^ 2 * 5 := mul_le_mul_of_nonneg_left hA5 (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h5 hP0.le]

namespace IsNormalField

/-- **The gap between the axis and the normal** above the surface. -/
theorem exists_gap (hN : IsNormalField N r) : ∃ c > 0, ∀ δ x, 1 ≤ ‖planeCoord x‖ →
    spiralAxis N r δ x 0 + c ≤ inner ℝ (spiralAxis N r δ x) (cylinderNormal N r x) := by
  let K : Set VecThree := {x | ‖planeCoord x‖ = 1 ∧ |x 2| ≤ 1}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded (IsClosed.inter
      (isClosed_eq planeCoord.continuous.norm continuous_const)
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs continuous_const))
      ((Metric.isBounded_closedBall (x := (0 : VecThree)) (r := 2)).subset fun x hx => ?_)
    rw [mem_closedBall_zero_iff]
    refine (abs_le_of_sq_le_sq' ?_ zero_le_two).2
    rw [norm_sq_three, ← norm_planeCoord_sq, hx.1]
    have := sq_le_sq' (abs_le.1 hx.2).1 (abs_le.1 hx.2).2
    linarith
  have hc : Continuous fun x => Complex.normSq (lastTwo (cylinderNormal N r x)) :=
    Complex.continuous_normSq.comp (continuous_lastTwo.comp hN.continuous_cylinderNormal)
  have hne : K.Nonempty := ⟨planePoint 1, norm_one (α := ℂ), by simp⟩
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  have hy0 := Complex.normSq_pos.2 (hN.lastTwo_cylinderNormal_ne hy.1.ge)
  refine ⟨Complex.normSq (lastTwo (cylinderNormal N r y)) ^ 2 / 10, by positivity, fun δ x hx => ?_⟩
  have h1 := le_inner_hopfDir_sub (hN.norm_cylinderNormal x) (hN.cylinderNormal_apply_pos x)
    (hN.lastTwo_cylinderNormal_ne hx) (axisRamp_mem δ x)
  have hcx := norm_planeCoord_cylinderPoint_eq hx
  have hc2 : |cylinderPoint x 2| ≤ 1 := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have h2 : cylinderNormal N r (cylinderPoint x) = cylinderNormal N r x := by
    rw [cylinderNormal, cylinderPoint_eq hcx.le hc2]
    rfl
  have h3 := hmin (show cylinderPoint x ∈ K from ⟨hcx, hc2⟩)
  simp only [mem_ofPred, h2] at h3
  have h4 := pow_le_pow_left₀ hy0.le h3 2
  unfold spiralAxis
  linarith

end IsNormalField

end FurtherProofs.KuperbergFramed

end
