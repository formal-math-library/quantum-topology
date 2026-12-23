/-
Directions of complex numbers, square roots on the circle, and rotations about two axes.
-/
import Canon.Lemmas.InstantonFloer.AxisRotationLoop
import Canon.Lemmas.InstantonFloer.TorusBundleSlice

/-!
# Directions, square roots and rotations

* `InstantonFloer.HopfSingular.phase z`: the direction `z / |z|` of a complex number, `1` for
  `z = 0`; it is continuous off `0`.
* `InstantonFloer.HopfSingular.root w v`: the square root of the point `v ≠ -w²` of the circle that
  lies on the side of `w`; it is continuous in `v`.
* `InstantonFloer.HopfSingular.exchange`: the half-turn of three-space that exchanges the first
  two axes.
* `InstantonFloer.clutchingMap_eq_axisRotation_mul`: the clutching map at `z` is the half-turn
  about the second axis followed by the rotation about the first axis by the angle of `z`.
-/

open Complex Topology

noncomputable section

namespace InstantonFloer

/-! ### Rotations about the first axis -/

/-- The rotations about the first axis multiply as the angles add. -/
theorem axisRotation_mul (z w : Circle) :
    axisRotation (z * w) = axisRotation z * axisRotation w := by
  refine Subtype.ext ?_
  change axisRotationMatrix (z * w) = axisRotationMatrix z * axisRotationMatrix w
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisRotationMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The rotation by the angle zero is the identity. -/
theorem axisRotation_one : axisRotation 1 = 1 := by
  refine Subtype.ext ?_
  change axisRotationMatrix 1 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisRotationMatrix]

/-- The rotation by the opposite angle is the inverse rotation. -/
theorem axisRotation_inv (z : Circle) : axisRotation z⁻¹ = (axisRotation z)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← axisRotation_mul, inv_mul_cancel, axisRotation_one])

/-- The rotation by the angle `π` is the half-turn about the first axis. -/
theorem axisRotation_neg_one : axisRotation (-1) = rotationPi := by
  refine Subtype.ext ?_
  change axisRotationMatrix (-1) = Matrix.diagonal ![1, -1, -1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisRotationMatrix]

/-- The half-turn about the second axis turns a rotation about the first axis into its inverse. -/
theorem axisRotation_mul_halfTurn (z : Circle) :
    axisRotation z * TorusBundle.halfTurn = TorusBundle.halfTurn * axisRotation z⁻¹ := by
  refine Subtype.ext ?_
  change axisRotationMatrix z * Matrix.diagonal ![-1, 1, -1] =
    Matrix.diagonal ![-1, 1, -1] * axisRotationMatrix z⁻¹
  have hr : ((z⁻¹ : Circle) : ℂ).re = (z : ℂ).re := by rw [Circle.coe_inv_eq_conj, conj_re]
  have hi : ((z⁻¹ : Circle) : ℂ).im = -(z : ℂ).im := by rw [Circle.coe_inv_eq_conj, conj_im]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [axisRotationMatrix, hr, hi, -Circle.coe_inv]

namespace HopfSingular

/-- The half-turn of three-space that exchanges the first two axes. -/
def exchange : SO3 :=
  ⟨!![0, 1, 0; 1, 0, 0; 0, 0, -1], Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]),
      by simp [Matrix.det_fin_three]⟩⟩

/-- The exchange of the axes is a half-turn. -/
theorem exchange_mul_exchange : exchange * exchange = 1 := by
  refine Subtype.ext ?_
  change (!![0, 1, 0; 1, 0, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ) *
    !![0, 1, 0; 1, 0, 0; 0, 0, -1] = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The exchange of the axes turns the half-turn about the first axis into the half-turn about the
second. -/
theorem exchange_mul_rotationPi_mul_exchange :
    exchange * rotationPi * exchange = TorusBundle.halfTurn := by
  refine Subtype.ext ?_
  change (!![0, 1, 0; 1, 0, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ) *
    Matrix.diagonal ![1, -1, -1] * !![0, 1, 0; 1, 0, 0; 0, 0, -1] = Matrix.diagonal ![-1, 1, -1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul_diagonal]

/-! ### Directions of complex numbers -/

/-- The direction `z / |z|` of a complex number, `1` for `z = 0`. -/
def phase (z : ℂ) : Circle :=
  Circle.exp z.arg

/-- A complex number is its absolute value times its direction. -/
theorem norm_mul_phase (z : ℂ) : (‖z‖ : ℂ) * phase z = z := by
  rw [phase, Circle.coe_exp, norm_mul_exp_arg_mul_I]

/-- The direction of a nonzero complex number. -/
theorem coe_phase {z : ℂ} (hz : z ≠ 0) : (phase z : ℂ) = z / ‖z‖ := by
  rw [eq_div_iff (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)), mul_comm, norm_mul_phase]

/-- The direction of a point of the circle is the point. -/
theorem phase_coe (v : Circle) : phase v = v :=
  Circle.exp_arg v

/-- A positive multiple of a complex number has the same direction. -/
theorem phase_ofReal_mul {r : ℝ} (hr : 0 < r) (z : ℂ) : phase (r * z) = phase z := by
  rw [phase, phase, arg_real_mul z hr]

/-- The opposite complex number has the opposite direction. -/
theorem phase_neg {z : ℂ} (hz : z ≠ 0) : phase (-z) = -phase z := by
  refine Circle.ext ?_
  rw [Circle.coe_neg, coe_phase hz, coe_phase (neg_ne_zero.2 hz), norm_neg, neg_div]

/-- The direction is continuous off zero. -/
theorem continuousOn_phase : ContinuousOn phase {z | z ≠ 0} := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  refine (continuousOn_id.div (continuous_ofReal.comp continuous_norm).continuousOn
    fun z hz => ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)).congr fun z hz => ?_
  exact coe_phase hz

/-! ### Square roots on the circle -/

/-- The square root of the point `v` of the circle on the side of `w`, for `v ≠ -w²`. -/
def root (w v : Circle) : Circle :=
  phase (w + v * (w : ℂ)⁻¹)

/-- The sum in the direction of which the square root lies is not zero. -/
theorem add_mul_inv_ne_zero {w v : Circle} (h : v ≠ -w ^ 2) : (w : ℂ) + v * (w : ℂ)⁻¹ ≠ 0 := by
  intro h0
  refine h (Circle.ext ?_)
  have hw : (w : ℂ) ≠ 0 := w.coe_ne_zero
  have h1 : (w : ℂ) * w + v = 0 := by
    have := congrArg (· * (w : ℂ)) h0
    simpa [add_mul, mul_assoc, hw] using this
  rw [Circle.coe_neg, Circle.coe_pow, sq]
  linear_combination h1

/-- The square of the square root. -/
theorem root_sq {w v : Circle} (h : v ≠ -w ^ 2) : root w v ^ 2 = v := by
  have h0 := add_mul_inv_ne_zero h
  have hw : (w : ℂ) ≠ 0 := w.coe_ne_zero
  have hv : (v : ℂ) ≠ 0 := v.coe_ne_zero
  refine Circle.ext ?_
  rw [Circle.coe_pow, root, coe_phase h0, div_pow, ← ofReal_pow, ← normSq_eq_norm_sq,
    ← mul_conj, map_add, map_mul, map_inv₀, ← Circle.coe_inv_eq_conj, ← Circle.coe_inv_eq_conj,
    Circle.coe_inv, Circle.coe_inv, inv_inv]
  have h1 : (w : ℂ)⁻¹ + (v : ℂ)⁻¹ * w = (v : ℂ)⁻¹ * (w + v * (w : ℂ)⁻¹) := by
    field_simp
    ring
  rw [h1]
  generalize (w : ℂ) + v * (w : ℂ)⁻¹ = s at h0
  field_simp

/-- The square root on the side of `w` of the square of `w` is `w`. -/
theorem root_self (w : Circle) : root w (w ^ 2) = w := by
  have hw : (w : ℂ) ≠ 0 := w.coe_ne_zero
  have h : (w : ℂ) + ((w ^ 2 : Circle) : ℂ) * (w : ℂ)⁻¹ = (2 : ℝ) * w := by
    rw [Circle.coe_pow]
    field_simp
    push_cast
    ring
  rw [root, h, phase_ofReal_mul two_pos, phase_coe]

/-- The square root on the side of `-w` is the other square root. -/
theorem root_neg {w v : Circle} (h : v ≠ -w ^ 2) : root (-w) v = -root w v := by
  rw [root, root, ← phase_neg (add_mul_inv_ne_zero h), Circle.coe_neg, inv_neg, mul_neg, neg_add]

/-- The square root is continuous. -/
theorem continuousOn_root (w : Circle) : ContinuousOn (root w) {v | v ≠ -w ^ 2} :=
  continuousOn_phase.comp (continuous_const.add
    (continuous_subtype_val.mul continuous_const)).continuousOn fun _ h => add_mul_inv_ne_zero h

/-- Two points of the circle with the same square are equal or opposite. -/
theorem eq_or_eq_neg_of_sq_eq {a b : Circle} (h : a ^ 2 = b ^ 2) : a = b ∨ a = -b := by
  have h2 : (a : ℂ) ^ 2 = (b : ℂ) ^ 2 := by rw [← Circle.coe_pow, ← Circle.coe_pow, h]
  exact (sq_eq_sq_iff_eq_or_eq_neg.1 h2).imp (fun h => Circle.ext h) fun h => Circle.ext h

/-- Near `w` the square root on the side of `w` inverts the squaring map. -/
theorem eventually_root_sq_eq (w : Circle) : ∀ᶠ b in 𝓝 w, root w (b ^ 2) = b := by
  have hw : w ^ 2 ≠ -w ^ 2 := fun h => Circle.neg_ne_self _ h.symm
  have hc : ContinuousAt (fun b : Circle => root w (b ^ 2) * b⁻¹) w :=
    (ContinuousAt.comp (f := fun b : Circle => b ^ 2)
      ((continuousOn_root w).continuousAt (isOpen_ne.mem_nhds hw))
      (continuous_pow 2).continuousAt).mul continuousAt_id.inv
  have h1 : root w (w ^ 2) * w⁻¹ ≠ -1 := by
    rw [root_self, mul_inv_cancel]
    exact fun h => Circle.neg_ne_self 1 h.symm
  filter_upwards [hc.eventually_ne h1,
    (continuous_pow 2).continuousAt.eventually_ne hw] with b hb hbw
  refine (eq_or_eq_neg_of_sq_eq (root_sq hbw)).resolve_right fun h => hb ?_
  rw [h, neg_mul, mul_inv_cancel]

/-- A square root of a point of the circle, which does not depend continuously on the point. -/
def half (v : Circle) : Circle :=
  Circle.exp ((v : ℂ).arg / 2)

/-- The square of the square root. -/
theorem half_sq (v : Circle) : half v ^ 2 = v := by
  rw [half, ← Circle.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    Circle.exp_arg]

end HopfSingular

/-- **The clutching map and rotations.**  The clutching map at `z` is the half-turn about the second
axis followed by the rotation about the first axis by the angle of `z`. -/
theorem clutchingMap_eq_axisRotation_mul (z : ℂ) :
    clutchingMap z = axisRotation (HopfSingular.phase z) * TorusBundle.halfTurn := by
  refine Subtype.ext ?_
  have hr : ((HopfSingular.phase z : Circle) : ℂ).re = Real.cos z.arg := by
    rw [HopfSingular.phase, Circle.coe_exp, exp_ofReal_mul_I_re]
  have hi : ((HopfSingular.phase z : Circle) : ℂ).im = Real.sin z.arg := by
    rw [HopfSingular.phase, Circle.coe_exp, exp_ofReal_mul_I_im]
  change _ = axisRotationMatrix (HopfSingular.phase z) * Matrix.diagonal ![-1, 1, -1]
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [clutchingMap, axisRotationMatrix, hr, hi]

end InstantonFloer
