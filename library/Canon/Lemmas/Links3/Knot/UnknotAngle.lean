/-
The angle around the unknot, and the number of turns of a loop around it.
-/
import Canon.Diagram.Projection
import Canon.Knot.Complement
import Canon.Knot.Standard
import Canon.Lemmas.FundamentalGroup.Circle

/-!
# Turns around the unknot

The complement of the unit circle of the plane `z = 0` has a map to the unit circle, the direction
of the number `z + i (ρ - 1)`, `ρ` being the distance from the vertical axis.  The angle of this
number is the angle around the circle, counted from the upward direction towards the outward one.
So it makes one positive turn along a small loop that links the circle, run counterclockwise, by the
right-hand rule.

* `Published3.unknotTurns`: the number of turns of a loop around the unknot, a homomorphism from the
  group of the unknot to the integers.
* `Published3.HasAngle`: the angles at the two ends of a path, for a continuous choice of the angle.
-/

open scoped Manifold unitInterval
open Diagram Real

noncomputable section

namespace Published3

/-- The number `z + i (ρ - 1)` of a point, `ρ` being its distance from the vertical axis. -/
def unknotNumber (p : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨p 2, √(p 0 ^ 2 + p 1 ^ 2) - 1⟩

/-- A point of the unit circle has an angle. -/
theorem exists_cos_eq_sin_eq {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ∃ t, cos t = a ∧ sin t = b := by
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, sqrt_eq_one]
    linarith
  refine ⟨Complex.arg ⟨a, b⟩, ?_, ?_⟩
  · rw [Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hn]; norm_num)), hn, div_one]
  · rw [Complex.sin_arg, hn, div_one]

/-- The number of a point off the unknot is not zero. -/
theorem unknotNumber_ne_zero (p : Knot.unknot.complement) : unknotNumber p ≠ 0 := by
  intro h
  have h0 : p.1 2 = 0 := congrArg Complex.re h
  have h1 : √(p.1 0 ^ 2 + p.1 1 ^ 2) - 1 = 0 := congrArg Complex.im h
  obtain ⟨t, h2, h3⟩ := exists_cos_eq_sin_eq (by rwa [sub_eq_zero, sqrt_eq_one] at h1)
  refine (Knot.unknot.mem_complement p.1).1 p.2 0 t ?_
  ext k
  fin_cases k
  exacts [h2, h3, h0.symm]

/-- The number of a point depends continuously on it. -/
theorem continuous_unknotNumber : Continuous unknotNumber := by
  refine (Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun p : EuclideanSpace ℝ (Fin 3) => (p 2, √(p 0 ^ 2 + p 1 ^ 2) - 1)) ?_)
  fun_prop

/-- The direction of the number of a point off the unknot, a map to the unit circle. -/
def unknotPhase : C(Knot.unknot.complement, Circle) where
  toFun p := ⟨unknotNumber p / ‖unknotNumber p‖, by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.2 (unknotNumber_ne_zero p))⟩
  continuous_toFun := by
    have h : Continuous fun p : Knot.unknot.complement => unknotNumber p :=
      continuous_unknotNumber.comp continuous_subtype_val
    exact (h.div (Complex.continuous_ofReal.comp h.norm) fun p =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (unknotNumber_ne_zero p))).subtype_mk _

/-- The number of turns of a loop around the unknot. -/
def unknotTurns (x : Knot.unknot.complement) :
    FundamentalGroup Knot.unknot.complement x →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv (unknotPhase x)).toMonoidHom.comp
    (FundamentalGroup.map unknotPhase x)

/-- Along the path `γ` the angle around the unknot can be followed from `α` to `β`. -/
def HasAngle {p q : Knot.unknot.complement} (γ : Path p q) (α β : ℝ) : Prop :=
  ∃ θ : Path α β, ∀ s, Circle.exp (θ s) = unknotPhase (γ s)

namespace HasAngle

variable {p q r : Knot.unknot.complement} {γ : Path p q} {α β : ℝ}

/-- The angle can be followed along a composite path. -/
theorem trans (h : HasAngle γ α β) {γ' : Path q r} {δ : ℝ} (h' : HasAngle γ' β δ) :
    HasAngle (γ.trans γ') α δ := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨θ', hθ'⟩ := h'
  refine ⟨θ.trans θ', fun s => ?_⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hθ _
  · exact hθ' _

/-- The angle is defined up to multiples of `2π`. -/
theorem add_int_mul (h : HasAngle γ α β) (k : ℤ) :
    HasAngle γ (α + k * (2 * π)) (β + k * (2 * π)) := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨θ.map (f := fun a => a + k * (2 * π)) (by fun_prop), fun s => ?_⟩
  rw [← hθ s]
  simp [Circle.exp_add]

/-- A loop along which the angle grows by `2π k` makes `k` turns. -/
theorem unknotTurns_eq {γ : Path p p} {k : ℤ} (h : HasAngle γ α (α + k * (2 * π))) :
    unknotTurns p (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k := by
  obtain ⟨θ, hθ⟩ := h
  exact (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map unknotPhase.continuous)
    ⟨θ, θ.continuous⟩ hθ k).2 (by simp)

/-- The angle of a direction whose argument is known. -/
theorem exp_eq_unknotPhase (p : Knot.unknot.complement) {a : ℝ}
    (h : unknotNumber p = ‖unknotNumber p‖ * Complex.exp (a * Complex.I)) :
    Circle.exp a = unknotPhase p := by
  refine Subtype.ext ?_
  show (Circle.exp a : ℂ) = unknotNumber p / ‖unknotNumber p‖
  rw [Circle.coe_exp, eq_div_iff (Complex.ofReal_ne_zero.2
    (norm_ne_zero_iff.2 (unknotNumber_ne_zero p))), mul_comm]
  exact h.symm

/-- Along a path that never passes under the unknot the angle is the principal argument. -/
theorem of_mem_slitPlane (γ : Path p q) (h : ∀ s, unknotNumber (γ s) ∈ Complex.slitPlane) :
    HasAngle γ (unknotNumber p).arg (unknotNumber q).arg := by
  have hc : Continuous fun s => unknotNumber (γ s) :=
    continuous_unknotNumber.comp (continuous_subtype_val.comp γ.continuous)
  refine ⟨{ toFun := fun s => (unknotNumber (γ s)).arg
            continuous_toFun := continuous_iff_continuousAt.2 fun s =>
              ContinuousAt.comp (f := fun s => unknotNumber (γ s)) (g := Complex.arg)
                (Complex.continuousAt_arg (h s)) hc.continuousAt
            source' := by simp
            target' := by simp }, fun s => exp_eq_unknotPhase _ ?_⟩
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

/-- Along a path below the plane of the unknot the angle is measured from the downward direction. -/
theorem of_neg (γ : Path p q) (h : ∀ s, (γ s : EuclideanSpace ℝ (Fin 3)) 2 < 0) :
    HasAngle γ ((-unknotNumber p).arg + π) ((-unknotNumber q).arg + π) := by
  have h' : ∀ s, -unknotNumber (γ s) ∈ Complex.slitPlane := fun s => Or.inl (by
    simpa [unknotNumber] using h s)
  have hc : Continuous fun s => -unknotNumber (γ s) :=
    (continuous_unknotNumber.comp (continuous_subtype_val.comp γ.continuous)).neg
  have hc' : Continuous fun s => (-unknotNumber (γ s)).arg := continuous_iff_continuousAt.2 fun s =>
    ContinuousAt.comp (f := fun s => -unknotNumber (γ s)) (g := Complex.arg)
      (Complex.continuousAt_arg (h' s)) hc.continuousAt
  refine ⟨{ toFun := fun s => (-unknotNumber (γ s)).arg + π
            continuous_toFun := hc'.add continuous_const
            source' := by simp
            target' := by simp }, fun s => exp_eq_unknotPhase _ ?_⟩
  have h1 := Complex.norm_mul_exp_arg_mul_I (-unknotNumber (γ s))
  rw [norm_neg] at h1
  show unknotNumber (γ s) = ‖unknotNumber (γ s)‖ *
    Complex.exp (((-unknotNumber (γ s)).arg + π : ℝ) * Complex.I)
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, mul_neg, h1,
    neg_neg]

/-- The angle can be followed backwards. -/
theorem symm (h : HasAngle γ α β) : HasAngle γ.symm β α := by
  obtain ⟨θ, hθ⟩ := h
  exact ⟨θ.symm, fun s => hθ _⟩

end HasAngle

/-! ### A loop around the unknot -/

/-- The point over the plane point with the polar coordinates `r`, `t`, at the height `h`. -/
def polarPoint (t r h : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[r * cos t, r * sin t, h]

/-- A point off the plane of the unknot is in its complement. -/
theorem mem_complement_of_ne_zero {p : EuclideanSpace ℝ (Fin 3)} (h : p 2 ≠ 0) :
    p ∈ Knot.unknot.complement := by
  rw [Knot.unknot.mem_complement]
  rintro i t rfl
  exact h rfl

/-- The number of a point with a positive polar radius. -/
theorem unknotNumber_polarPoint (t h : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    unknotNumber (polarPoint t r h) = ⟨h, r - 1⟩ := by
  have h1 : (r * cos t) ^ 2 + (r * sin t) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * sin_sq_add_cos_sq t
  refine Complex.ext rfl ?_
  show √((r * cos t) ^ 2 + (r * sin t) ^ 2) - 1 = r - 1
  rw [h1, sqrt_sq hr]

/-- A point whose number is not zero lies off the unknot. -/
theorem mem_complement_of_unknotNumber {p : EuclideanSpace ℝ (Fin 3)} (h : unknotNumber p ≠ 0) :
    p ∈ Knot.unknot.complement := by
  rw [Knot.unknot.mem_complement]
  rintro i t rfl
  refine h (Complex.ext rfl ?_)
  show √(cos t ^ 2 + sin t ^ 2) - 1 = 0
  rw [cos_sq_add_sin_sq, sqrt_one, sub_self]

/-- The point at the height `h` outside the unit circle where an arrow across the circle begins. -/
def outerPoint (t h : ℝ) (hh : h ≠ 0) : Knot.unknot.complement :=
  ⟨polarPoint t 2 h, mem_complement_of_ne_zero (by simpa [polarPoint])⟩

/-- The point at the height `h` inside the unit circle where an arrow across the circle ends. -/
def innerPoint (t h : ℝ) (hh : h ≠ 0) : Knot.unknot.complement :=
  ⟨polarPoint t (1 / 2) h, mem_complement_of_ne_zero (by simpa [polarPoint])⟩

/-- The straight path across the unit circle at the height `h`, from outside to inside. -/
def levelPath (t h : ℝ) (hh : h ≠ 0) : Path (outerPoint t h hh) (innerPoint t h hh) where
  toFun s := ⟨polarPoint t (2 - 3 / 2 * s) h, mem_complement_of_ne_zero (by simpa [polarPoint])⟩
  continuous_toFun := by
    unfold polarPoint
    fun_prop
  source' := by simp [outerPoint]
  target' := Subtype.ext (by norm_num [innerPoint])

section LevelPath

variable (t : ℝ) {h : ℝ} (hh : h ≠ 0)

/-- The straight arrow between the ends of the path across the unit circle. -/
theorem lineMap_outerPoint_innerPoint (s : ℝ) :
    AffineMap.lineMap (outerPoint t h hh).1 (innerPoint t h hh).1 s =
      polarPoint t (2 - 3 / 2 * s) h := by
  ext k
  fin_cases k <;> simp [AffineMap.lineMap_apply, outerPoint, innerPoint, polarPoint] <;> ring

/-- All points of the path across the unit circle have the same height. -/
theorem levelPath_height (s : I) : (levelPath t h hh s : EuclideanSpace ℝ (Fin 3)) 2 = h := rfl

/-- The path across the unit circle is the straight one between its ends. -/
theorem coe_levelPath (s : I) : (levelPath t h hh s : EuclideanSpace ℝ (Fin 3)) =
    AffineMap.lineMap (outerPoint t h hh).1 (innerPoint t h hh).1 (s : ℝ) :=
  (lineMap_outerPoint_innerPoint t hh s).symm

/-- The arrow across the unit circle has an inner point on the vertical line through the point of
the circle with the parameter `t`. -/
theorem exists_vertProj_lineMap_eq : ∃ s ∈ Set.Ioo (0 : ℝ) 1,
    vertProj (AffineMap.lineMap (outerPoint t h hh).1 (innerPoint t h hh).1 s) =
      vertProj (Knot.unknot 0 t) ∧
    AffineMap.lineMap (outerPoint t h hh).1 (innerPoint t h hh).1 s 2 = h := by
  refine ⟨2 / 3, by norm_num, ?_, ?_⟩
  · rw [lineMap_outerPoint_innerPoint]
    ext k
    fin_cases k
    · show (2 - 3 / 2 * (2 / 3)) * cos t = cos t
      ring
    · show (2 - 3 / 2 * (2 / 3)) * sin t = sin t
      ring
  · rw [lineMap_outerPoint_innerPoint]
    rfl

/-- No other point of the unit circle lies on a vertical line through the arrow. -/
theorem eq_of_vertProj_eq_lineMap {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {j : Fin 1} {u : ℝ}
    (hu : vertProj (Knot.unknot j u) =
      vertProj (AffineMap.lineMap (outerPoint t h hh).1 (innerPoint t h hh).1 s)) :
    Knot.unknot j u = Knot.unknot 0 t := by
  rw [lineMap_outerPoint_innerPoint] at hu
  have h0 : cos u = (2 - 3 / 2 * s) * cos t := congrArg (fun v => v 0) hu
  have h1 : sin u = (2 - 3 / 2 * s) * sin t := congrArg (fun v => v 1) hu
  have h2 : (2 - 3 / 2 * s) ^ 2 = 1 := by
    have h3 := sin_sq_add_cos_sq u
    rw [h0, h1] at h3
    linear_combination h3 - (2 - 3 / 2 * s) ^ 2 * sin_sq_add_cos_sq t
  have h3 : 2 - 3 / 2 * s = 1 := by nlinarith [hs.2]
  rw [h3, one_mul] at h0 h1
  ext k
  fin_cases k
  exacts [h0, h1, rfl]

/-- The arrow across the unit circle, run counterclockwise, goes from right to left. -/
theorem planeDet_innerPoint_sub_outerPoint : planeDet (vertProj (deriv (Knot.unknot 0) t))
    (vertProj ((innerPoint t h hh).1 - (outerPoint t h hh).1)) = 3 / 2 := by
  rw [show deriv (Knot.unknot 0) t = !₂[-sin t, cos t, 0] from
    (Knot.hasDerivAt_unknotCurve t).deriv]
  simp [planeDet, vertProj, innerPoint, outerPoint, polarPoint]
  linear_combination 3 / 2 * sin_sq_add_cos_sq t

end LevelPath

/-- The points of the path over the unit circle never lie under the circle. -/
theorem unknotNumber_overPath_mem (t : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    unknotNumber (polarPoint t (1 / 2 + 3 / 2 * s) (8 * s * (1 - s) - 1)) ∈ Complex.slitPlane := by
  rw [unknotNumber_polarPoint t _ (by linarith [hs.1])]
  by_cases h : s = 1 / 3
  · left
    rw [h]
    norm_num
  · right
    show 1 / 2 + 3 / 2 * s - 1 ≠ 0
    contrapose! h
    linarith

/-- The path over the unit circle, from inside to outside, between points at the depth `1`. -/
def overPath (t : ℝ) :
    Path (innerPoint t (-1) (by norm_num)) (outerPoint t (-1) (by norm_num)) where
  toFun s := ⟨polarPoint t (1 / 2 + 3 / 2 * s) (8 * s * (1 - s) - 1),
    mem_complement_of_unknotNumber
      (Complex.slitPlane_ne_zero (unknotNumber_overPath_mem t s.2))⟩
  continuous_toFun := by
    unfold polarPoint
    fun_prop
  source' := Subtype.ext (by norm_num [innerPoint])
  target' := Subtype.ext (by norm_num [outerPoint])

/-- Along the path over the unit circle the angle is the principal argument. -/
theorem hasAngle_overPath (t : ℝ) : HasAngle (overPath t)
    (unknotNumber (innerPoint t (-1) (by norm_num))).arg
    (unknotNumber (outerPoint t (-1) (by norm_num))).arg :=
  HasAngle.of_mem_slitPlane _ fun s => unknotNumber_overPath_mem t s.2

/-- Along the straight path under the unit circle, from outside to inside, the angle grows past the
downward direction. -/
theorem hasAngle_levelPath (t : ℝ) : HasAngle (levelPath t (-1) (by norm_num))
    (unknotNumber (outerPoint t (-1) (by norm_num))).arg
    ((unknotNumber (innerPoint t (-1) (by norm_num))).arg + (1 : ℤ) * (2 * π)) := by
  have h := HasAngle.of_neg (levelPath t (-1) (by norm_num))
    fun s => by simp [levelPath, polarPoint]
  have h1 : unknotNumber (outerPoint t (-1) (by norm_num)) = ⟨-1, 1⟩ := by
    refine (unknotNumber_polarPoint t (-1) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    norm_num
  have h2 : unknotNumber (innerPoint t (-1) (by norm_num)) = ⟨-1, -1 / 2⟩ := by
    refine (unknotNumber_polarPoint t (-1) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
    norm_num
  rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by rw [h1]; norm_num),
    Complex.arg_neg_eq_arg_add_pi_of_im_neg (by rw [h2]; norm_num)] at h
  convert h using 1 <;> push_cast <;> ring

/-- A loop that runs out and back on one path makes no turn. -/
theorem unknotTurns_trans_symm {p q : Knot.unknot.complement} (γ : Path p q) : unknotTurns p
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((Path.refl p).trans (γ.trans γ.symm)))) = 1 := by
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
  exact map_one _

end Published3
