/-
Loops in the torus without two points.
-/
import Canon.FurtherTheory.LagrangianFloer.TorusSum
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.Quadrangle
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# The torus without two points

In the torus without the points `(1, 1)` and `(-1, -1)`, take the loops `α` and `β` along the two
factors through the point `(i, i)`, and a loop `δ` around `(1, 1)`.  Then `δ [α, β]` is a loop around
`(-1, -1)`.
-/

open Complex Set Topology unitInterval CategoryTheory FundamentalGroup

noncomputable section

namespace FurtherTheory.LagrangianFloer.TorusSum

/-- The torus without the points `(1, 1)` and `(-1, -1)`. -/
abbrev grid : Set (Circle × Circle) := {p | p ≠ 1 ∧ p ≠ -1}

/-- The point `i` of the circle. -/
def corner : Circle := Circle.exp (2 * Real.arctan 1)

theorem coe_corner : (corner : ℂ) = Complex.I := by
  rw [corner, Circle.coe_exp, Real.arctan_one, show 2 * (Real.pi / 4) = Real.pi / 2 by ring]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

theorem neg_corner : -corner = Circle.exp (2 * Real.arctan (-1)) := by
  refine Circle.ext ?_
  rw [Circle.coe_neg, coe_corner, Real.arctan_neg, Real.arctan_one, mul_neg, Circle.exp_neg,
    Circle.coe_inv, Circle.coe_exp, show 2 * (Real.pi / 4) = Real.pi / 2 by ring]
  push_cast
  rw [Complex.exp_pi_div_two_mul_I, Complex.inv_I]

theorem corner_ne : corner ≠ 1 ∧ corner ≠ -1 := by
  constructor <;> intro h <;> have := congrArg (fun a : Circle => (a : ℂ).im) h <;>
    simp [coe_corner] at this

theorem neg_corner_ne : -corner ≠ 1 ∧ -corner ≠ -1 :=
  ⟨fun h => corner_ne.2 (neg_eq_iff_eq_neg.1 h), fun h => corner_ne.1 (neg_inj.1 h)⟩

/-- The half of the circle from `i` to `-i` through `1`. -/
def rightHalf : Path corner (-corner) where
  toFun t := Circle.exp (2 * Real.arctan (1 - 2 * t))
  continuous_toFun := by fun_prop
  source' := by simp [corner]
  target' := by simp [neg_corner]; norm_num

/-- The half of the circle from `i` to `-i` through `-1`. -/
def leftHalf : Path corner (-corner) where
  toFun t := -Circle.exp (2 * Real.arctan (2 * t - 1))
  continuous_toFun := by fun_prop
  source' := by simp only [Set.Icc.coe_zero, mul_zero, zero_sub, ← neg_corner, neg_neg]
  target' := by simp [corner]; norm_num

/-- The loop at `i` once around the circle. -/
def fullCircle : Path corner corner := leftHalf.trans rightHalf.symm

/-- The circle along the first factor over a point `y` of the second. -/
def row (y : Circle) (hy : y ≠ 1 ∧ y ≠ -1) : C(Circle, grid) where
  toFun x := ⟨(x, y), fun h => hy.1 (congrArg Prod.snd h), fun h => hy.2 (congrArg Prod.snd h)⟩
  continuous_toFun := by fun_prop

/-- The circle along the second factor over a point `x` of the first. -/
def column (x : Circle) (hx : x ≠ 1 ∧ x ≠ -1) : C(Circle, grid) where
  toFun y := ⟨(x, y), fun h => hx.1 (congrArg Prod.fst h), fun h => hx.2 (congrArg Prod.fst h)⟩
  continuous_toFun := by fun_prop

/-- The point `(i, i)`. -/
def gridBase : grid := ⟨(corner, corner), fun h => corner_ne.1 (congrArg Prod.fst h),
  fun h => corner_ne.2 (congrArg Prod.fst h)⟩

/-- The loop along the first factor through `(i, i)`. -/
def rowLoop : Path gridBase gridBase :=
  fullCircle.map (row corner corner_ne).continuous

/-- The loop along the second factor through `(i, i)`. -/
def columnLoop : Path gridBase gridBase :=
  fullCircle.map (column corner corner_ne).continuous

/-- The ball around `(1, 1)` without its centre. -/
def nearOne : C({z : ℂ // z ≠ 0}, grid) where
  toFun z := ⟨(torusBall (z, 0)).1, fun h => z.2 (eq_zero_of_torusBall h), torusBall_ne _⟩
  continuous_toFun := by unfold torusBall; fun_prop

/-- The ball around `(-1, -1)` without its centre. -/
def nearNegOne : C({z : ℂ // z ≠ 0}, grid) where
  toFun z := ⟨-(torusBall (z, 0)).1, fun h => torusBall_ne _ (neg_eq_iff_eq_neg.1 h),
    fun h => z.2 (eq_zero_of_torusBall (neg_inj.1 h))⟩
  continuous_toFun := by unfold torusBall; fun_prop

theorem linearIndependent_of_ne {a b c d : ℝ} (h : a * d - b * c ≠ 0) :
    LinearIndependent ℝ ![(⟨a, b⟩ : ℂ), ⟨c, d⟩] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 : s * a + t * c = 0 := by simpa using congrArg Complex.re hst
  have h2 : s * b + t * d = 0 := by simpa using congrArg Complex.im hst
  constructor
  · exact (mul_eq_zero.1 (show s * (a * d - b * c) = 0 by linear_combination d * h1 - c * h2)
      ).resolve_right h
  · exact (mul_eq_zero.1 (show t * (a * d - b * c) = 0 by linear_combination a * h2 - b * h1)
      ).resolve_right h

/-- A vector of the plane, away from the origin. -/
abbrev vec (a b : ℝ) (h : (⟨a, b⟩ : ℂ) ≠ 0) : {z : ℂ // z ≠ 0} := ⟨⟨a, b⟩, h⟩

theorem vec_ne {a : ℝ} (h : a ≠ 0) (b : ℝ) : (⟨a, b⟩ : ℂ) ≠ 0 := fun h' => h (congrArg Complex.re h')

/-- The loop at `1 + i` around `0`, counterclockwise. -/
def cornerTurn : Path (vec 1 1 (vec_ne one_ne_zero _)) (vec 1 1 (vec_ne one_ne_zero _)) :=
  Path.turn (⟨1, 1⟩ : ℂ) ⟨-1, 1⟩ (linearIndependent_of_ne (by norm_num))

/-- The loop at `(i, i)` around `(1, 1)`, counterclockwise. -/
def centreLoop : Path gridBase gridBase where
  toFun t := nearOne (cornerTurn t)
  continuous_toFun := by fun_prop
  source' := by rw [Path.source]; rfl
  target' := by rw [Path.target]; rfl

/-- The loop at `(i, i)` around `(-1, -1)`, clockwise. -/
def outerLoop : Path gridBase gridBase where
  toFun t := nearNegOne (Path.turn (⟨-1, -1⟩ : ℂ) ⟨-1, 1⟩ (linearIndependent_of_ne (by norm_num)) t)
  continuous_toFun := by fun_prop
  source' := by
    rw [Path.source]
    refine Subtype.ext ?_
    show -(Circle.exp (2 * Real.arctan (-1)), Circle.exp (2 * Real.arctan (-1))) = (corner, corner)
    rw [← neg_corner, Prod.neg_mk, neg_neg]
  target' := by
    rw [Path.target]
    refine Subtype.ext ?_
    show -(Circle.exp (2 * Real.arctan (-1)), Circle.exp (2 * Real.arctan (-1))) = (corner, corner)
    rw [← neg_corner, Prod.neg_mk, neg_neg]

theorem re_side {v w : {z : ℂ // z ≠ 0}} (hw : LinearIndependent ℝ ![v.1, w.1]) (t : I) :
    (Path.side hw t).1.re = (1 - t) * v.1.re + t * w.1.re := by
  simp [Path.side_apply]

theorem im_side {v w : {z : ℂ // z ≠ 0}} (hw : LinearIndependent ℝ ![v.1, w.1]) (t : I) :
    (Path.side hw t).1.im = (1 - t) * v.1.im + t * w.1.im := by
  simp [Path.side_apply]

theorem nearOne_side {v w : {z : ℂ // z ≠ 0}} (hw : LinearIndependent ℝ ![v.1, w.1]) (t : I)
    {x y : ℝ} (hx : (1 - t) * v.1.re + t * w.1.re = x) (hy : (1 - t) * v.1.im + t * w.1.im = y) :
    (nearOne (Path.side hw t)).1 = (Circle.exp (2 * Real.arctan x), Circle.exp (2 * Real.arctan y)) := by
  rw [← hx, ← hy, ← re_side hw, ← im_side hw]
  rfl

theorem nearNegOne_side {v w : {z : ℂ // z ≠ 0}} (hw : LinearIndependent ℝ ![v.1, w.1]) (t : I)
    {x y : ℝ} (hx : (1 - t) * v.1.re + t * w.1.re = x) (hy : (1 - t) * v.1.im + t * w.1.im = y) :
    (nearNegOne (Path.side hw t)).1 =
      (-Circle.exp (2 * Real.arctan x), -Circle.exp (2 * Real.arctan y)) := by
  rw [← hx, ← hy, ← re_side hw, ← im_side hw]
  rfl

theorem centreLoop_homotopic : centreLoop.Homotopic
    (((rightHalf.map (row corner corner_ne).continuous).trans
        (rightHalf.map (column (-corner) neg_corner_ne).continuous)).trans
      ((rightHalf.map (row (-corner) neg_corner_ne).continuous).symm.trans
        (rightHalf.map (column corner corner_ne).continuous).symm)) := by
  have h := (Path.turn_homotopic_sides (v := vec 1 1 (vec_ne one_ne_zero _))
    (w := vec (-1) 1 (vec_ne (by norm_num) _)) (v' := vec (-1) (-1) (vec_ne (by norm_num) _))
    (w' := vec 1 (-1) (vec_ne one_ne_zero _)) (linearIndependent_of_ne (by norm_num))
    (linearIndependent_of_ne (by norm_num)) (linearIndependent_of_ne (by norm_num))
    (linearIndependent_of_ne (by norm_num)) (Complex.ext rfl rfl)
    (Complex.ext (by simp) rfl)).map nearOne
  refine Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => ?_) h
  rw [Path.map_trans, Path.map_trans, Path.map_trans]
  refine Path.trans_apply_congr (Path.trans_apply_congr (fun t => ?_) fun t => ?_)
    (Path.trans_apply_congr (fun t => ?_) fun t => ?_) t
  · exact Subtype.ext (nearOne_side _ t (x := 1 - 2 * t) (y := 1) (by ring_nf) (by ring_nf)).symm
  · exact Subtype.ext ((nearOne_side _ t (x := -1) (y := 1 - 2 * t) (by ring_nf) (by ring_nf)).trans
      (by rw [← neg_corner]; rfl)).symm
  · exact Subtype.ext ((nearOne_side _ t (x := 1 - 2 * (1 - t)) (y := -1) (by ring_nf)
      (by ring_nf)).trans (by rw [← neg_corner]; rfl)).symm
  · exact Subtype.ext (nearOne_side _ t (x := 1) (y := 1 - 2 * (1 - t)) (by ring_nf)
      (by ring_nf)).symm

theorem outerLoop_homotopic : outerLoop.Homotopic
    (((leftHalf.map (column corner corner_ne).continuous).trans
        (leftHalf.map (row (-corner) neg_corner_ne).continuous)).trans
      ((leftHalf.map (column (-corner) neg_corner_ne).continuous).symm.trans
        (leftHalf.map (row corner corner_ne).continuous).symm)) := by
  have h := (Path.turn_homotopic_sides (v := vec (-1) (-1) (vec_ne (by norm_num) _))
    (w := vec (-1) 1 (vec_ne (by norm_num) _)) (v' := vec 1 1 (vec_ne one_ne_zero _))
    (w' := vec 1 (-1) (vec_ne one_ne_zero _)) (linearIndependent_of_ne (by norm_num))
    (linearIndependent_of_ne (by norm_num)) (linearIndependent_of_ne (by norm_num))
    (linearIndependent_of_ne (by norm_num)) (Complex.ext (by simp) (by simp))
    (Complex.ext (by simp) rfl)).map nearNegOne
  refine Path.Homotopic.of_forall_eq ?_ (fun t => ?_) h
  · exact fun t => rfl
  rw [Path.map_trans, Path.map_trans, Path.map_trans]
  refine Path.trans_apply_congr (Path.trans_apply_congr (fun t => ?_) fun t => ?_)
    (Path.trans_apply_congr (fun t => ?_) fun t => ?_) t
  · exact Subtype.ext ((nearNegOne_side _ t (x := -1) (y := 2 * t - 1) (by ring_nf)
      (by ring_nf)).trans (by rw [← neg_corner, neg_neg]; rfl)).symm
  · exact Subtype.ext (nearNegOne_side _ t (x := 2 * t - 1) (y := 1) (by ring_nf) (by ring_nf)).symm
  · exact Subtype.ext (nearNegOne_side _ t (x := 1) (y := 2 * (1 - t) - 1) (by ring_nf)
      (by ring_nf)).symm
  · exact Subtype.ext ((nearNegOne_side _ t (x := 2 * (1 - t) - 1) (y := -1) (by ring_nf)
      (by ring_nf)).trans (by rw [← neg_corner, neg_neg]; rfl)).symm

/-- The right half of the circle avoids `-1`, and the left half avoids `1`. -/
theorem rightHalf_ne (t : I) : rightHalf t ≠ -1 := fun h =>
  torusBall_ne ((⟨1 - 2 * t, 1 - 2 * t⟩ : ℂ), 0) (Prod.ext h h)

theorem leftHalf_ne (t : I) : leftHalf t ≠ 1 := fun h =>
  torusBall_ne ((⟨2 * t - 1, 2 * t - 1⟩ : ℂ), 0) (Prod.ext (neg_eq_iff_eq_neg.1 h)
    (neg_eq_iff_eq_neg.1 h))

/-- The two ways around the square over the left half and the right half. -/
theorem square_left_right :
    ((leftHalf.map (row corner corner_ne).continuous).trans
      (rightHalf.map (column (-corner) neg_corner_ne).continuous)).Homotopic
    ((rightHalf.map (column corner corner_ne).continuous).trans
      (leftHalf.map (row (-corner) neg_corner_ne).continuous)) :=
  let G : C(I × I, grid) := ⟨fun z => ⟨(leftHalf z.1, rightHalf z.2),
    fun h => leftHalf_ne _ (congrArg Prod.fst h), fun h => rightHalf_ne _ (congrArg Prod.snd h)⟩,
    by fun_prop⟩
  Path.Homotopic.of_square G _ _ _ _
    (fun s => Subtype.ext (Prod.ext rfl rightHalf.source.symm))
    (fun s => Subtype.ext (Prod.ext leftHalf.target.symm rfl))
    (fun s => Subtype.ext (Prod.ext leftHalf.source.symm rfl))
    (fun s => Subtype.ext (Prod.ext rfl rightHalf.target.symm))

/-- The two ways around the square over the right half and the left half. -/
theorem square_right_left :
    ((rightHalf.map (row corner corner_ne).continuous).trans
      (leftHalf.map (column (-corner) neg_corner_ne).continuous)).Homotopic
    ((leftHalf.map (column corner corner_ne).continuous).trans
      (rightHalf.map (row (-corner) neg_corner_ne).continuous)) :=
  let G : C(I × I, grid) := ⟨fun z => ⟨(rightHalf z.1, leftHalf z.2),
    fun h => leftHalf_ne _ (congrArg Prod.snd h), fun h => rightHalf_ne _ (congrArg Prod.fst h)⟩,
    by fun_prop⟩
  Path.Homotopic.of_square G _ _ _ _
    (fun s => Subtype.ext (Prod.ext rfl leftHalf.source.symm))
    (fun s => Subtype.ext (Prod.ext rightHalf.target.symm rfl))
    (fun s => Subtype.ext (Prod.ext rightHalf.source.symm rfl))
    (fun s => Subtype.ext (Prod.ext rfl leftHalf.target.symm))

/-- The relation between the edges of a grid with two squares that commute. -/
theorem groupoid_relation {C : Type*} [Groupoid C] {a b c d : C} {k h : a ⟶ b} {l v : a ⟶ c}
    {k' h' : c ⟶ d} {l' v' : b ⟶ d} (h₁ : h ≫ l' = l ≫ h') (h₂ : k ≫ v' = v ≫ k') :
    (v ≫ h') ≫ Groupoid.inv v' ≫ Groupoid.inv h =
      (v ≫ Groupoid.inv l) ≫ (h ≫ Groupoid.inv k) ≫
        ((k ≫ l') ≫ Groupoid.inv k' ≫ Groupoid.inv l) ≫ Groupoid.inv (v ≫ Groupoid.inv l) ≫
          Groupoid.inv (h ≫ Groupoid.inv k) := by
  obtain rfl : h' = Groupoid.inv l ≫ h ≫ l' := by rw [h₁]; simp
  obtain rfl : v' = Groupoid.inv k ≫ v ≫ k' := by rw [← h₂]; simp
  simp

/-- **The loop around `(-1, -1)`** in terms of the loops along the two factors and the loop around
`(1, 1)`. -/
theorem fromPath_outerLoop :
    fromPath (Path.Homotopic.Quotient.mk outerLoop) =
      (fromPath (Path.Homotopic.Quotient.mk rowLoop))⁻¹ *
        (fromPath (Path.Homotopic.Quotient.mk columnLoop))⁻¹ *
        fromPath (Path.Homotopic.Quotient.mk centreLoop) *
        fromPath (Path.Homotopic.Quotient.mk rowLoop) *
        fromPath (Path.Homotopic.Quotient.mk columnLoop) := by
  let r (p : Path corner (-corner)) (y : Circle) (hy : y ≠ 1 ∧ y ≠ -1) :
      FundamentalGroupoid.mk (row y hy corner) ⟶ FundamentalGroupoid.mk (row y hy (-corner)) :=
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p.map (row y hy).continuous))
  let s (p : Path corner (-corner)) (x : Circle) (hx : x ≠ 1 ∧ x ≠ -1) :
      FundamentalGroupoid.mk (column x hx corner) ⟶ FundamentalGroupoid.mk (column x hx (-corner)) :=
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p.map (column x hx).continuous))
  have h := groupoid_relation (C := FundamentalGroupoid grid) (a := ⟨gridBase⟩)
    (b := ⟨row corner corner_ne (-corner)⟩) (c := ⟨column corner corner_ne (-corner)⟩)
    (d := ⟨row (-corner) neg_corner_ne (-corner)⟩)
    (k := r rightHalf corner corner_ne) (h := r leftHalf corner corner_ne)
    (l := s rightHalf corner corner_ne) (v := s leftHalf corner corner_ne)
    (k' := r rightHalf (-corner) neg_corner_ne) (h' := r leftHalf (-corner) neg_corner_ne)
    (l' := s rightHalf (-corner) neg_corner_ne) (v' := s leftHalf (-corner) neg_corner_ne)
    (Path.Homotopic.Quotient.eq.2 square_left_right)
    (Path.Homotopic.Quotient.eq.2 square_right_left)
  rw [Path.Homotopic.Quotient.eq.2 centreLoop_homotopic,
    Path.Homotopic.Quotient.eq.2 outerLoop_homotopic, rowLoop, columnLoop, fullCircle,
    Path.map_trans, Path.map_trans]
  exact h

end FurtherTheory.LagrangianFloer.TorusSum

end
