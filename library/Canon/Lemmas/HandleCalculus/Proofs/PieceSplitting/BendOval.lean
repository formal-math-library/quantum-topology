/-
The disc of the sweep of a bend, read at the top.
-/
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.BendDisc

/-!
# The oval of the sweep of a bend

At the top the coordinates across the disc of the sweep of a bend vanish on an oval, and the
product of the squared norms of the two coordinates measures the distance from it. The birth and
this product are independent along the plane of the oval off the axis; on the axis they rise
together next to the upper end of the oval and against each other beyond the lower one.

## Main definitions

* `HandleCalculus.PieceSplitting.ovalLift`, `ovalPlane`, `ovalProduct`: the coordinates at the top.
* `HandleCalculus.PieceSplitting.ovalSlab ε`: the points next to the oval.

## Main results

* `HandleCalculus.PieceSplitting.ovalProduct_eq`: the product of the coordinates.
* `HandleCalculus.PieceSplitting.hasFDerivAt_ovalProduct`: its derivative.
* `HandleCalculus.PieceSplitting.exists_ovalSlab`: where birth and product are independent.
-/

open Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace HandleCalculus.PieceSplitting

open Canon Canon.BirthModel

/-- The first coordinate across the disc at the top, rescaled. -/
def ovalLift (x : Space) : ℝ := 2 / 3 * x 0 + x 0 ^ 2 / 3 - 1 + 2 * x 2 ^ 2 / (6 - x 0)

/-- The squared coordinate along the disc at the top. -/
def ovalPlane (x : Space) : ℝ :=
  2 / 3 * (x 0 - 3 / 4 * ovalLift x) ^ 2 + x 2 ^ 2 * ((6 + x 0) / (6 - x 0))

/-- The squared product of the coordinates at the top. -/
def ovalProduct (x : Space) : ℝ := ovalPlane x * (3 / 8 * ovalLift x ^ 2 + x 1 ^ 2)

/-- The points at the top next to the oval. -/
def ovalSlab (ε : ℝ) : Set Space :=
  {x | |x 0| ≤ 5 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 10 ∧ |ovalLift x| ≤ ε}

/-- The derivative of the lift along the first coordinate. -/
def liftSlope (x : Space) : ℝ := 2 / 3 + 2 / 3 * x 0 + 2 * x 2 ^ 2 / (6 - x 0) ^ 2

/-- The derivative of the squared coordinate along the first coordinate. -/
def planeSlope (x : Space) : ℝ :=
  4 / 3 * (x 0 - 3 / 4 * ovalLift x) * (1 - 3 / 4 * liftSlope x) +
    12 * x 2 ^ 2 / (6 - x 0) ^ 2

/-- The derivative of the squared coordinate along the last coordinate, divided by it. -/
def planeSideSlope (x : Space) : ℝ :=
  -(4 * (x 0 - 3 / 4 * ovalLift x) / (6 - x 0)) + 2 * ((6 + x 0) / (6 - x 0))

/-- The factor of the product along the first coordinate, off the factor `3 / 8 * ovalLift`. -/
def productFactor (x : Space) : ℝ := ovalLift x * planeSlope x + 2 * ovalPlane x * liftSlope x

/-- The factor of the product along the last coordinate, off `3 / 8 * ovalLift` and it. -/
def sideFactor (x : Space) : ℝ :=
  ovalLift x * planeSideSlope x + 2 * ovalPlane x * (4 / (6 - x 0))

private theorem mk_norm_sq (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- At the top the coordinates are those of the oval. -/
theorem discCoord_top {x : Space} (hx : |x 0| < 6) :
    discLift (x, 0) = ovalLift x ∧ ‖(discCoord (x, 0)).1‖ ^ 2 = ovalPlane x ∧
      ‖(discCoord (x, 0)).2‖ ^ 2 = 3 / 8 * ovalLift x ^ 2 + x 1 ^ 2 := by
  have h0 : 6 + x 0 ≠ 0 := by linarith [abs_lt.1 hx]
  have h1 : 6 - x 0 ≠ 0 := by linarith [abs_lt.1 hx]
  have hr : 0 ≤ (6 + x 0) / (6 - x 0) :=
    div_nonneg (by linarith [abs_lt.1 hx]) (by linarith [abs_lt.1 hx])
  have hl : discLift (x, 0) = ovalLift x := by
    simp only [discLift, sweepWeight_zero, discShift, discSide, mul_pow, Real.sq_sqrt hr, ovalLift]
    field_simp
    ring
  refine ⟨hl, ?_, ?_⟩
  · simp only [discCoord, mk_norm_sq, hl, discSide, mul_pow, Real.sq_sqrt hr,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 / 3 by norm_num), ovalPlane]
  · simp only [discCoord, mk_norm_sq, hl, mul_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 3 / 8 by norm_num)]

/-- The product of the coordinates at the top. -/
theorem ovalProduct_eq {x : Space} (hx : |x 0| < 6) :
    ovalProduct x = (‖(discCoord (x, 0)).1‖ * ‖(discCoord (x, 0)).2‖) ^ 2 := by
  obtain ⟨-, h1, h2⟩ := discCoord_top hx
  rw [mul_pow, h1, h2, ovalProduct]

/-- The birth inside the cut-off. -/
theorem height_top {x : Space} (hx : ‖x‖ ^ 2 ≤ 1024) :
    height 1 (-1) 0 x = x 0 ^ 3 / 3 - x 0 + x 1 ^ 2 - x 2 ^ 2 := by
  simp only [height, coeff, cutoff_eq_one hx]
  ring

/-- The derivative of the lift. -/
theorem hasFDerivAt_ovalLift {x : Space} (hx : x 0 < 6) :
    HasFDerivAt ovalLift (liftSlope x • (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ) +
      (4 * x 2 / (6 - x 0)) • (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ)) x := by
  have hd : 6 - x 0 ≠ 0 := by linarith
  have hp := fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hi := (hasDerivAt_inv hd).comp_hasFDerivAt x ((hp 0).const_sub 6)
  have h := ((((hp 0).const_mul (2 / 3 : ℝ)).add (((hp 0).pow 2).mul_const (3 : ℝ)⁻¹)).sub_const
    1).add ((((hp 2).pow 2).const_mul (2 : ℝ)).mul hi)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => by
    simp [ovalLift, div_eq_mul_inv])).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [liftSlope]
  field_simp
  ring

/-- The derivative of the squared coordinate along the disc. -/
theorem hasFDerivAt_ovalPlane {x : Space} (hx : x 0 < 6) :
    HasFDerivAt ovalPlane (planeSlope x • (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ) +
      (x 2 * planeSideSlope x) • (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ)) x := by
  have hd : 6 - x 0 ≠ 0 := by linarith
  have hp := fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hi := (hasDerivAt_inv hd).comp_hasFDerivAt x ((hp 0).const_sub 6)
  have h := ((((hp 0).sub ((hasFDerivAt_ovalLift hx).const_mul (3 / 4 : ℝ))).pow 2).const_mul
    (2 / 3 : ℝ)).add (((hp 2).pow 2).mul (((hp 0).const_add 6).mul hi))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => by
    simp [ovalPlane, div_eq_mul_inv])).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [planeSlope, planeSideSlope]
  field_simp
  ring

/-- The derivative of the product. -/
theorem hasFDerivAt_ovalProduct {x : Space} (hx : x 0 < 6) :
    HasFDerivAt ovalProduct
      ((planeSlope x * x 1 ^ 2 + 3 / 8 * ovalLift x * productFactor x) •
          (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ) +
        (2 * ovalPlane x * x 1) • (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ) +
        (x 2 * (planeSideSlope x * x 1 ^ 2 + 3 / 8 * ovalLift x * sideFactor x)) •
          (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ)) x := by
  have hd : 6 - x 0 ≠ 0 := by linarith
  have hp := fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt (x := x)
  have h := (hasFDerivAt_ovalPlane hx).mul
    ((((hasFDerivAt_ovalLift hx).pow 2).const_mul (3 / 8 : ℝ)).add ((hp 1).pow 2))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  simp [productFactor, sideFactor]
  field_simp
  ring

/-- On the axis the product is a square of a quartic. -/
theorem ovalProduct_axisPoint {u : ℝ} (hu : u < 6) :
    ovalProduct (axisPoint u) = ((u ^ 2 - 1) * (u ^ 2 - 9)) ^ 2 / 576 := by
  have : 6 - u ≠ 0 := by linarith
  simp [ovalProduct, ovalPlane, ovalLift, axisPoint]
  field_simp
  ring

/-- Where the birth and the product are dependent along the plane of the oval, read exactly. -/
theorem bracket_eq {x : Space} (hx : x 0 < 6) :
    (x 0 ^ 2 - 1) * (4 / (6 - x 0)) + 2 * liftSlope x =
      2 * (3 * x 0 ^ 2 + 8 * x 0 + 9) / (3 * (6 - x 0)) + 2 * ovalLift x / (6 - x 0) := by
  have : 6 - x 0 ≠ 0 := by linarith
  simp only [liftSlope, ovalLift]
  field_simp
  ring

/-- Near the oval the coordinate along the disc does not vanish, birth and product are independent
off the axis, and on the axis the second derivatives across have the signs of a low critical
point. -/
theorem exists_ovalSlab : ∃ ε > (0 : ℝ), ε ≤ 1 / 2 ∧
    ∀ x ∈ ovalSlab ε, 0 < ovalPlane x ∧
      (0 < (x 0 ^ 2 - 1) * sideFactor x + 2 * productFactor x) ∧
      (x 2 = 0 → x 0 < -1 →
        productFactor x < 0 ∧ -2 * productFactor x - (x 0 ^ 2 - 1) * sideFactor x < 0) ∧
      (x 2 = 0 → -1 ≤ x 0 → 0 < productFactor x ∧ 0 < x 0) := by
  set K : Set Space := {x | |x 0| ≤ 5 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 10}
  set G : Set Space := {x | 0 < ovalPlane x ∧
    (0 < (x 0 ^ 2 - 1) * sideFactor x + 2 * productFactor x) ∧
      (x 2 = 0 → x 0 < -1 →
        productFactor x < 0 ∧ -2 * productFactor x - (x 0 ^ 2 - 1) * sideFactor x < 0) ∧
      (x 2 = 0 → -1 ≤ x 0 → 0 < productFactor x ∧ 0 < x 0)}
  have hK : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Space) 16)
      ?_ ?_
    · exact (isClosed_le (f := fun x : Space => |x 0|) (by fun_prop) continuous_const).inter
        ((isClosed_le (f := fun x : Space => |x 1|) (by fun_prop) continuous_const).inter
          (isClosed_le (f := fun x : Space => |x 2|) (by fun_prop) continuous_const))
    rintro x ⟨h0, h1, h2⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_left (by norm_num)).2 ?_
    simp [Fin.sum_univ_three]
    nlinarith [abs_le.1 h0, abs_le.1 h1, abs_le.1 h2]
  -- on the oval everything holds
  have hzero : ∀ x ∈ K, ovalLift x = 0 → x ∈ interior G := by
    rintro x ⟨h0, -, h2⟩ hu
    have hd : (0 : ℝ) < 6 - x 0 := by linarith [abs_le.1 h0]
    have hq : 0 ≤ 2 * x 2 ^ 2 / (6 - x 0) := by positivity
    have hrange : x 0 ∈ Icc (-3 : ℝ) 1 := by
      simp only [ovalLift] at hu
      constructor <;> nlinarith
    have hpl : 0 < ovalPlane x := by
      rw [ovalPlane, hu]
      have h6 : 0 < (6 + x 0) / (6 - x 0) := div_pos (by linarith [hrange.1]) hd
      rcases eq_or_ne (x 0) 0 with e | e
      · have : x 2 ≠ 0 := fun e2 => by simp [ovalLift, e, e2] at hu
        exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (by positivity) h6)
      · rw [mul_zero, sub_zero]
        exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (sq_nonneg _) h6.le)
    have hb : 0 < (x 0 ^ 2 - 1) * (4 / (6 - x 0)) + 2 * liftSlope x := by
      rw [bracket_eq (by linarith), hu]
      have : 0 < 3 * x 0 ^ 2 + 8 * x 0 + 9 := by nlinarith [sq_nonneg (3 * x 0 + 4)]
      simp only [mul_zero, zero_div, add_zero]
      positivity
    have hc : ∀ g : Space → ℝ, ContinuousAt g x → 0 < g x → ∀ᶠ y in 𝓝 x, 0 < g y := fun g hg h =>
      hg.eventually (eventually_gt_nhds h)
    have hcont : ∀ i, Continuous fun y : Space => y i := fun i => by fun_prop
    have cl : ContinuousAt ovalLift x := (hasFDerivAt_ovalLift (by linarith)).continuousAt
    have cp : ContinuousAt ovalPlane x := (hasFDerivAt_ovalPlane (by linarith)).continuousAt
    have c6 : ContinuousAt (fun y : Space => 6 - y 0) x := by fun_prop
    have csl : ContinuousAt liftSlope x := by
      unfold liftSlope
      exact (by fun_prop : ContinuousAt (fun y : Space => 2 / 3 + 2 / 3 * y 0) x).add
        (ContinuousAt.div (by fun_prop) (c6.pow 2) (by positivity))
    have csp : ContinuousAt planeSlope x := by
      unfold planeSlope
      exact ((continuousAt_const.mul ((hcont 0).continuousAt.sub (continuousAt_const.mul cl))).mul
        (continuousAt_const.sub (continuousAt_const.mul csl))).add
        (ContinuousAt.div (by fun_prop) (c6.pow 2) (by positivity))
    have css : ContinuousAt planeSideSlope x := by
      unfold planeSideSlope
      exact ((continuousAt_const.mul ((hcont 0).continuousAt.sub
        (continuousAt_const.mul cl))).div c6 hd.ne').neg.add
        (continuousAt_const.mul (ContinuousAt.div (by fun_prop) c6 hd.ne'))
    have cpf : ContinuousAt productFactor x :=
      (cl.mul csp).add ((continuousAt_const.mul cp).mul csl)
    have csf : ContinuousAt sideFactor x :=
      (cl.mul css).add ((continuousAt_const.mul cp).mul (continuousAt_const.div c6 hd.ne'))
    have c0 : ContinuousAt (fun y : Space => y 0) x := (hcont 0).continuousAt
    have epf : productFactor x = 2 * ovalPlane x * liftSlope x := by
      simp [productFactor, hu]
    have esf : sideFactor x = 2 * ovalPlane x * (4 / (6 - x 0)) := by simp [sideFactor, hu]
    have hcross := hc _ (((c0.pow 2).sub continuousAt_const).mul csf |>.add
      (continuousAt_const.mul cpf)) (show 0 < (x 0 ^ 2 - 1) * sideFactor x + 2 * productFactor x by
        rw [epf, esf]; nlinarith [mul_pos hpl hb])
    rw [mem_interior_iff_mem_nhds]
    -- off the axis there is nothing more; on it `x` is one of the two ends
    by_cases hx2 : x 2 = 0
    · have hends : x 0 = -3 ∨ x 0 = 1 := by
        have : (x 0 + 3) * (x 0 - 1) = 0 := by
          simp [ovalLift, hx2] at hu
          linear_combination 3 * hu
        rcases mul_eq_zero.1 this with e | e
        · exact .inl (by linarith)
        · exact .inr (by linarith)
      rcases hends with e | e
      · have hs : liftSlope x = -4 / 3 := by simp [liftSlope, hx2, e]; norm_num
        have h1 := hc _ cpf.neg (show 0 < -productFactor x by rw [epf, hs]; linarith)
        have h2' := hc _ ((continuousAt_const.mul cpf).sub ((continuousAt_const).sub
          (c0.pow 2) |>.mul csf)) (show 0 < 2 * productFactor x - (1 - x 0 ^ 2) * sideFactor x by
            rw [epf, esf, hs, e]; norm_num; linarith)
        filter_upwards [hc _ cp hpl, hcross, h1, h2',
          c0.eventually (eventually_lt_nhds (show x 0 < -1 by linarith))] with y a b c d e'
        simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply] at b c d
        exact ⟨a, b, fun _ _ => ⟨by linarith, by linarith⟩, fun _ h => absurd e' h.not_gt⟩
      · have hs : liftSlope x = 4 / 3 := by simp [liftSlope, hx2, e]; norm_num
        filter_upwards [hc _ cp hpl, hcross,
          hc _ cpf (show 0 < productFactor x by rw [epf, hs]; linarith),
          hc _ c0 (show 0 < x 0 by linarith)] with y a b c e'
        exact ⟨a, b, fun _ h => absurd h (by intro h'; linarith), fun _ _ => ⟨c, e'⟩⟩
    · filter_upwards [hc _ cp hpl, hcross, (hcont 2).continuousAt.eventually_ne hx2]
        with y a b c
      exact ⟨a, b, fun h => absurd h c, fun h => absurd h c⟩
  -- so it holds in a slab
  set B : Set Space := K \ interior G
  have hB : IsCompact B := hK.diff isOpen_interior
  have hlift : ContinuousOn ovalLift B := fun x hx =>
    ((hasFDerivAt_ovalLift (by linarith [abs_le.1 hx.1.1])).continuousAt).continuousWithinAt
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ B, ε < |ovalLift x| := by
    rcases B.eq_empty_or_nonempty with hB0 | hne
    · exact Eventually.of_forall fun ε x hx => by simp [hB0] at hx
    obtain ⟨x₀, hx₀, hmin⟩ := hB.exists_isMinOn hne hlift.abs
    have : 0 < |ovalLift x₀| := abs_pos.2 fun e => hx₀.2 (hzero x₀ hx₀.1 e)
    filter_upwards [Ioo_mem_nhdsGT this] with ε hε x hx
    exact hε.2.trans_le (isMinOn_iff.1 hmin x hx)
  obtain ⟨ε, hε, hεI⟩ := (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  refine ⟨ε, hεI.1, hεI.2.le, fun x ⟨h0, h1, h2, hu⟩ => interior_subset (s := G) ?_⟩
  by_contra h
  exact (hε x ⟨⟨h0, h1, h2⟩, h⟩).not_ge hu

end HandleCalculus.PieceSplitting

end
