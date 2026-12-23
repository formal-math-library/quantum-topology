/-
The disc with three holes carried onto a square ring with two trapezoidal holes.
-/
import Canon.Lemmas.Manifold3.HeegaardSphere
import Canon.Lemmas.Surface.StandardHole
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The disc with three holes as a square ring with two holes

Any one of the three holes in a row can be brought to the middle by a half turn of a disc that
holds it and the middle hole.  Radial interpolations then make the rim and the middle hole
squares and the side holes trapezoids.

## Main results

* `HandleCalculus.DiagramModels.exists_homeomorph_planeModel`: the homeomorphism of the plane.
-/

open Set Metric Filter Topology NestedConvex
open Surface (holeCentre holeRadius)
open scoped Real

noncomputable section

namespace HandleCalculus.DiagramModels

/-- A bijection fixing the points of a set keeps it. -/
theorem mem_iff_of_fixed {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {T : Set X}
    (h : ∀ y ∈ T, f y = y) (y : X) : f y ∈ T ↔ y ∈ T := by
  refine ⟨fun hy => ?_, fun hy => (h y hy).symm ▸ hy⟩
  have := f.injective (h _ hy)
  rwa [← this]

/-- A radial change of a hole about `p` supported in a convex set. -/
theorem exists_homeomorph_about (p : ℂ) {K K' C : Set ℂ} (h : NestedConvex K C)
    (h' : NestedConvex K' C) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ z, z - p ∉ interior C → Φ z = z) ∧
      ∀ z, Φ z - p ∈ interior K' ↔ z - p ∈ interior K := by
  obtain ⟨Ψ, hfix, hint, -, -⟩ := exists_homeomorph_inner h h'
  refine ⟨((Homeomorph.subRight p).trans Ψ).trans (Homeomorph.subRight p).symm,
    fun z hz => ?_, fun z => ?_⟩
  · simp [hfix _ hz]
  · simpa using hint (z - p)

/-- The half turn about `m` of the disc of radius `1 / 2`, undone up to radius `5 / 9`. -/
def halfTwistFun (m : ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  m + Circle.exp (s * max 0 (min 1 (10 - 18 * ‖z - m‖))) * (z - m)

/-- The turn as a homeomorphism of the plane. -/
def halfTwist (m : ℂ) : ℂ ≃ₜ ℂ where
  toFun := halfTwistFun m π
  invFun := halfTwistFun m (-π)
  left_inv z := by
    simp only [halfTwistFun, add_sub_cancel_left, norm_mul, Circle.norm_coe, one_mul]
    rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, neg_mul, neg_add_cancel,
      Circle.exp_zero, Circle.coe_one, one_mul, add_sub_cancel]
  right_inv z := by
    simp only [halfTwistFun, add_sub_cancel_left, norm_mul, Circle.norm_coe, one_mul]
    rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, neg_mul, add_neg_cancel,
      Circle.exp_zero, Circle.coe_one, one_mul, add_sub_cancel]
  continuous_toFun := by unfold halfTwistFun; fun_prop
  continuous_invFun := by unfold halfTwistFun; fun_prop

/-- The turn keeps the distance from its centre. -/
theorem norm_halfTwist_sub (m z : ℂ) : ‖halfTwist m z - m‖ = ‖z - m‖ := by
  change ‖halfTwistFun m π z - m‖ = _
  rw [halfTwistFun, add_sub_cancel_left, norm_mul, Circle.norm_coe, one_mul]

/-- Inside, the turn is the half turn. -/
theorem halfTwist_of_le {m z : ℂ} (h : ‖z - m‖ ≤ 1 / 2) : halfTwist m z = 2 * m - z := by
  change halfTwistFun m π z = _
  rw [halfTwistFun, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one, Circle.coe_exp,
    Complex.exp_pi_mul_I]
  ring

/-- Outside, nothing is turned. -/
theorem halfTwist_of_ge {m z : ℂ} (h : 5 / 9 ≤ ‖z - m‖) : halfTwist m z = z := by
  change halfTwistFun m π z = _
  rw [halfTwistFun, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero,
    Circle.exp_zero, Circle.coe_one, one_mul, add_sub_cancel]

theorem holeCentre_three :
    holeCentre 3 0 = -(2 / 3) ∧ holeCentre 3 1 = 0 ∧ holeCentre 3 2 = 2 / 3 ∧
      holeRadius 3 = 1 / 9 := by
  norm_num [holeCentre, holeRadius]

/-- The half turn about the point between two neighbouring holes exchanges them and keeps the
third hole and the rim. -/
theorem halfTwist_spec {e : ℝ} (he : e = 1 / 3 ∨ e = -(1 / 3)) :
    (∀ z : ℂ, ‖z - (0 : ℝ)‖ < 1 / 9 ↔ ‖halfTwist e z - (2 * e : ℝ)‖ < 1 / 9) ∧
      (∀ z : ℂ, ‖z - (2 * e : ℝ)‖ < 1 / 9 ↔ ‖halfTwist e z - (0 : ℝ)‖ < 1 / 9) ∧
      (∀ z : ℂ, ‖z - (-(2 * e) : ℝ)‖ < 1 / 9 ↔ ‖halfTwist e z - (-(2 * e) : ℝ)‖ < 1 / 9) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 ↔ ‖halfTwist e z‖ ≤ 1 := by
  have habs : |e| = 1 / 3 := by rcases he with rfl | rfl <;> norm_num
  have hen : ‖(e : ℂ)‖ = 1 / 3 := by rw [Complex.norm_real, Real.norm_eq_abs, habs]
  set f := halfTwist (e : ℂ) with hf
  -- points near the two holes are turned
  have key : ∀ (a b : ℝ), |a - e| = 1 / 3 → a + b = 2 * e → ∀ z : ℂ,
      ‖z - (a : ℂ)‖ < 1 / 9 ↔ ‖f z - (b : ℂ)‖ < 1 / 9 := by
    intro a b ha hab z
    have hbe : |b - e| = 1 / 3 := by
      rw [show b - e = -(a - e) by linarith, abs_neg, ha]
    have hsum : (a : ℂ) + b = 2 * (e : ℂ) := by
      rw [← Complex.ofReal_add, hab]
      push_cast
      ring
    constructor
    · intro h
      have hz : ‖z - (e : ℂ)‖ ≤ 1 / 2 := by
        have h1 := norm_add_le (z - (a : ℂ)) ((a : ℂ) - e)
        rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ha]
          at h1
        linarith
      rw [hf, halfTwist_of_le hz, ← hsum]
      rwa [show (a : ℂ) + b - z - b = -(z - a) by ring, norm_neg]
    · intro h
      have hz : ‖z - (e : ℂ)‖ ≤ 1 / 2 := by
        rw [← norm_halfTwist_sub (e : ℂ) z, ← hf]
        have h1 := norm_add_le (f z - (b : ℂ)) ((b : ℂ) - e)
        rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hbe]
          at h1
        linarith
      rw [hf, halfTwist_of_le hz, ← hsum,
        show (a : ℂ) + b - z - b = -(z - a) by ring, norm_neg] at h
      exact h
  have hfar : ∀ T : Set ℂ, (∀ y ∈ T, 5 / 9 ≤ ‖y - (e : ℂ)‖) → ∀ y, f y ∈ T ↔ y ∈ T :=
    fun T hT => mem_iff_of_fixed f fun y hy => halfTwist_of_ge (hT y hy)
  refine ⟨key 0 (2 * e) (by simpa using habs) (zero_add _),
    key (2 * e) 0 (by rw [two_mul, add_sub_cancel_right, habs]) (add_zero _), fun z => ?_,
    fun z => ?_⟩
  · refine (hfar {y | ‖y - ((-(2 * e) : ℝ) : ℂ)‖ < 1 / 9} (fun y hy => ?_) z).symm
    have h1 := norm_sub_le (y - (e : ℂ)) (y - ((-(2 * e) : ℝ) : ℂ))
    rw [sub_sub_sub_cancel_left, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show -(2 * e) - e = -3 * e by ring, abs_mul, habs] at h1
    have : ‖y - ((-(2 * e) : ℝ) : ℂ)‖ < 1 / 9 := hy
    rw [show |(-3 : ℝ)| = 3 by norm_num] at h1
    linarith
  · refine not_iff_not.1 ?_
    rw [not_le, not_le]
    refine (hfar {y | 1 < ‖y‖} (fun y hy => ?_) z).symm
    have h1 := norm_sub_norm_le y (e : ℂ)
    have : 1 < ‖y‖ := hy
    linarith

/-- Any hole can be moved to the middle of three. -/
theorem exists_homeomorph_middle (b : Fin 3) :
    ∃ (f : ℂ ≃ₜ ℂ) (p n : Fin 3), p ≠ b ∧ n ≠ b ∧ p ≠ n ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 ↔ ‖f z‖ ≤ 1) ∧
      (∀ z : ℂ, ‖z - holeCentre 3 b‖ < holeRadius 3 ↔ ‖f z‖ < 1 / 9) ∧
      (∀ z : ℂ, ‖z - holeCentre 3 p‖ < holeRadius 3 ↔ ‖f z - (2 / 3 : ℝ)‖ < 1 / 9) ∧
      ∀ z : ℂ, ‖z - holeCentre 3 n‖ < holeRadius 3 ↔ ‖f z - (-(2 / 3) : ℝ)‖ < 1 / 9 := by
  obtain ⟨h0, h1, h2, hr⟩ := holeCentre_three
  fin_cases b
  · obtain ⟨ha, hb, hc, hd⟩ := halfTwist_spec (e := -(1 / 3)) (.inr rfl)
    refine ⟨halfTwist (-(1 / 3) : ℝ), 2, 1, by decide, by decide, by decide, hd, ?_, ?_, ?_⟩ <;>
      intro z
    · simpa [h0, hr, div_eq_mul_inv] using
        (show ‖z - ((2 * -(1 / 3) : ℝ) : ℂ)‖ < 1 / 9 ↔ _ from hb z)
    · convert hc z using 4 <;> norm_num [h2, hr]
    · convert ha z using 4 <;> norm_num [h1, hr]
  · refine ⟨Homeomorph.refl ℂ, 2, 0, by decide, by decide, by decide, fun z => Iff.rfl, ?_, ?_,
      ?_⟩ <;> intro z <;> simp [h0, h1, h2, hr]
  · obtain ⟨ha, hb, hc, hd⟩ := halfTwist_spec (e := 1 / 3) (.inl rfl)
    refine ⟨halfTwist (1 / 3 : ℝ), 1, 0, by decide, by decide, by decide, hd, ?_, ?_, ?_⟩ <;>
      intro z
    · simpa [h2, hr, div_eq_mul_inv] using
        (show ‖z - ((2 * (1 / 3) : ℝ) : ℂ)‖ < 1 / 9 ↔ _ from hb z)
    · convert ha z using 4 <;> norm_num [h1, hr]
    · convert hc z using 4 <;> norm_num [h0, hr]

/-- A rectangle about the origin. -/
def originRect (a b : ℝ) : Set ℂ :=
  Icc (-a) a ×ℂ Icc (-b) b

/-- The trapezoid which becomes a side hole, about its centre. -/
def sideTrapezoid (s : ℝ) : Set ℂ :=
  {w | |w.re| < 1 / 2 ∧ |w.im| < (2 + s * w.re) / 8}

theorem convex_originRect (a b : ℝ) : Convex ℝ (originRect a b) :=
  ((convex_Icc _ _).linear_preimage Complex.reLm).inter
    ((convex_Icc _ _).linear_preimage Complex.imLm)

theorem mem_interior_originRect {a b : ℝ} {w : ℂ} :
    w ∈ interior (originRect a b) ↔ |w.re| < a ∧ |w.im| < b := by
  rw [originRect, Complex.interior_reProdIm, interior_Icc, interior_Icc, Complex.mem_reProdIm,
    abs_lt, abs_lt]
  rfl

theorem nestedConvex_ball_rect {ρ a b : ℝ} (hρ : 0 < ρ) (ha : ρ < a) (hb : ρ < b) :
    NestedConvex (ball (0 : ℂ) ρ) (originRect a b) where
  convex_inner := convex_ball _ _
  nhds_inner := ball_mem_nhds _ hρ
  convex_outer := convex_originRect a b
  isBounded_outer := (isCompact_Icc.reProdIm isCompact_Icc).isBounded
  closure_subset w hw := by
    have h := mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall hw)
    exact mem_interior_originRect.2
      ⟨((Complex.abs_re_le_norm w).trans h).trans_lt ha,
        ((Complex.abs_im_le_norm w).trans h).trans_lt hb⟩

theorem isOpen_sideTrapezoid (s : ℝ) : IsOpen (sideTrapezoid s) :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im)
      ((continuous_const.add (continuous_const.mul Complex.continuous_re)).div_const _))

theorem nestedConvex_sideTrapezoid {s : ℝ} (hs : |s| = 1) :
    NestedConvex (sideTrapezoid s) (originRect (27 / 50) (2 / 5)) where
  convex_inner := by
    intro x hx y hy a b ha hb hab
    have combine : ∀ {u v U V : ℝ}, |u| < U → |v| < V → |a * u + b * v| < a * U + b * V := by
      intro u v U V hu hv
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      rcases ha.eq_or_lt with rfl | ha'
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul, one_mul]
        exact hv
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu ha')
          (mul_le_mul_of_nonneg_left hv.le hb)
    have h1 := combine hx.1 hy.1
    have h2 := combine hx.2 hy.2
    constructor <;>
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    · exact h1.trans_le (by rw [← add_mul, hab, one_mul])
    · refine h2.trans_le (le_of_eq ?_)
      linear_combination (2 / 8 : ℝ) * hab
  nhds_inner := (isOpen_sideTrapezoid s).mem_nhds ⟨by norm_num, by norm_num⟩
  convex_outer := convex_originRect _ _
  isBounded_outer := (isCompact_Icc.reProdIm isCompact_Icc).isBounded
  closure_subset w hw := by
    have h : |w.re| ≤ 1 / 2 ∧ |w.im| ≤ (2 + s * w.re) / 8 :=
      closure_minimal (t := {w : ℂ | |w.re| ≤ 1 / 2 ∧ |w.im| ≤ (2 + s * w.re) / 8})
        (fun v hv => ⟨hv.1.le, hv.2.le⟩)
        ((isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
          (isClosed_le (continuous_abs.comp Complex.continuous_im)
            ((continuous_const.add (continuous_const.mul Complex.continuous_re)).div_const _))) hw
    have h3 : |s * w.re| ≤ 1 / 2 := by rw [abs_mul, hs, one_mul]; exact h.1
    refine mem_interior_originRect.2 ⟨by linarith [h.1], ?_⟩
    linarith [h.2, le_abs_self (s * w.re)]

/-- **The disc with three holes as a square ring with two holes**, any chosen hole becoming the
middle one. -/
theorem exists_homeomorph_planeModel (b : Fin 3) :
    ∃ (D : ℂ ≃ₜ ℂ) (p n : Fin 3), p ≠ b ∧ n ≠ b ∧ p ≠ n ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 ↔ |(D z).re| ≤ 3 ∧ |(D z).im| ≤ 3) ∧
      (∀ z : ℂ, ‖z - holeCentre 3 b‖ < holeRadius 3 ↔ |(D z).re| < 1 ∧ |(D z).im| < 1) ∧
      (∀ z : ℂ, ‖z - holeCentre 3 p‖ < holeRadius 3 ↔
        |(D z).re - 2| < 1 / 2 ∧ |(D z).im| < (D z).re / 8) ∧
      ∀ z : ℂ, ‖z - holeCentre 3 n‖ < holeRadius 3 ↔
        |-(D z).re - 2| < 1 / 2 ∧ |(D z).im| < -(D z).re / 8 := by
  obtain ⟨f, p, n, hp, hn, hpn, hrim, hmid, hpos, hneg⟩ := exists_homeomorph_middle b
  -- the middle hole, the two side holes and the rim
  have hsq : NestedConvex (originRect 1 1) (ball (0 : ℂ) (29 / 20)) :=
    { convex_inner := convex_originRect 1 1
      nhds_inner := mem_interior_iff_mem_nhds.1 (mem_interior_originRect.2 (by norm_num))
      convex_outer := convex_ball _ _
      isBounded_outer := isBounded_ball
      closure_subset := fun w hw => by
        rw [originRect, (isCompact_Icc.reProdIm isCompact_Icc).isClosed.closure_eq,
          Complex.mem_reProdIm,
          mem_Icc, mem_Icc] at hw
        rw [interior_eq_iff_isOpen.2 isOpen_ball, mem_ball_zero_iff,
          ← sq_lt_sq₀ (norm_nonneg w) (by norm_num), Complex.sq_norm, Complex.normSq_apply]
        nlinarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2] }
  have hb13 : NestedConvex (ball (0 : ℂ) (1 / 3)) (ball (0 : ℂ) (29 / 20)) :=
    ⟨convex_ball _ _, ball_mem_nhds _ (by norm_num), convex_ball _ _, isBounded_ball,
      closure_ball_subset_closedBall.trans ((closedBall_subset_ball (by norm_num)).trans
        (interior_eq_iff_isOpen.2 isOpen_ball).ge)⟩
  have hbC := nestedConvex_ball_rect (a := 27 / 50) (b := 2 / 5)
    (show (0 : ℝ) < 1 / 3 by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Φ, hΦ, hΦi⟩ := exists_homeomorph_about 0 hb13 hsq
  obtain ⟨P, hP, hPi⟩ := exists_homeomorph_about 2 hbC
    (nestedConvex_sideTrapezoid (s := 1) (by simp))
  obtain ⟨N, hN, hNi⟩ := exists_homeomorph_about (-2) hbC
    (nestedConvex_sideTrapezoid (s := -1) (by simp))
  have hAB : NestedConvex (ball (0 : ℂ) (11 / 4)) (closedBall (0 : ℂ) 3) :=
    ⟨convex_ball _ _, ball_mem_nhds _ (by norm_num), convex_closedBall _ _, isBounded_closedBall,
      closure_ball_subset_closedBall.trans (by
        rw [interior_closedBall _ (by norm_num : (3 : ℝ) ≠ 0)]
        exact closedBall_subset_ball (by norm_num))⟩
  have hAB' := nestedConvex_ball_rect (a := 3) (b := 3)
    (show (0 : ℝ) < 11 / 4 by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Ω, hΩ, hΩc, -, -⟩ := exists_homeomorph_outer hAB hAB'
  -- where each of them moves points
  have farΦ : ∀ z : ℂ, 29 / 20 ≤ ‖z‖ → Φ z = z := fun z hz => hΦ z fun h => by
    rw [interior_eq_iff_isOpen.2 isOpen_ball, mem_ball_zero_iff, sub_zero] at h
    linarith
  have farP : ∀ z : ℂ, z.re ≤ 29 / 20 ∨ 11 / 4 ≤ ‖z‖ → P z = z := fun z hz => hP z fun h => by
    rw [mem_interior_originRect, Complex.sub_re, Complex.sub_im, abs_lt, abs_lt] at h
    norm_num at h
    rcases hz with hz | hz
    · linarith
    · rw [← sq_le_sq₀ (by norm_num) (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply] at hz
      nlinarith
  have farN : ∀ z : ℂ, -(29 / 20) ≤ z.re ∨ 11 / 4 ≤ ‖z‖ → N z = z := fun z hz => hN z fun h => by
    rw [mem_interior_originRect, Complex.sub_re, Complex.sub_im, abs_lt, abs_lt] at h
    norm_num at h
    rcases hz with hz | hz
    · linarith
    · rw [← sq_le_sq₀ (by norm_num) (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply] at hz
      nlinarith
  -- the holes after all changes
  let U : Set ℂ := {y | |y.re| < 1 ∧ |y.im| < 1}
  let V : ℝ → Set ℂ := fun s => {y | |s * y.re - 2| < 1 / 2 ∧ |y.im| < s * y.re / 8}
  have hVre : ∀ {s : ℝ} {y : ℂ}, y ∈ V s → 3 / 2 < s * y.re := fun {s y} hy => by
    linarith [(abs_lt.1 hy.1).1]
  have hU : ∀ z, Φ z ∈ U ↔ ‖z‖ < 1 / 3 := fun z => by
    have := hΦi z
    rw [mem_interior_originRect, interior_eq_iff_isOpen.2 isOpen_ball, mem_ball_zero_iff,
      sub_zero, sub_zero] at this
    exact this
  have hVP : ∀ z, P z ∈ V 1 ↔ ‖z - 2‖ < 1 / 3 := fun z => by
    have := hPi z
    rw [(isOpen_sideTrapezoid 1).interior_eq, interior_eq_iff_isOpen.2 isOpen_ball,
      mem_ball_zero_iff] at this
    rw [← this]
    simp [V, sideTrapezoid]
  have hVN : ∀ z, N z ∈ V (-1) ↔ ‖z - -2‖ < 1 / 3 := fun z => by
    have := hNi z
    rw [(isOpen_sideTrapezoid (-1)).interior_eq, interior_eq_iff_isOpen.2 isOpen_ball,
      mem_ball_zero_iff] at this
    rw [← this]
    simp only [V, sideTrapezoid, mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, neg_zero, sub_zero]
    rw [show (-1) * (N z).re - 2 = -((N z).re - -2) by ring, abs_neg,
      show 2 + (-1) * ((N z).re - -2) = (-1) * (N z).re by ring]
  have hΩfix : ∀ T : Set ℂ, (∀ y ∈ T, ‖y‖ ≤ 11 / 4) → ∀ y, Ω y ∈ T ↔ y ∈ T := fun T hT =>
    mem_iff_of_fixed Ω fun y hy => hΩ y (by
      rw [closure_ball _ (by norm_num : (11 / 4 : ℝ) ≠ 0), mem_closedBall_zero_iff]
      exact hT y hy)
  have hUn : ∀ y ∈ U, ‖y‖ ≤ 11 / 4 := fun y hy => by
    linarith [Complex.norm_le_abs_re_add_abs_im y, hy.1, hy.2]
  have hVn : ∀ s : ℝ, |s| = 1 → ∀ y ∈ V s, ‖y‖ ≤ 11 / 4 := fun s hs y hy => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hy.1
    rw [← sq_le_sq₀ (norm_nonneg y) (by norm_num), Complex.sq_norm, Complex.normSq_apply]
    have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs]; norm_num
    nlinarith [sq_abs y.im, abs_nonneg y.im, hy.2,
      mul_self_lt_mul_self (by linarith : (0 : ℝ) ≤ 3 / 2) (hVre hy)]
  let S : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ 3 (by norm_num)
  have hS : ∀ (z : ℂ) (c : ℝ), ‖S z - ((3 * c : ℝ) : ℂ)‖ < 1 / 3 ↔ ‖z - (c : ℂ)‖ < 1 / 9 :=
    fun z c => by
      show ‖3 * z - ((3 * c : ℝ) : ℂ)‖ < _ ↔ _
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_sub, norm_mul, Complex.norm_ofNat]
      constructor <;> intro h <;> linarith
  let D := f.trans (S.trans (N.trans (P.trans (Φ.trans Ω))))
  have hD : ∀ z, D z = Ω (Φ (P (N (S (f z))))) := fun z => rfl
  refine ⟨D, p, n, hp, hn, hpn, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · have hrect : ∀ y, Ω y ∈ originRect 3 3 ↔ ‖y‖ ≤ 3 := fun y => by
      have := hΩc y
      rwa [(show IsClosed (originRect 3 3) from
          (isCompact_Icc.reProdIm isCompact_Icc).isClosed).closure_eq,
        isClosed_closedBall.closure_eq, mem_closedBall_zero_iff] at this
    have hbig : ∀ g : ℂ ≃ₜ ℂ, (∀ y, 11 / 4 ≤ ‖y‖ → g y = y) → ∀ y, ‖g y‖ ≤ 3 ↔ ‖y‖ ≤ 3 :=
      fun g hg y => not_iff_not.1 (by
        simp only [not_le]
        exact mem_iff_of_fixed g (T := {w | 3 < ‖w‖})
          (fun w hw => hg w (by linarith [show 3 < ‖w‖ from hw])) y)
    have e : |(D z).re| ≤ 3 ∧ |(D z).im| ≤ 3 ↔ D z ∈ originRect 3 3 := by
      simp only [originRect, Complex.mem_reProdIm, mem_Icc, abs_le]
    rw [e, hD, hrect, hbig Φ (fun y hy => farΦ y (by linarith)),
      hbig P (fun y hy => farP y (.inr hy)), hbig N (fun y hy => farN y (.inr hy))]
    show _ ↔ ‖3 * f z‖ ≤ 3
    rw [norm_mul, Complex.norm_ofNat, hrim]
    constructor <;> intro h <;> linarith
  · show _ ↔ D z ∈ U
    have h3 := hS (f z) 0
    simp only [mul_zero, Complex.ofReal_zero, sub_zero] at h3
    rw [hmid, hD, hΩfix U hUn, hU, ← h3]
    refine ((mem_iff_of_fixed P (T := {y : ℂ | ‖y‖ < 1 / 3}) (fun y hy => farP y (.inl ?_)) _).trans
      (mem_iff_of_fixed N (T := {y : ℂ | ‖y‖ < 1 / 3}) (fun y hy => farN y (.inl ?_)) _)).symm
    all_goals
      obtain ⟨_, _⟩ := abs_le.1 ((Complex.abs_re_le_norm y).trans
        (le_of_lt (show ‖y‖ < 1 / 3 from hy)))
      linarith
  · show _ ↔ |(D z).re - 2| < 1 / 2 ∧ _
    rw [hpos, ← hS, show ((3 * (2 / 3) : ℝ) : ℂ) = 2 by norm_num]
    rw [show (|(D z).re - 2| < 1 / 2 ∧ |(D z).im| < (D z).re / 8) ↔ D z ∈ V 1 by simp [V],
      hD, hΩfix (V 1) (hVn 1 abs_one),
      mem_iff_of_fixed Φ (T := V 1) fun y hy => farΦ y (by
        linarith [hVre hy, Complex.re_le_norm y]),
      hVP]
    refine
      (mem_iff_of_fixed N (T := {y : ℂ | ‖y - 2‖ < 1 / 3}) (fun y hy => farN y (.inl ?_)) _).symm
    have h1 : |(y - 2).re| < 1 / 3 :=
      (Complex.abs_re_le_norm _).trans_lt (show ‖y - 2‖ < 1 / 3 from hy)
    rw [Complex.sub_re, Complex.re_ofNat, abs_lt] at h1
    linarith
  · rw [hneg, ← hS, show ((3 * -(2 / 3) : ℝ) : ℂ) = -2 by norm_num]
    rw [show (|-(D z).re - 2| < 1 / 2 ∧ |(D z).im| < -(D z).re / 8) ↔ D z ∈ V (-1) by simp [V],
      hD, hΩfix (V (-1)) (hVn (-1) (by simp)),
      mem_iff_of_fixed Φ (T := V (-1)) fun y hy => farΦ y (by
        linarith [hVre hy, (abs_le.1 (Complex.abs_re_le_norm y)).1]),
      mem_iff_of_fixed P (T := V (-1)) fun y hy => farP y (.inl (by linarith [hVre hy])),
      hVN]

end HandleCalculus.DiagramModels

end
