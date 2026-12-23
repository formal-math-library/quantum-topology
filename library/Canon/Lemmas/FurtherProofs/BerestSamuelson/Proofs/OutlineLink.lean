/-
Outlines are framed circles off the plat.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.FramedCircle

/-!
# Outlines as links

The rounded rectangle of the sheet between the caps is a framed circle for every angle of its top
edge.  Near it the map that moves the outlines is a diffeomorphism, since the plane
diffeomorphisms are the identity near the feet.

## Main results

* `Canon.PlatModel.isLinkIn_outline`: the outlines are links off the plat and off the regions.
-/

open scoped Manifold ContDiff Topology
open Set Function Real Filter

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

/-! ### Rounded signs -/

theorem contDiff_roundedSign : ContDiff ℝ ∞ roundedSign :=
  (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))).sub contDiff_const

theorem contDiff_outerSign : ContDiff ℝ ∞ outerSign :=
  (smoothTransition.contDiff.comp (by fun_prop)).sub (smoothTransition.contDiff.comp (by fun_prop))

theorem roundedSign_neg (x : ℝ) : roundedSign (-x) = -roundedSign x := by
  have h := Canon.smoothTransition_one_sub ((5 / 4 * x + 1) / 2)
  rw [show 1 - (5 / 4 * x + 1) / 2 = (5 / 4 * -x + 1) / 2 by ring] at h
  rw [roundedSign, roundedSign, h]
  ring

theorem outerSign_neg (x : ℝ) : outerSign (-x) = -outerSign x := by
  rw [outerSign, outerSign, mul_neg, neg_neg, neg_sub]

theorem roundedSign_of_le {x : ℝ} (h : 4 / 5 ≤ x) : roundedSign x = 1 := by
  rw [roundedSign, smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem abs_roundedSign_le (x : ℝ) : |roundedSign x| ≤ 1 := by
  rw [roundedSign, abs_le]
  constructor <;> linarith [smoothTransition.nonneg ((5 / 4 * x + 1) / 2),
    smoothTransition.le_one ((5 / 4 * x + 1) / 2)]

theorem strictMonoOn_roundedSign : StrictMonoOn roundedSign (Icc (-(4 / 5)) (4 / 5)) :=
  fun x hx y hy hxy => by
    have := Canon.smoothTransition_strictMonoOn (a := (5 / 4 * x + 1) / 2)
      (b := (5 / 4 * y + 1) / 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
    rw [roundedSign, roundedSign]
    linarith

theorem abs_roundedSign_lt {x : ℝ} (h : |x| < 4 / 5) : |roundedSign x| < 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have e := roundedSign_of_le (x := 4 / 5) le_rfl
  have e' := roundedSign_neg (4 / 5)
  rw [e] at e'
  have h3 := strictMonoOn_roundedSign ⟨h1.le, h2.le⟩ (right_mem_Icc.2 (by norm_num)) h2
  have h4 := strictMonoOn_roundedSign (left_mem_Icc.2 (by norm_num)) ⟨h1.le, h2.le⟩ h1
  rw [abs_lt]
  constructor <;> linarith

theorem lt_roundedSign {x : ℝ} (h : 3 / 5 < x) : 199 / 200 < roundedSign x := by
  have h0 : 199 / 200 ≤ roundedSign (3 / 5) := by
    have h1 : (399 : ℝ) ≤ exp (48 / 7) := by
      have h2 : exp (1 / 7) ^ 48 = exp (48 / 7) := by rw [← exp_nat_mul]; norm_num
      rw [← h2]
      refine le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (add_one_le_exp (1 / 7)) 48)
    have h2 : exp (48 / 7) * exp (-8) = exp (-(8 / 7)) := by
      rw [← exp_add]; norm_num
    have h3 : smoothTransition (7 / 8) = exp (-(8 / 7)) / (exp (-(8 / 7)) + exp (-8)) := by
      rw [smoothTransition, expNegInvGlue, expNegInvGlue, if_neg (by norm_num),
        if_neg (by norm_num)]
      norm_num
    have h4 : 399 / 400 ≤ smoothTransition (7 / 8) := by
      rw [h3, le_div_iff₀ (by positivity)]
      nlinarith [exp_pos (-8)]
    rw [roundedSign, show (5 / 4 * (3 / 5 : ℝ) + 1) / 2 = 7 / 8 by norm_num]
    linarith
  rcases le_total x (4 / 5) with h1 | h1
  · exact h0.trans_lt (strictMonoOn_roundedSign ⟨by norm_num, by norm_num⟩
      ⟨by linarith, h1⟩ h)
  · rw [roundedSign_of_le h1]
    norm_num

theorem lt_abs_roundedSign {x : ℝ} (h : 3 / 5 < |x|) : 199 / 200 < |roundedSign x| := by
  rcases lt_abs.1 h with h | h
  · exact (lt_roundedSign h).trans_le (le_abs_self _)
  · rw [← abs_neg, ← roundedSign_neg]
    exact (lt_roundedSign h).trans_le (le_abs_self _)

theorem abs_roundedSign_of_le {x : ℝ} (h : 4 / 5 ≤ |x|) : |roundedSign x| = 1 := by
  rcases le_abs.1 h with h | h
  · rw [roundedSign_of_le h, abs_one]
  · rw [← abs_neg, ← roundedSign_neg, roundedSign_of_le h, abs_one]

/-- A point of the unit circle is determined by the rounded signs of its coordinates. -/
theorem eq_of_roundedSign_eq {c s c' s' : ℝ} (h : c ^ 2 + s ^ 2 = 1) (h' : c' ^ 2 + s' ^ 2 = 1)
    (hc : roundedSign c = roundedSign c') (hs : roundedSign s = roundedSign s') :
    c = c' ∧ s = s' := by
  have key : ∀ {c s c' s' : ℝ}, c ^ 2 + s ^ 2 = 1 → c' ^ 2 + s' ^ 2 = 1 →
      roundedSign c = roundedSign c' → roundedSign s = roundedSign s' → |c| < 4 / 5 →
        c = c' ∧ s = s' := by
    intro c s c' s' h h' hc hs hlt
    have hlt' : |c'| < 4 / 5 := by
      by_contra! hge
      have := abs_roundedSign_lt hlt
      rw [hc, abs_roundedSign_of_le hge] at this
      exact this.false
    have e : c = c' := strictMonoOn_roundedSign.injOn (abs_le.1 hlt.le) (abs_le.1 hlt'.le) hc
    refine ⟨e, ?_⟩
    have h3 : (s - s') * (s + s') = 0 := by
      rw [e] at h
      linear_combination h - h'
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact sub_eq_zero.1 h4
    · have hs' : 3 / 5 < |s'| := by
        by_contra! hle
        have h5 := sq_abs s' ▸ pow_le_pow_left₀ (abs_nonneg s') hle 2
        have h6 := sq_abs c' ▸ pow_lt_pow_left₀ hlt' (abs_nonneg c') two_ne_zero
        linarith
      have h5 := lt_abs_roundedSign hs'
      rw [eq_neg_of_add_eq_zero_left h4, roundedSign_neg] at hs
      rw [show roundedSign s' = 0 by linarith, abs_zero] at h5
      norm_num at h5
  by_cases hlt : |c| < 4 / 5
  · exact key h h' hc hs hlt
  · refine (key ((add_comm _ _).trans h) ((add_comm _ _).trans h') hs hc ?_).symm
    by_contra! hge
    have h5 := sq_abs s ▸ pow_le_pow_left₀ (by norm_num) hge 2
    have h6 := sq_abs c ▸ pow_le_pow_left₀ (by norm_num) (not_lt.1 hlt) 2
    linarith

/-- The slope of the rounded sign is positive where it is not constant. -/
theorem exists_hasDerivAt_roundedSign (x : ℝ) :
    ∃ m, HasDerivAt roundedSign m x ∧ 0 ≤ m ∧ (|x| < 4 / 5 → 0 < m) := by
  have h := (Canon.hasDerivAt_smoothTransition ((5 / 4 * x + 1) / 2)).comp x
    ((((hasDerivAt_id x).const_mul (5 / 4)).add_const 1).div_const 2)
  refine ⟨_, (h.const_mul 2).sub_const 1, ?_, fun hx => ?_⟩
  · have : 0 ≤ deriv smoothTransition ((5 / 4 * x + 1) / 2) := by
      by_cases h0 : 0 < (5 / 4 * x + 1) / 2 ∧ (5 / 4 * x + 1) / 2 < 1
      · exact (Canon.deriv_smoothTransition_pos h0.1 h0.2).le
      · rw [Canon.deriv_smoothTransition_eq_zero]
        by_contra! h1
        exact h0 h1
    positivity
  · obtain ⟨h1, h2⟩ := abs_lt.1 hx
    have := Canon.deriv_smoothTransition_pos (x := (5 / 4 * x + 1) / 2) (by linarith) (by linarith)
    positivity

theorem mul_outerSign_pos {x : ℝ} (h : 3 / 5 < |x|) : 0 < x * outerSign x := by
  have key : ∀ {x : ℝ}, 3 / 5 < x → 0 < x * outerSign x := fun {x} h => by
    have h1 := smoothTransition.pos_of_pos (x := 5 * x - 3) (by linarith)
    rw [outerSign, smoothTransition.zero_of_nonpos (x := -(5 * x) - 3) (by linarith), sub_zero]
    exact mul_pos (by linarith) h1
  rcases lt_abs.1 h with h | h
  · exact key h
  · have := key h
    rwa [outerSign_neg, neg_mul_neg] at this

theorem mul_outerSign_nonneg (x : ℝ) : 0 ≤ x * outerSign x := by
  by_cases h : 3 / 5 < |x|
  · exact (mul_outerSign_pos h).le
  · obtain ⟨h1, h2⟩ := abs_le.1 (not_lt.1 h)
    rw [outerSign, smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_zero]

/-! ### The rounded rectangle -/

/-- The angle of a point of the rounded rectangle. -/
def rectangleAngle (a t : ℝ) : ℝ :=
  (a + (π + 1 / 5)) / 2 + ((π + 1 / 5) - a) / 2 * roundedSign (cos (2 * π * t))

/-- The coordinate along the axis of a point of the rounded rectangle. -/
def rectangleSide (t : ℝ) : ℝ := 199 / 200 * roundedSign (sin (2 * π * t))

/-- The framing of the rounded rectangle. -/
def rectangleNormal (a t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  outerSign (cos (2 * π * t)) • !₂[-sin (rectangleAngle a t), 0, cos (rectangleAngle a t)] +
    outerSign (sin (2 * π * t)) • !₂[0, 1, 0]

theorem rectanglePoint_eq (a t : ℝ) : rectanglePoint a t = spaceFramedPoint
    (axialPoint (rectangleAngle a t) 1 (rectangleSide t)) (rectangleNormal a t) :=
  rfl

theorem contDiff_rectangle : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      axialPoint (rectangleAngle p.1 p.2) 1 (rectangleSide p.2)) ∧
    ContDiff ℝ ∞ fun p : ℝ × ℝ => rectangleNormal p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => rectangleAngle p.1 p.2 := by
    have := contDiff_roundedSign
    unfold rectangleAngle
    fun_prop
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => rectangleSide p.2 := by
    have := contDiff_roundedSign
    unfold rectangleSide
    fun_prop
  refine ⟨contDiff_euclidean.2 fun i => ?_, contDiff_euclidean.2 fun i => ?_⟩
  · fin_cases i <;> simp [axialPoint] <;> fun_prop
  · have := contDiff_outerSign
    fin_cases i <;> simp [rectangleNormal] <;> fun_prop

theorem rectangleAngle_mem {a : ℝ} (ha : a ≤ π) (t : ℝ) :
    rectangleAngle a t ∈ Icc a (π + 1 / 5) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_roundedSign_le (cos (2 * π * t)))
  rw [rectangleAngle]
  constructor <;> nlinarith

/-- Equal points of the half cylinder have equal angles. -/
theorem eq_of_axialPoint_eq {φ φ' y y' : ℝ} (h : axialPoint φ 1 y = axialPoint φ' 1 y')
    (hφ : |φ - φ'| < 2 * π) : φ = φ' ∧ y = y' := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [axialPoint, one_mul] at h0 h1 h2
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (θ := φ) (ψ := φ') h0 h2)
  rw [hk, abs_mul, abs_of_pos two_pi_pos, mul_lt_iff_lt_one_right two_pi_pos] at hφ
  have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hφ)
  rw [hk0, Int.cast_zero, mul_zero, sub_eq_zero] at hk
  exact ⟨hk, h1⟩

/-- **The rounded rectangle is a framed circle.** -/
theorem isSpaceKnot_rectangle {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ π) :
    IsSpaceKnot (fun t => axialPoint (rectangleAngle a t) 1 (rectangleSide t))
      (rectangleNormal a) where
  smooth := contDiff_rectangle.1.comp (f := fun t : ℝ => (a, t)) (by fun_prop)
  smooth_framing := contDiff_rectangle.2.comp (f := fun t : ℝ => (a, t)) (by fun_prop)
  periodic t := by
    have h : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
    have h1 : rectangleAngle a (t + 1) = rectangleAngle a t := by
      rw [rectangleAngle, h, cos_add_two_pi, rectangleAngle]
    have h2 : rectangleSide (t + 1) = rectangleSide t := by
      rw [rectangleSide, h, sin_add_two_pi, rectangleSide]
    refine ⟨by rw [h1, h2], ?_⟩
    rw [rectangleNormal, h1, h, cos_add_two_pi, sin_add_two_pi, rectangleNormal]
  injective s t h := by
    have hs := rectangleAngle_mem ha s
    have ht := rectangleAngle_mem ha t
    obtain ⟨h1, h2⟩ := eq_of_axialPoint_eq h (abs_lt.2
      ⟨by linarith [hs.1, ht.2, pi_gt_three], by linarith [hs.2, ht.1, pi_gt_three]⟩)
    have h3 : roundedSign (cos (2 * π * s)) = roundedSign (cos (2 * π * t)) := by
      simp only [rectangleAngle, add_right_inj] at h1
      exact mul_left_cancel₀ (by linarith : ((π + 1 / 5) - a) / 2 ≠ 0) h1
    obtain ⟨h4, h5⟩ := eq_of_roundedSign_eq (cos_sq_add_sin_sq _) (cos_sq_add_sin_sq _) h3
      (mul_left_cancel₀ (by norm_num) h2)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj h4.symm h5.symm)
    refine ⟨k, ?_⟩
    rw [← mul_sub, mul_right_inj' two_pi_pos.ne'] at hk
    linarith
  independent t := by
    set c := cos (2 * π * t)
    set s := sin (2 * π * t)
    have hcs : c ^ 2 + s ^ 2 = 1 := cos_sq_add_sin_sq _
    obtain ⟨m, hm, hm0, hm1⟩ := exists_hasDerivAt_roundedSign c
    obtain ⟨n, hn, hn0, hn1⟩ := exists_hasDerivAt_roundedSign s
    have hl : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hφ : HasDerivAt (rectangleAngle a) (((π + 1 / 5) - a) / 2 * (m * (-s * (2 * π)))) t :=
      ((hm.comp t hl.cos).const_mul _).const_add _
    have hy : HasDerivAt rectangleSide (199 / 200 * (n * (c * (2 * π)))) t :=
      (hn.comp t hl.sin).const_mul _
    set φ := rectangleAngle a t
    set φ' := ((π + 1 / 5) - a) / 2 * (m * (-s * (2 * π))) with hφ'
    set y' := 199 / 200 * (n * (c * (2 * π))) with hy'
    have hp : HasDerivAt (fun t => axialPoint (rectangleAngle a t) 1 (rectangleSide t)) _ t :=
      ((contDiff_rectangle.1.comp (f := fun t : ℝ => (a, t)) (by fun_prop)).differentiable
        (by simp) t).hasDerivAt
    have hi := fun i : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hp
    have e0 := (hi 0).unique ((hφ.cos.const_mul 1).congr_of_eventuallyEq (.of_forall fun _ => rfl))
    have e1 := (hi 1).unique (hy.congr_of_eventuallyEq (.of_forall fun _ => rfl))
    have e2 := (hi 2).unique ((hφ.sin.const_mul 1).congr_of_eventuallyEq (.of_forall fun _ => rfl))
    set v := deriv (fun t => axialPoint (rectangleAngle a t) 1 (rectangleSide t)) t
    have hmin : φ' * outerSign s - y' * outerSign c < 0 := by
      have hb : 0 < ((π + 1 / 5) - a) / 2 := by linarith
      have h1 : 0 ≤ m * (s * outerSign s) := mul_nonneg hm0 (mul_outerSign_nonneg s)
      have h2 : 0 ≤ n * (c * outerSign c) := mul_nonneg hn0 (mul_outerSign_nonneg c)
      have h3 : 0 < m * (s * outerSign s) ∨ 0 < n * (c * outerSign c) := by
        by_cases hs : 3 / 5 < |s|
        · refine .inl (mul_pos (hm1 ?_) (mul_outerSign_pos hs))
          by_contra! hge
          have h5 := sq_abs s ▸ pow_lt_pow_left₀ hs (by norm_num) two_ne_zero
          have h6 := sq_abs c ▸ pow_le_pow_left₀ (by norm_num) hge 2
          linarith
        · refine .inr (mul_pos (hn1 (by linarith)) (mul_outerSign_pos ?_))
          by_contra! hge
          have h5 := sq_abs s ▸ pow_le_pow_left₀ (abs_nonneg s) (not_lt.1 hs) 2
          have h6 := sq_abs c ▸ pow_le_pow_left₀ (abs_nonneg c) hge 2
          linarith
      have h4 : φ' * outerSign s - y' * outerSign c = -(2 * π * (((π + 1 / 5) - a) / 2 *
          (m * (s * outerSign s)) + 199 / 200 * (n * (c * outerSign c)))) := by
        rw [hφ', hy']
        ring
      rw [h4, neg_lt_zero]
      refine mul_pos two_pi_pos ?_
      rcases h3 with h3 | h3
      · exact add_pos_of_pos_of_nonneg (mul_pos hb h3) (mul_nonneg (by norm_num) h2)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hb.le h1) (mul_pos (by norm_num) h3)
    rw [LinearIndependent.pair_iff]
    intro α β h
    have hc := fun i : Fin 3 => congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    change v 0 = _ at e0
    change v 1 = _ at e1
    change v 2 = _ at e2
    simp only [rectangleNormal, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0, e1, e2,
      PiLp.zero_apply] at h0 h1 h2
    simp at h0 h1 h2
    have h3 : α * φ' + β * outerSign c = 0 := by
      linear_combination (-sin φ) * h0 + cos φ * h2 -
        (α * φ' + β * outerSign c) * sin_sq_add_cos_sq φ
    exact ⟨(mul_eq_zero.1 (show α * (φ' * outerSign s - y' * outerSign c) = 0 by
        linear_combination outerSign s * h3 - outerSign c * h1)).resolve_right hmin.ne,
      (mul_eq_zero.1 (show β * (φ' * outerSign s - y' * outerSign c) = 0 by
        linear_combination φ' * h1 - y' * h3)).resolve_right hmin.ne⟩

/-! ### The map that moves the outlines -/

variable {f g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}

theorem liftBelow_apply_two (q : EuclideanSpace ℝ (Fin 3)) : liftBelow f g q 2 = q 2 := by
  unfold liftBelow
  split_ifs <;> rfl

theorem injective_liftBelow : Injective (liftBelow f g) := fun q q' h => by
  have h2 : q 2 = q' 2 := by
    rw [← liftBelow_apply_two (f := f) (g := g) q, h, liftBelow_apply_two]
  unfold liftBelow at h
  rw [h2] at h
  split_ifs at h
  exacts [(planeLift f).injective h, (planeLift g).injective h, h]

/-- Over the discs about the feet nothing is moved. -/
theorem liftBelow_eq_self (hf : IsFootFixing f) (hg : IsFootFixing g)
    {q : EuclideanSpace ℝ (Fin 3)} {e : ℝ × ℝ} (he : e ∈ endPoints)
    (h : (q 0 - e.1) ^ 2 + (q 1 - e.2) ^ 2 ≤ 1 / 100) : liftBelow f g q = q := by
  have key : ∀ {k : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}, IsFootFixing k → planeLift k q = q := fun {k} hk => by
    rw [planeLift_apply, hk.eq_self (q 0, q 1) e he h]
    ext i
    fin_cases i <;> rfl
  unfold liftBelow
  split_ifs
  exacts [key hf, key hg, rfl]

/-- The rounded rectangle lies over the depth `1 / 5`. -/
theorem neg_le_sin {φ : ℝ} (h : φ ∈ Icc 0 (π + 1 / 5)) : -(1 / 5) ≤ sin φ := by
  rcases le_total φ π with h1 | h1
  · linarith [sin_nonneg_of_nonneg_of_le_pi h.1 h1]
  · have := sin_le (x := φ - π) (by linarith)
    rw [sin_sub_pi] at this
    linarith [h.2]

/-- Near the plane the sides of the sheet are near the feet. -/
theorem exists_endPoint_near {φ y : ℝ} (hφ : |sin φ| ≤ 1 / 4) (hy : |(|y| - 1)| ≤ 1 / 50) :
    ∃ e ∈ endPoints, (straighten (axialPoint φ 1 y) 0 - e.1) ^ 2 +
      (straighten (axialPoint φ 1 y) 1 - e.2) ^ 2 < 1 / 100 := by
  have h1 : straighten (axialPoint φ 1 y) 0 = verticalStretch (sin φ) * cos φ := by
    simp [straighten_apply, axialPoint]
  have h2 : (verticalStretch (sin φ) * cos φ) ^ 2 = 1 := by
    rw [mul_pow, ← verticalStretch_sq hφ, cos_sq']
  have h3 : straighten (axialPoint φ 1 y) 1 = y := rfl
  obtain ⟨h4, h5⟩ := abs_le.1 hy
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at h4 h5
    refine ⟨(verticalStretch (sin φ) * cos φ, 1), ⟨h2, one_pow 2⟩, ?_⟩
    rw [h1, h3]
    nlinarith
  · rw [abs_of_nonpos h] at h4 h5
    refine ⟨(verticalStretch (sin φ) * cos φ, -1), ⟨h2, by norm_num⟩, ?_⟩
    rw [h1, h3]
    nlinarith

/-- A point of the rounded rectangle is on one of the two sides, near the caps, or on the top or the
bottom edge. -/
theorem rectangle_cases (a t : ℝ) :
    (99 / 100 < |rectangleSide t| ∧ |rectangleSide t| ≤ 199 / 200) ∨
      (|rectangleSide t| ≤ 199 / 200 ∧
        (rectangleAngle a t = a ∨ rectangleAngle a t = π + 1 / 5)) := by
  have h0 : |rectangleSide t| = 199 / 200 * |roundedSign (sin (2 * π * t))| := by
    rw [rectangleSide, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 199 / 200)]
  have h1 : |rectangleSide t| ≤ 199 / 200 := by
    linarith [abs_roundedSign_le (sin (2 * π * t))]
  by_cases hs : 3 / 5 < |sin (2 * π * t)|
  · exact .inl ⟨by linarith [lt_abs_roundedSign hs], h1⟩
  · refine .inr ⟨h1, ?_⟩
    have hc : 4 / 5 ≤ |cos (2 * π * t)| := by
      by_contra! hlt
      have h5 := sq_abs (sin (2 * π * t)) ▸ pow_le_pow_left₀ (abs_nonneg _) (not_lt.1 hs) 2
      have h6 := sq_abs (cos (2 * π * t)) ▸ pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
      linarith [cos_sq_add_sin_sq (2 * π * t)]
    rcases (abs_eq zero_le_one).1 (abs_roundedSign_of_le hc) with h | h
    · exact .inr (by rw [rectangleAngle, h]; ring)
    · exact .inl (by rw [rectangleAngle, h]; ring)

/-- **Near the rounded rectangle the moving map is a diffeomorphism.** -/
theorem exists_diffeomorph_outline (hf : IsFootFixing f) (hg : IsFootFixing g) {a : ℝ}
    (ha : a ∈ Ioo 0 π) (h : g = Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ∞ ∨ sin a < 1 / 16) (t : ℝ) :
    ∃ Θ : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3),
      (fun q => liftBelow f g (straighten q)) =ᶠ[𝓝 (axialPoint (rectangleAngle a t) 1
        (rectangleSide t))] Θ := by
  set φ := rectangleAngle a t
  set y := rectangleSide t
  set q₀ := straighten (axialPoint φ 1 y)
  have hφ := rectangleAngle_mem ha.2.le t
  have hz : q₀ 2 = sin φ := one_mul _
  have hcont : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 := by fun_prop
  obtain ⟨D, hD⟩ : ∃ D : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3),
      liftBelow f g =ᶠ[𝓝 q₀] D := by
    rcases rectangle_cases a t with ⟨h1, h2⟩ | ⟨-, h1 | h1⟩
    · refine ⟨Diffeomorph.refl _ _ _, ?_⟩
      by_cases h3 : 1 / 16 < sin φ
      · filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds (hz ▸ h3))] with q hq
        rw [liftBelow, if_neg (by linarith), if_neg (by linarith)]
        rfl
      · obtain ⟨e, he, h4⟩ := exists_endPoint_near (φ := φ) (y := y)
          (abs_le.2 ⟨by linarith [neg_le_sin ⟨ha.1.le.trans hφ.1, hφ.2⟩], by linarith⟩)
          (abs_le.2 ⟨by linarith, by linarith⟩)
        have h5 : Continuous fun q : EuclideanSpace ℝ (Fin 3) =>
          (q 0 - e.1) ^ 2 + (q 1 - e.2) ^ 2 := by fun_prop
        filter_upwards [h5.continuousAt.eventually (gt_mem_nhds h4)] with q hq
        exact liftBelow_eq_self hf hg he hq.le
    · have h2 : 0 < sin φ := (show φ = a from h1) ▸ sin_pos_of_pos_of_lt_pi ha.1 ha.2
      rcases h with rfl | h
      · refine ⟨Diffeomorph.refl _ _ _, ?_⟩
        filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds (hz ▸ h2))] with q hq
        rw [liftBelow, if_neg hq.not_gt]
        split_ifs
        · ext i
          fin_cases i <;> rfl
        · rfl
      · refine ⟨planeLift g, ?_⟩
        have h3 : sin φ < 1 / 16 := (show φ = a from h1) ▸ h
        filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds (hz ▸ h2)),
          hcont.continuousAt.eventually (gt_mem_nhds (hz ▸ h3))] with q hq hq'
        rw [liftBelow, if_neg hq.not_gt, if_pos hq']
    · refine ⟨planeLift f, ?_⟩
      have h2 : sin φ < 0 := by
        rw [show φ = π + 1 / 5 from h1, add_comm, sin_add_pi, neg_lt_zero]
        exact sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])
      filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds (hz ▸ h2))] with q hq
      rw [liftBelow, if_pos hq]
  exact ⟨straighten.trans D, straighten.continuous.continuousAt.eventually hD⟩

/-- On the sides of the rounded rectangle nothing is moved, and they are within `1 / 100` of the
caps. -/
theorem liftBelow_side (hf : IsFootFixing f) (hg : IsFootFixing g) {φ y : ℝ}
    (hφ : φ ∈ Icc 0 (π + 1 / 5)) (hy : 99 / 100 < |y|) (hy' : |y| ≤ 199 / 200) :
    liftBelow f g (straighten (axialPoint φ 1 y)) = straighten (axialPoint φ 1 y) ∧
      capDistSq (straighten (axialPoint φ 1 y)) < 1 / 6400 := by
  refine ⟨?_, ?_⟩
  · by_cases h3 : 1 / 16 < sin φ
    · have h4 : straighten (axialPoint φ 1 y) 2 = sin φ := one_mul _
      rw [liftBelow, if_neg (by linarith), if_neg (by linarith)]
    · obtain ⟨e, he, h4⟩ := exists_endPoint_near (φ := φ) (y := y)
        (abs_le.2 ⟨by linarith [neg_le_sin hφ], by linarith⟩)
        (abs_le.2 ⟨by linarith, by linarith⟩)
      exact liftBelow_eq_self hf hg he h4.le
  · rw [capDistSq, Diffeomorph.symm_apply_apply]
    change (√((1 * cos φ) ^ 2 + (1 * sin φ) ^ 2) - 1) ^ 2 + (|y| - 1) ^ 2 < 1 / 6400
    rw [one_mul, one_mul, cos_sq_add_sin_sq, sqrt_one]
    nlinarith

/-- Near the plane a plat consists of the vertical lines over the feet. -/
theorem mem_platSet_iff_endPoints (hf : f '' endPoints = endPoints) {q : EuclideanSpace ℝ (Fin 3)}
    (hz : |q 2| ≤ 1 / 4) : q ∈ platSet f ↔ (q 0, q 1) ∈ endPoints := by
  obtain ⟨b, rfl⟩ := straighten.surjective q
  rw [mem_platSet_iff_of_le hf (abs_le.1 hz).2, ← straighten_mem_image_iff hf hz]
  exact ((show Injective straighten from straighten.injective).mem_set_image).trans
    (straighten_mem_endPoints (q := b) hz).symm

/-- The moved sheet meets a plat only at the caps. -/
theorem liftBelow_notMem_platSet {k : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} (hf : f '' endPoints = endPoints)
    (hg : g '' endPoints = endPoints) (hk : k '' endPoints = endPoints)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : -(1 / 4) ≤ p 2) (hy : p 1 ^ 2 ≠ 1) :
    liftBelow f g (straighten p) ∉ platSet k := by
  intro h
  by_cases h4 : p 2 ≤ 1 / 4
  · rw [mem_platSet_iff_endPoints hk (by rw [liftBelow_apply_two]; exact abs_le.2 ⟨hp, h4⟩)] at h
    have h5 : (straighten p 0, straighten p 1) ∈ endPoints := by
      unfold liftBelow at h
      split_ifs at h
      exacts [(mem_endPoints_iff hf _).1 h, (mem_endPoints_iff hg _).1 h, h]
    exact hy h5.2
  · have h5 : straighten p 2 = p 2 := rfl
    rw [liftBelow, if_neg (by linarith), if_neg (by linarith),
      mem_platSet_iff_of_nonneg hk (by linarith)] at h
    obtain ⟨p', hp', e⟩ := h
    exact hy (straighten.injective e ▸ hp'.2)

/-! ### The outlines -/

/-- The points of an outline. -/
def outlinePoint (f g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (a t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  liftBelow f g (straighten (axialPoint (rectangleAngle a t) 1 (rectangleSide t)))

/-- The framing of an outline. -/
def outlineNormal (f g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (a t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (fun q => liftBelow f g (straighten q))
    (axialPoint (rectangleAngle a t) 1 (rectangleSide t)) (rectangleNormal a t)

theorem outline_eq (f g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (a : ℝ) : outline f g a =
    range fun t => spaceFramedPoint (outlinePoint f g a t) (outlineNormal f g a t) :=
  congrArg range (funext fun _ => tangentMap_spaceFramedPoint _ _ _)

/-- **An outline is a framed circle.** -/
theorem isSpaceKnot_outline (hf : IsFootFixing f) (hg : IsFootFixing g) {a : ℝ}
    (ha : a ∈ Ioo 0 π) (h : g = Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ∞ ∨ sin a < 1 / 16) :
    IsSpaceKnot (outlinePoint f g a) (outlineNormal f g a) :=
  (isSpaceKnot_rectangle ha.1.le ha.2.le).map (injective_liftBelow.comp straighten.injective)
    (exists_diffeomorph_outline hf hg ha h)

theorem outlinePoint_apply_two (a t : ℝ) : outlinePoint f g a t 2 = sin (rectangleAngle a t) :=
  (liftBelow_apply_two _).trans (one_mul _)

theorem outlinePoint_notMem_platSet (hf : IsFootFixing f) (hg : IsFootFixing g)
    {k : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} (hk : k '' endPoints = endPoints) {a : ℝ} (ha : a ∈ Ioo 0 π)
    (t : ℝ) : outlinePoint f g a t ∉ platSet k := by
  have h := rectangleAngle_mem ha.2.le t
  refine liftBelow_notMem_platSet hf.image_endPoints hg.image_endPoints hk ?_ ?_
  · change -(1 / 4) ≤ 1 * sin (rectangleAngle a t)
    linarith [neg_le_sin ⟨ha.1.le.trans h.1, h.2⟩]
  · change rectangleSide t ^ 2 ≠ 1
    have h1 : |rectangleSide t| ≤ 199 / 200 := (rectangle_cases a t).elim And.right And.left
    rw [← sq_abs]
    nlinarith [abs_nonneg (rectangleSide t)]

/-- Only the top edge of an outline can meet the regions. -/
theorem rectangleAngle_eq_of_mem (hf : IsFootFixing f) (hg : IsFootFixing g) {a t : ℝ}
    (ha : a ∈ Ioo 0 π) (h : outlinePoint f g a t ∈ lowerRegion ∪ upperRegion) :
    rectangleAngle a t = a := by
  have hm := rectangleAngle_mem ha.2.le t
  rcases rectangle_cases a t with ⟨h1, h2⟩ | ⟨-, h1 | h1⟩
  · obtain ⟨h3, h4⟩ := liftBelow_side hf hg ⟨ha.1.le.trans hm.1, hm.2⟩ h1 h2
    rw [outlinePoint, h3] at h
    rcases h with h | h
    exacts [absurd h.2.2 h4.not_gt, absurd h.2 h4.not_gt]
  · exact h1
  · have h2 := (lowerRegion_union_upperRegion_subset h).1
    have h3 : 0 < sin (1 / 5) := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])
    change 0 < outlinePoint f g a t 2 at h2
    rw [outlinePoint_apply_two, h1, add_comm, sin_add_pi] at h2
    linarith

/-! ### The base cuff -/

/-- The points of the base cuff. -/
def baseCuffPoint (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  straighten (axialPoint (π + 1 / 16) (1 + 1 / 100 * cos (2 * π * t))
    (-1 + 1 / 100 * sin (2 * π * t)))

/-- The base cuff is a little below the plane. -/
theorem baseCuffPoint_apply_two (t : ℝ) : baseCuffPoint t 2 ∈ Ioo (-(1 / 10)) 0 := by
  have h : baseCuffPoint t 2 = (1 + 1 / 100 * cos (2 * π * t)) * -sin (1 / 16) := by
    rw [← sin_add_pi, add_comm (1 / 16 : ℝ)]
    rfl
  have h1 : 0 < sin (1 / 16) := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])
  have h2 : sin (1 / 16) ≤ 1 / 16 := sin_le (by norm_num)
  rw [h]
  constructor <;> nlinarith [neg_one_le_cos (2 * π * t), cos_le_one (2 * π * t)]

/-- The base cuff meets the cylinder through the caps only in its outermost points. -/
theorem eq_zero_of_axialPoint {φ c y : ℝ} (hc : |c| ≤ 1)
    (h : axialPoint φ (1 + 1 / 100 * c) y 0 ^ 2 + axialPoint φ (1 + 1 / 100 * c) y 2 ^ 2 = 1) :
    c = 0 := by
  change ((1 + 1 / 100 * c) * cos φ) ^ 2 + ((1 + 1 / 100 * c) * sin φ) ^ 2 = 1 at h
  have h1 : c * (1 / 50 + 1 / 10000 * c) = 0 := by
    linear_combination h - (1 + 1 / 100 * c) ^ 2 * sin_sq_add_cos_sq φ
  exact (mul_eq_zero.1 h1).resolve_right (by linarith [(abs_le.1 hc).1])

theorem baseCuffPoint_notMem_platSet {k : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} (hk : k '' endPoints = endPoints)
    (t : ℝ) : baseCuffPoint t ∉ platSet k := by
  obtain ⟨h1, h2⟩ := baseCuffPoint_apply_two t
  have hz : |baseCuffPoint t 2| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [mem_platSet_iff_endPoints hk hz]
  intro h
  obtain ⟨h3, h4⟩ := (straighten_mem_endPoints (q := axialPoint _ _ _) hz).1 h
  have h5 := eq_zero_of_axialPoint (φ := π + 1 / 16) (c := cos (2 * π * t)) (abs_cos_le_one _) h3
  have h6 : (-1 + 1 / 100 * sin (2 * π * t)) ^ 2 = 1 := h4
  have h7 := sin_sq_add_cos_sq (2 * π * t)
  rw [h5] at h7
  nlinarith [sin_le_one (2 * π * t)]

/-- The base cuff does not meet the outlines. -/
theorem outlinePoint_ne_baseCuffPoint (hf : IsFootFixing f) (hg : IsFootFixing g) {a : ℝ}
    (ha : a ∈ Ioo 0 π) (t s : ℝ) : outlinePoint f g a t ≠ baseCuffPoint s := by
  intro h
  have hm := rectangleAngle_mem ha.2.le t
  have hz : sin (rectangleAngle a t) ∈ Ioo (-(1 / 10)) 0 := by
    rw [← outlinePoint_apply_two (f := f) (g := g), h]
    exact baseCuffPoint_apply_two s
  rcases rectangle_cases a t with ⟨h1, h2⟩ | ⟨-, h1 | h1⟩
  · rw [outlinePoint, (liftBelow_side hf hg ⟨ha.1.le.trans hm.1, hm.2⟩ h1 h2).1] at h
    have h3 : axialPoint _ _ _ = axialPoint _ _ _ := straighten.injective h
    have h4 : rectangleSide t = -1 + 1 / 100 * sin (2 * π * s) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h3
    have h5 := eq_zero_of_axialPoint (c := cos (2 * π * s)) (abs_cos_le_one _) (by
      rw [← h3]
      change (1 * cos _) ^ 2 + (1 * sin _) ^ 2 = (1 : ℝ)
      rw [one_mul, one_mul, cos_sq_add_sin_sq])
    have h6 := sin_sq_add_cos_sq (2 * π * s)
    rw [h5] at h6
    rw [h4, abs_of_neg (by linarith [sin_le_one (2 * π * s)])] at h1 h2
    nlinarith
  · rw [h1] at hz
    exact (sin_pos_of_pos_of_lt_pi ha.1 ha.2).not_gt hz.2
  · rw [h1, add_comm, sin_add_pi] at hz
    have := sin_gt_sub_cube (x := 1 / 5) (by norm_num)
    linarith [hz.1]

theorem topAngle_mem (c : Bool) : topAngle c ∈ Icc (1 / 32) (π - 1 / 32) := by
  cases c
  · exact ⟨le_rfl, show (1 / 32 : ℝ) ≤ π - 1 / 32 by linarith [pi_gt_three]⟩
  · exact ⟨show (1 / 32 : ℝ) ≤ π - 1 / 32 by linarith [pi_gt_three], le_rfl⟩

theorem sin_topAngle (c : Bool) : sin (topAngle c) = sin (1 / 32) := by
  cases c
  exacts [rfl, sin_pi_sub _]

theorem Icc_subset_Ioo_zero_pi : Icc (1 / 32) (π - 1 / 32) ⊆ Ioo 0 π := fun _ h =>
  ⟨by linarith [h.1], by linarith [h.2]⟩

theorem IsFootFixing.image_quarterTurn_trans (hf : IsFootFixing f) :
    (quarterTurn.trans f) '' endPoints = endPoints := by
  have h : quarterTurn '' endPoints = endPoints := twistWord_image false []
  rw [Diffeomorph.coe_trans, image_comp, h, hf.image_endPoints]

variable {K : Canon.Knot}

/-- The outlines are links off the plat and off the regions, with and without the base cuff. -/
theorem isLinkIn_outline (hf : IsFootFixing f) (hg : IsFootFixing g)
    (hK : K.1.image = platSet (quarterTurn.trans f)) (c : Bool) :
    IsLinkIn (K.1.image ∪ (lowerRegion ∪ upperRegion))ᶜ (outline f g (topAngle c)) ∧
      IsLinkIn (K.1.image ∪ (lowerRegion ∪ upperRegion))ᶜ
        (outline f g (topAngle c) ∪ baseCuff) := by
  have hk := hf.image_quarterTurn_trans
  have ha := Icc_subset_Ioo_zero_pi (topAngle_mem c)
  have h1 : IsLinkIn (range (outlinePoint f g (topAngle c))) (outline f g (topAngle c)) := by
    rw [outline_eq]
    exact (isSpaceKnot_outline hf hg ha (.inr (by
      rw [sin_topAngle]
      exact (sin_le (by norm_num)).trans_lt (by norm_num)))).isLinkIn mem_range_self
  have h2 : IsLinkIn (range baseCuffPoint) baseCuff :=
    isLinkIn_cuff (by norm_num) mem_range_self
  have h3 : range (outlinePoint f g (topAngle c)) ⊆
      (K.1.image ∪ (lowerRegion ∪ upperRegion))ᶜ := by
    rintro _ ⟨t, rfl⟩ (h | h)
    · exact outlinePoint_notMem_platSet hf hg hk ha t (hK ▸ h)
    · have h4 := outlinePoint_apply_two (f := f) (g := g) (topAngle c) t
      rw [rectangleAngle_eq_of_mem hf hg ha h, sin_topAngle] at h4
      rcases h with h | h
      exacts [h.2.1.ne h4, h.1.ne' h4]
  have h4 : range baseCuffPoint ⊆ (K.1.image ∪ (lowerRegion ∪ upperRegion))ᶜ := by
    rintro _ ⟨t, rfl⟩ (h | h)
    · exact baseCuffPoint_notMem_platSet hk t (hK ▸ h)
    · exact (baseCuffPoint_apply_two t).2.not_gt (lowerRegion_union_upperRegion_subset h).1
  refine ⟨h1.mono h3, (h1.union h2 (disjoint_left.2 ?_)).mono (union_subset h3 h4)⟩
  rintro _ ⟨t, rfl⟩ ⟨s, h⟩
  exact outlinePoint_ne_baseCuffPoint hf hg ha t s h.symm

end Canon.PlatModel
