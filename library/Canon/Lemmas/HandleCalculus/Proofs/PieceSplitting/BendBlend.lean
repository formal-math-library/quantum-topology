/-
A bend blended with the function of a tube about the oval of its sweep.
-/
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.BendOval
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The birth blended with a tube about the oval

Next to the oval the tube of the sweep of a bend has the squared radius as a function of the
product of the coordinates.  Outwards this function goes over into a high constant plus a small
multiple of the birth, reached from below.  The blend has one more kind of critical point, near
the outer end of the transition below the lower end of the oval: it is non-degenerate with two
positive squares.

## Main definitions

* `HandleCalculus.PieceSplitting.tubeLevel`, `blendShare`, `blendProfile`: the profiles.
* `HandleCalculus.PieceSplitting.blendTop c κ k`: the blend.

## Main results

* `HandleCalculus.PieceSplitting.exists_blend_critical`: its critical points in the transition.
-/

open Set Function Filter Real
open scoped ContDiff Topology

noncomputable section

namespace HandleCalculus.PieceSplitting

open Canon Canon.BirthModel

/-- The squared radius of a tube less `9 / 16`, as a function of the squared squashed radius. -/
def tubeLevel (p : ℝ) : ℝ := p / (1 - p) - 9 / 16

/-- The share of the birth: none up to `37 / 100`, all from `2 / 5` on. -/
def blendShare (p : ℝ) : ℝ := smoothTransition ((p - 37 / 100) / (3 / 100))

/-- The tube going over into `c + κ * F`, reached from below at `9 / 20`. -/
def blendProfile (c κ p F : ℝ) : ℝ :=
  (1 - blendShare p) * tubeLevel p + blendShare p * (c + κ * F - expNegInvGlue (9 / 20 - p))

/-- The birth in the cut-off. -/
def birthTop (x : Space) : ℝ := x 0 ^ 3 / 3 - x 0 + x 1 ^ 2 - x 2 ^ 2

/-- The blend about the oval, for tubes of the squared product `k`. -/
def blendTop (c κ k : ℝ) (x : Space) : ℝ :=
  blendProfile c κ (ovalProduct x / k) (birthTop x)

/-- The derivative of the profile in the squared radius. -/
def blendRate (c κ p F : ℝ) : ℝ :=
  (1 - blendShare p) * ((1 - p) ^ 2)⁻¹ + blendShare p * deriv expNegInvGlue (9 / 20 - p) +
    deriv blendShare p * (c + κ * F - expNegInvGlue (9 / 20 - p) - tubeLevel p)

/-- The share is smooth. -/
theorem contDiff_blendShare : ContDiff ℝ ∞ blendShare :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The share lies between nought and one, grows, and is one from `2 / 5` on. -/
theorem blendShare_spec (p : ℝ) : blendShare p ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ deriv blendShare p ∧
    (2 / 5 ≤ p → blendShare p = 1) := by
  refine ⟨⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, ?_, fun h =>
    smoothTransition.one_of_one_le (by rw [le_div_iff₀] <;> linarith)⟩
  exact Monotone.deriv_nonneg (fun a b h => smoothTransition.monotone (by gcongr))

/-- The slope and the curvature of the flat end. -/
theorem expNegInvGlue_derivs (t : ℝ) :
    deriv expNegInvGlue t = t⁻¹ ^ 2 * expNegInvGlue t ∧
      deriv (deriv expNegInvGlue) t = (t⁻¹ ^ 4 - 2 * t⁻¹ ^ 3) * expNegInvGlue t := by
  have h1 : deriv expNegInvGlue = fun s => s⁻¹ ^ 2 * expNegInvGlue s := funext fun s =>
    HasDerivAt.deriv (by simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 s)
  refine ⟨congrFun h1 t, ?_⟩
  rw [h1]
  refine HasDerivAt.deriv ?_
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (Polynomial.X ^ 2) t
  simp at h
  simp only [inv_pow]
  exact h.congr_deriv (by ring)

/-- The derivative of the blend. -/
theorem hasFDerivAt_blendTop {c κ k : ℝ} {x : Space} (hx : x 0 < 6)
    (hp : ovalProduct x / k < 1) :
    HasFDerivAt (blendTop c κ k)
      ((blendShare (ovalProduct x / k) * κ * (x 0 ^ 2 - 1) +
          blendRate c κ (ovalProduct x / k) (birthTop x) / k *
            (planeSlope x * x 1 ^ 2 + 3 / 8 * ovalLift x * productFactor x)) •
          (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ) +
        (2 * x 1 * (blendShare (ovalProduct x / k) * κ +
          blendRate c κ (ovalProduct x / k) (birthTop x) / k * ovalPlane x)) •
          (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ) +
        (x 2 * (-2 * blendShare (ovalProduct x / k) * κ +
          blendRate c κ (ovalProduct x / k) (birthTop x) / k *
            (planeSideSlope x * x 1 ^ 2 + 3 / 8 * ovalLift x * sideFactor x))) •
          (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ)) x := by
  have hP := fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hF := ((((hP 0).pow 3).mul_const (3 : ℝ)⁻¹).sub (hP 0)).add ((hP 1).pow 2) |>.sub
    ((hP 2).pow 2)
  have hq : HasFDerivAt (fun y => ovalProduct y / k) _ x :=
    ((hasFDerivAt_ovalProduct hx).mul_const k⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [div_eq_mul_inv])
  have hd : 1 - ovalProduct x / k ≠ 0 := by linarith
  have hG := (((hasDerivAt_id (ovalProduct x / k)).div
    ((hasDerivAt_id (ovalProduct x / k)).const_sub 1) hd).sub_const
    (9 / 16 : ℝ)).comp_hasFDerivAt x hq
  have hw := ((contDiff_blendShare.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x hq
  have he := ((expNegInvGlue.contDiff (n := ⊤)).differentiable (by simp)
    (9 / 20 - ovalProduct x / k)).hasDerivAt.comp_hasFDerivAt x (hq.const_sub (9 / 20))
  have h := (((hasFDerivAt_const (1 : ℝ) x).sub hw).mul hG).add
    (hw.mul (((hF.const_mul κ).const_add c).sub he))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => by
    simp [blendTop, blendProfile, birthTop, tubeLevel, div_eq_mul_inv])).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  simp [blendRate, tubeLevel, birthTop, div_eq_mul_inv]
  field_simp
  ring

/-- On the slab the birth is less than two hundred. -/
theorem abs_birthTop_le {ε : ℝ} {x : Space} (hx : x ∈ ovalSlab ε) : |birthTop x| ≤ 200 := by
  obtain ⟨h0, h1, h2, -⟩ := hx
  rw [abs_le] at h0 h1 h2 ⊢
  constructor <;> simp only [birthTop] <;>
    nlinarith [mul_nonneg (show 0 ≤ x 0 + 5 by linarith) (show 0 ≤ 5 - x 0 by linarith)]

/-- In the transition the profile rises with the squared radius. -/
theorem blendRate_bounds {c κ p F : ℝ} (hc : 3 ≤ c) (hκ : κ ∈ Icc (0 : ℝ) (1 / 200))
    (hF : |F| ≤ 200) (hp : p ∈ Ioo (9 / 25 : ℝ) (9 / 20)) :
    min 1 (deriv expNegInvGlue (9 / 20 - p)) ≤ blendRate c κ p F ∧
      0 < blendRate c κ p F ∧ (2 / 5 ≤ p → blendRate c κ p F = deriv expNegInvGlue (9 / 20 - p) ∧
        blendShare p = 1) := by
  obtain ⟨⟨hw0, hw1⟩, hwd, hwone⟩ := blendShare_spec p
  have hη : 0 < deriv expNegInvGlue (9 / 20 - p) := by
    rw [(expNegInvGlue_derivs _).1]
    exact mul_pos (pow_pos (inv_pos.2 (by linarith [hp.2])) 2)
      (expNegInvGlue.pos_of_pos (by linarith [hp.2]))
  have hG : 1 ≤ ((1 - p) ^ 2)⁻¹ :=
    (one_le_inv₀ (by nlinarith [hp.2])).2 (by nlinarith [hp.1, hp.2])
  have hlast : 0 ≤ deriv blendShare p * (c + κ * F - expNegInvGlue (9 / 20 - p) - tubeLevel p) := by
    refine mul_nonneg hwd ?_
    have hkF : -1 ≤ κ * F := by nlinarith [abs_le.1 hF, hκ.1, hκ.2]
    have he : expNegInvGlue (9 / 20 - p) ≤ 1 := by
      rw [expNegInvGlue, if_neg (by linarith [hp.2])]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (by linarith [hp.2])))
    have ht : tubeLevel p ≤ 1 := by
      rw [tubeLevel, sub_le_iff_le_add, div_le_iff₀ (by linarith [hp.2])]
      linarith [hp.2]
    linarith
  set m := min 1 (deriv expNegInvGlue (9 / 20 - p))
  have hm : 0 < m := lt_min one_pos hη
  have hlow : m ≤ blendRate c κ p F := by
    have h1 : (1 - blendShare p) * m ≤ (1 - blendShare p) * ((1 - p) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hG) (by linarith)
    have h2 : blendShare p * m ≤ blendShare p * deriv expNegInvGlue (9 / 20 - p) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hw0
    simp only [blendRate]
    linarith
  refine ⟨hlow, hm.trans_le hlow, fun h25 => ?_⟩
  have h1 := hwone h25
  have : deriv blendShare p = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall fun q => by
    rw [h1]; exact (blendShare_spec q).1.2)
  simp [blendRate, h1, this]

/-- The quartic square which is the product on the axis. -/
def axisProduct (s : ℝ) : ℝ := ((s ^ 2 - 1) * (s ^ 2 - 9)) ^ 2 / 576

/-- It is smooth. -/
theorem contDiff_axisProduct : ContDiff ℝ ∞ axisProduct := by
  unfold axisProduct; fun_prop

/-- Its slope is that of the product along the axis. -/
theorem hasDerivAt_axisProduct {x : Space} (h1 : x 1 = 0) (h2 : x 2 = 0) (hx : x 0 < 6) :
    HasDerivAt axisProduct (3 / 8 * ovalLift x * productFactor x) (x 0) ∧
      axisProduct (x 0) = ovalProduct x ∧
      HasDerivAt (fun s : ℝ => axisPoint s) (EuclideanSpace.single 0 1) (x 0) ∧
      axisPoint (x 0) = x := by
  have ex : axisPoint (x 0) = x := by ext i; fin_cases i <;> simp [axisPoint, h1, h2]
  have e : (fun s : ℝ => axisPoint s) = fun s => s • (EuclideanSpace.single 0 1 : Space) := by
    funext s; ext i; fin_cases i <;> simp [axisPoint]
  have hax : HasDerivAt (fun s : ℝ => axisPoint s) (EuclideanSpace.single 0 1) (x 0) := by
    rw [e]
    simpa using (hasDerivAt_id (x 0)).smul_const (EuclideanSpace.single 0 1 : Space)
  refine ⟨?_, by rw [axisProduct, ← ovalProduct_axisPoint hx, ex], hax, ex⟩
  have h := (hasFDerivAt_ovalProduct (x := axisPoint (x 0))
    (by simpa [axisPoint] using hx)).comp_hasDerivAt (x 0) hax
  have hev : axisProduct =ᶠ[𝓝 (x 0)] ovalProduct ∘ fun s => axisPoint s := by
    filter_upwards [eventually_lt_nhds hx] with s hs
    exact (ovalProduct_axisPoint hs).symm
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [ex]
  simp [h1, h2]

/-- A critical point in the transition is on the axis beyond the lower end of the oval, and the
rate there balances the birth. -/
theorem critical_blendTop {ε c κ k : ℝ} {x : Space}
    (hslab : 0 < ovalPlane x ∧
      (0 < (x 0 ^ 2 - 1) * sideFactor x + 2 * productFactor x) ∧
      (x 2 = 0 → x 0 < -1 →
        productFactor x < 0 ∧ -2 * productFactor x - (x 0 ^ 2 - 1) * sideFactor x < 0) ∧
      (x 2 = 0 → -1 ≤ x 0 → 0 < productFactor x ∧ 0 < x 0))
    (hk : 0 < k) (hc : 3 ≤ c) (hκ : κ ∈ Ioc (0 : ℝ) (1 / 200)) (hx : x ∈ ovalSlab ε)
    (hp : ovalProduct x / k ∈ Ioo (9 / 25 : ℝ) (9 / 20))
    (hcrit : fderiv ℝ (blendTop c κ k) x = 0) :
    x 1 = 0 ∧ x 2 = 0 ∧ x 0 < -1 ∧ ovalLift x ≠ 0 ∧
      blendRate c κ (ovalProduct x / k) (birthTop x) * (3 / 8 * ovalLift x * productFactor x) =
        -(blendShare (ovalProduct x / k) * κ * (x 0 ^ 2 - 1) * k) := by
  have hx6 : x 0 < 6 := by linarith [abs_le.1 hx.1]
  set w := blendShare (ovalProduct x / k)
  set R := blendRate c κ (ovalProduct x / k) (birthTop x) / k with hR
  obtain ⟨-, hRpos, -⟩ := blendRate_bounds hc ⟨hκ.1.le, hκ.2⟩ (abs_birthTop_le hx) hp
  have hR0 : 0 < R := div_pos hRpos hk
  obtain ⟨hA, hcross, -, hright⟩ := hslab
  rw [(hasFDerivAt_blendTop (c := c) (κ := κ) hx6 (hp.2.trans (by norm_num))).fderiv] at hcrit
  have e0 := DFunLike.congr_fun hcrit (EuclideanSpace.single 0 1)
  have e1 := DFunLike.congr_fun hcrit (EuclideanSpace.single 1 1)
  have e2 := DFunLike.congr_fun hcrit (EuclideanSpace.single 2 1)
  simp at e0 e1 e2
  change w * κ * (x 0 ^ 2 - 1) + R * _ = 0 at e0
  change x 1 = 0 ∨ w * κ + R * _ = 0 at e1
  change x 2 = 0 ∨ -(2 * w * κ) + R * _ = 0 at e2
  have hw : 0 ≤ w := (blendShare_spec _).1.1
  have h1 : x 1 = 0 := e1.resolve_right fun e => by
    nlinarith [mul_pos hR0 hA, mul_nonneg hw hκ.1.le]
  simp only [h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    at e0 e2
  have hu : ovalLift x ≠ 0 := fun e => by
    have : ovalProduct x = 0 := by simp [ovalProduct, e, h1]
    rw [this, zero_div] at hp
    linarith [hp.1]
  have h2 : x 2 = 0 := e2.resolve_right fun e => by
    have : R * (3 / 8 * ovalLift x) *
        ((x 0 ^ 2 - 1) * sideFactor x + 2 * productFactor x) = 0 := by
      linear_combination (x 0 ^ 2 - 1) * e + 2 * e0
    simp [hR0.ne', hu, hcross.ne'] at this
  refine ⟨h1, h2, ?_, hu, ?_⟩
  · by_contra h
    obtain ⟨hpf, h0⟩ := hright h2 (not_lt.1 h)
    have el : ovalLift x = (x 0 - 1) * (x 0 + 3) / 3 := by simp [ovalLift, h2]; ring
    have hsign : 0 ≤ (x 0 ^ 2 - 1) * ovalLift x := by
      rw [el, show (x 0 ^ 2 - 1) * ((x 0 - 1) * (x 0 + 3) / 3) =
        (x 0 - 1) ^ 2 * ((x 0 + 1) * (x 0 + 3)) / 3 by ring]
      positivity
    have hh : 0 < R * (3 / 8 * productFactor x) := by positivity
    nlinarith [mul_pos hh (pow_two_pos_of_ne_zero hu), congrArg (· * ovalLift x) e0,
      mul_nonneg (mul_nonneg hw hκ.1.le) hsign]
  · rw [show blendRate c κ (ovalProduct x / k) (birthTop x) = R * k from
      (div_mul_cancel₀ _ hk.ne').symm]
    linear_combination k * e0

/-- For a small multiple of the birth a critical point is so near the outer end that the flat end
decides the second derivative along the axis. -/
theorem exists_blend_end {ε : ℝ}
    (hslab : ∀ x ∈ ovalSlab ε, 0 < ovalPlane x ∧
      (0 < (x 0 ^ 2 - 1) * sideFactor x + 2 * productFactor x) ∧
      (x 2 = 0 → x 0 < -1 →
        productFactor x < 0 ∧ -2 * productFactor x - (x 0 ^ 2 - 1) * sideFactor x < 0) ∧
      (x 2 = 0 → -1 ≤ x 0 → 0 < productFactor x ∧ 0 < x 0))
    (hε : ε ≤ 1 / 2) {k : ℝ} (hk : 0 < k) :
    ∃ κ₀ ∈ Ioc (0 : ℝ) (1 / 200), ∀ c ≥ (3 : ℝ), ∀ κ ∈ Ioo 0 κ₀, ∀ x ∈ ovalSlab ε,
      ovalProduct x / k ∈ Ioo (9 / 25 : ℝ) (9 / 20) → fderiv ℝ (blendTop c κ k) x = 0 →
      x 1 = 0 ∧ x 2 = 0 ∧ x 0 < -1 ∧ 2 / 5 < ovalProduct x / k ∧
        deriv (deriv axisProduct) (x 0) / k -
          ((9 / 20 - ovalProduct x / k)⁻¹ ^ 2 - 2 * (9 / 20 - ovalProduct x / k)⁻¹) *
            (deriv axisProduct (x 0) / k) ^ 2 < 0 := by
  -- where the critical points can be
  set J : Set Space := axisPoint '' Icc (-5 : ℝ) (-1)
  have hJ : IsCompact J := isCompact_Icc.image (by unfold axisPoint; fun_prop)
  have hcl : ∀ x ∈ J, ContinuousAt ovalLift x ∧ ContinuousAt ovalProduct x := by
    rintro _ ⟨s, hs, rfl⟩
    have : axisPoint s 0 < 6 := by simp [axisPoint]; linarith [hs.2]
    exact ⟨(hasFDerivAt_ovalLift this).continuousAt,
      (hasFDerivAt_ovalProduct this).continuousAt⟩
  set L : Set Space :=
    J ∩ (ovalLift ⁻¹' Icc (-ε) ε) ∩ ((fun x => ovalProduct x / k) ⁻¹' Ici (9 / 25))
  have hL : IsCompact L :=
    hJ.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed
      (fun x hx => ((hcl x hx.1).2.div_const k).continuousWithinAt)
      (ContinuousOn.preimage_isClosed_of_isClosed
        (fun x hx => (hcl x hx).1.continuousWithinAt) hJ.isClosed isClosed_Icc) isClosed_Ici)
      (inter_subset_left.trans inter_subset_left)
  have hne : ∀ x ∈ L, deriv axisProduct (x 0) / k ≠ 0 := by
    rintro x ⟨⟨⟨s, hs, rfl⟩, hu⟩, hp⟩
    have hu' : |ovalLift (axisPoint s)| ≤ ε := abs_le.2 hu
    have hxs : axisPoint s ∈ ovalSlab ε := by
      refine ⟨?_, by simp [axisPoint], by simp [axisPoint], hu'⟩
      simp [axisPoint, abs_le]
      constructor <;> linarith [hs.1, hs.2]
    have h2 : axisPoint s 2 = 0 := by simp [axisPoint]
    rw [(hasDerivAt_axisProduct (by simp [axisPoint]) h2
      (by simp [axisPoint]; linarith [hs.2])).1.deriv]
    have hu0 : ovalLift (axisPoint s) ≠ 0 := fun e => by
      have : ovalProduct (axisPoint s) = 0 := by
        simp [ovalProduct, e, show axisPoint s 1 = 0 by simp [axisPoint]]
      rw [mem_preimage, mem_Ici, this, zero_div] at hp
      linarith
    have h0 : axisPoint s 0 < -1 := by
      refine (show axisPoint s 0 ≤ -1 by simp [axisPoint]; exact hs.2).lt_of_ne fun e => ?_
      simp [ovalLift, h2, e] at hu'
      norm_num at hu'
      linarith
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hu0)
      ((hslab _ hxs).2.2.1 h2 h0).1.ne) hk.ne'
  have hd2 := (contDiff_infty_iff_deriv.1 contDiff_axisProduct).2
  have hco : Continuous fun x : Space => x 0 := by fun_prop
  obtain ⟨m, hm, hmQ⟩ : ∃ m > 0, ∀ x ∈ L, m ≤ |deriv axisProduct (x 0) / k| := by
    rcases L.eq_empty_or_nonempty with hL0 | hn
    · exact ⟨1, one_pos, fun x hx => by simp [hL0] at hx⟩
    obtain ⟨a, ha, hmin⟩ := hL.exists_isMinOn hn
      (((hd2.continuous.comp hco).div_const k).abs.continuousOn)
    exact ⟨_, abs_pos.2 (hne a ha), fun x hx => isMinOn_iff.1 hmin x hx⟩
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn
    (f := fun x : Space => deriv (deriv axisProduct) (x 0) / k)
    (((hd2.continuous_deriv (by simp)).comp hco).div_const k).continuousOn
  -- how near the outer end the flat end wins
  set S := (max M 0 + 1) / m ^ 2 + 3
  have hS : 3 < S := by
    have : 0 < (max M 0 + 1) / m ^ 2 := by positivity
    linarith
  set t₀ := min (1 / 20) S⁻¹
  have ht₀ : 0 < t₀ := lt_min (by norm_num) (inv_pos.2 (by linarith))
  obtain ⟨μ, hμ, hμe⟩ : ∃ μ > 0, ∀ t ∈ Icc t₀ (9 / 100), μ ≤ deriv expNegInvGlue t := by
    obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 ((min_le_left _ _).trans (by norm_num : (1 / 20 : ℝ) ≤ 9 / 100)))
      (((expNegInvGlue.contDiff (n := ⊤)).continuous_deriv (by simp)).continuousOn
        (s := Icc t₀ (9 / 100 : ℝ)))
    refine ⟨_, ?_, fun t ht => isMinOn_iff.1 hmin t ht⟩
    rw [(expNegInvGlue_derivs a).1]
    have : 0 < a := ht₀.trans_le ha.1
    exact mul_pos (pow_pos (inv_pos.2 this) 2) (expNegInvGlue.pos_of_pos this)
  refine ⟨min (1 / 200) (min 1 μ * m / 25), ⟨lt_min (by norm_num) (by positivity),
    min_le_left _ _⟩, fun c hc κ hκ x hx hp hcrit => ?_⟩
  have hκI : κ ∈ Ioc (0 : ℝ) (1 / 200) := ⟨hκ.1, (hκ.2.trans_le (min_le_left _ _)).le⟩
  obtain ⟨h1, h2, hlt, -, hbal⟩ := critical_blendTop (hslab x hx) hk hc hκI hx hp hcrit
  obtain ⟨hRlow, hRpos, -⟩ := blendRate_bounds hc ⟨hκI.1.le, hκI.2⟩ (abs_birthTop_le hx) hp
  have hx6 : x 0 < 6 := by linarith [abs_le.1 hx.1]
  obtain ⟨hdQ, -, -, ex⟩ := hasDerivAt_axisProduct h1 h2 hx6
  have hxL : x ∈ L :=
    ⟨⟨⟨x 0, ⟨(abs_le.1 hx.1).1, hlt.le⟩, ex⟩, abs_le.1 hx.2.2.2⟩, hp.1.le⟩
  set p := ovalProduct x / k
  set t := 9 / 20 - p with htdef
  have hsmall : blendRate c κ p (birthTop x) < min 1 μ := by
    have e : blendRate c κ p (birthTop x) * (deriv axisProduct (x 0) / k) =
        -(blendShare p * κ * (x 0 ^ 2 - 1)) := by
      rw [hdQ.deriv, ← mul_div_assoc, hbal]
      field_simp
    have hb : blendRate c κ p (birthTop x) * |deriv axisProduct (x 0) / k| ≤ 24 * κ := by
      rw [← abs_of_pos hRpos, ← abs_mul, e, abs_neg]
      obtain ⟨⟨hw0, hw1⟩, -⟩ := blendShare_spec p
      have h24 : 0 ≤ x 0 ^ 2 - 1 ∧ x 0 ^ 2 - 1 ≤ 24 :=
        ⟨by nlinarith, by nlinarith [abs_le.1 hx.1]⟩
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hw0 hκ.1.le) h24.1)]
      nlinarith [mul_le_mul_of_nonneg_left h24.2 (mul_nonneg hw0 hκ.1.le),
        mul_le_mul_of_nonneg_right hw1 hκ.1.le]
    have hκ' : κ * 25 < min 1 μ * m :=
      (lt_div_iff₀ (by norm_num)).1 (hκ.2.trans_le (min_le_right _ _))
    nlinarith [mul_le_mul_of_nonneg_left (hmQ x hxL) hRpos.le, hκ.1]
  have ht0 : 0 < t := by linarith [hp.2]
  have hmin : deriv expNegInvGlue t < min 1 μ := by
    rcases le_total (deriv expNegInvGlue t) 1 with h | h
    · exact (min_eq_right h ▸ hRlow).trans_lt hsmall
    · exact absurd ((min_eq_left h ▸ hRlow).trans_lt hsmall) (not_lt.2 (min_le_left _ _))
  have htt : t < t₀ := by
    by_contra hh
    exact ((hμe t ⟨not_lt.1 hh, by linarith [hp.1]⟩).trans_lt hmin).not_ge (min_le_right _ _)
  refine ⟨h1, h2, hlt, by linarith [min_le_left (1 / 20 : ℝ) S⁻¹], ?_⟩
  have htS : S ≤ t⁻¹ := (le_inv_comm₀ (by linarith) ht0).2 (htt.le.trans (min_le_right _ _))
  have hbig : S - 3 ≤ t⁻¹ ^ 2 - 2 * t⁻¹ := by nlinarith
  have hm2 : (S - 3) * m ^ 2 ≤ (t⁻¹ ^ 2 - 2 * t⁻¹) * (deriv axisProduct (x 0) / k) ^ 2 := by
    rw [← sq_abs (deriv axisProduct (x 0) / k)]
    exact mul_le_mul hbig (pow_le_pow_left₀ hm.le (hmQ x hxL) 2) (sq_nonneg m) (by linarith)
  have hSm : (S - 3) * m ^ 2 = max M 0 + 1 := by simp only [S]; field_simp; ring
  have hM' := hM x hxL
  rw [Real.norm_eq_abs] at hM'
  linarith [le_abs_self (deriv (deriv axisProduct) (x 0) / k), le_max_left M 0]

/-- The coefficients of the derivative of the blend beyond `2 / 5`. -/
def endCoeff (κ k : ℝ) : Fin 3 → Space → ℝ :=
  ![fun y => κ * (y 0 ^ 2 - 1) + deriv expNegInvGlue (9 / 20 - ovalProduct y / k) / k *
      (planeSlope y * y 1 ^ 2 + 3 / 8 * ovalLift y * productFactor y),
    fun y => y 1 * (2 * (κ + deriv expNegInvGlue (9 / 20 - ovalProduct y / k) / k * ovalPlane y)),
    fun y => y 2 * (-2 * κ + deriv expNegInvGlue (9 / 20 - ovalProduct y / k) / k *
      (planeSideSlope y * y 1 ^ 2 + 3 / 8 * ovalLift y * sideFactor y))]

/-- They are differentiable, and on the axis those across are multiples of their coordinates. -/
theorem hasFDerivAt_endCoeff (κ k : ℝ) {x : Space} (hx : |x 0| ≤ 5) (h1 : x 1 = 0)
    (h2 : x 2 = 0) :
    HasFDerivAt (endCoeff κ k 0) (fderiv ℝ (endCoeff κ k 0) x) x ∧
      HasFDerivAt (endCoeff κ k 1)
        ((2 * (κ + deriv expNegInvGlue (9 / 20 - ovalProduct x / k) / k * ovalPlane x)) •
          (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ)) x ∧
      HasFDerivAt (endCoeff κ k 2)
        ((-2 * κ + deriv expNegInvGlue (9 / 20 - ovalProduct x / k) / k *
          (3 / 8 * ovalLift x * sideFactor x)) • (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ)) x := by
  have hx6 : x 0 < 6 := by linarith [abs_le.1 hx]
  have hne6 : 6 - x 0 ≠ 0 := by linarith
  have dco : ∀ i, DifferentiableAt ℝ (fun y : Space => y i) x := fun i => by fun_prop
  have d6 : DifferentiableAt ℝ (fun y : Space => 6 - y 0) x := (dco 0).const_sub 6
  have dl := (hasFDerivAt_ovalLift hx6).differentiableAt
  have dp := (hasFDerivAt_ovalPlane hx6).differentiableAt
  have dr : DifferentiableAt ℝ
      (fun y => deriv expNegInvGlue (9 / 20 - ovalProduct y / k) / k) x :=
    ((((contDiff_infty_iff_deriv.1 (expNegInvGlue.contDiff (n := ⊤))).2).differentiable
      (by simp) _).comp x
        (((hasFDerivAt_ovalProduct hx6).differentiableAt.mul_const k⁻¹).const_sub
          (9 / 20))).mul_const _
  have dsl : DifferentiableAt ℝ liftSlope x := by
    unfold liftSlope
    fun_prop (disch := exact pow_ne_zero 2 hne6)
  have dsp : DifferentiableAt ℝ planeSlope x := by
    unfold planeSlope
    fun_prop (disch := exact pow_ne_zero 2 hne6)
  have dss : DifferentiableAt ℝ planeSideSlope x := by
    unfold planeSideSlope
    fun_prop (disch := exact hne6)
  have dpf : DifferentiableAt ℝ productFactor x := (dl.mul dsp).add ((dp.const_mul 2).mul dsl)
  have dsf : DifferentiableAt ℝ sideFactor x := by
    unfold sideFactor
    fun_prop (disch := exact hne6)
  have b0 : DifferentiableAt ℝ (endCoeff κ k 0) x :=
    ((((dco 0).pow 2).sub_const 1).const_mul κ).add
      (dr.mul ((dsp.mul ((dco 1).pow 2)).add ((dl.const_mul (3 / 8)).mul dpf)))
  refine ⟨b0.hasFDerivAt, ?_, ?_⟩
  · refine (((EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).hasFDerivAt).mul
      (((dr.mul dp).const_add κ).const_mul 2).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp [h1]
  · refine (((EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).hasFDerivAt).mul
      ((dr.mul ((dss.mul ((dco 1).pow 2)).add ((dl.const_mul (3 / 8)).mul dsf))).const_add
        (-2 * κ)).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [h1, h2]

/-- Beyond `2 / 5` these are the coefficients of the derivative. -/
theorem eventually_hasFDerivAt_blendTop (c κ k : ℝ) {x : Space} (hx : x 0 < 6)
    (hp : ovalProduct x / k ∈ Ioo (2 / 5 : ℝ) (9 / 20)) :
    ∀ᶠ y in 𝓝 x, HasFDerivAt (blendTop c κ k)
      (∑ l, endCoeff κ k l y • (EuclideanSpace.proj l : Space →L[ℝ] ℝ)) y := by
  filter_upwards [(by fun_prop : Continuous fun y : Space => y 0).continuousAt.eventually
      (eventually_lt_nhds hx),
    ((hasFDerivAt_ovalProduct hx).continuousAt.div_const k).eventually
      (isOpen_Ioo.mem_nhds hp)] with y hy hyp
  have hsh : blendShare (ovalProduct y / k) = 1 := (blendShare_spec _).2.2 hyp.1.le
  have hsd : deriv blendShare (ovalProduct y / k) = 0 :=
    IsLocalMax.deriv_eq_zero (Eventually.of_forall fun q => by
      rw [hsh]; exact (blendShare_spec q).1.2)
  refine (hasFDerivAt_blendTop hy (hyp.2.trans (by norm_num))).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  simp [Fin.sum_univ_three, endCoeff, blendRate, hsh, hsd]
  ring_nf
  simp

/-- Along the axis the first coefficient has the slope of the flat end. -/
theorem fderiv_endCoeff_zero (κ k : ℝ) {x : Space} (hx : |x 0| ≤ 5) (h1 : x 1 = 0)
    (h2 : x 2 = 0) :
    fderiv ℝ (endCoeff κ k 0) x (EuclideanSpace.single 0 1) = κ * (2 * x 0) +
      (deriv (deriv expNegInvGlue) (9 / 20 - ovalProduct x / k) * -(deriv axisProduct (x 0) / k) *
          (deriv axisProduct (x 0) / k) +
        deriv expNegInvGlue (9 / 20 - ovalProduct x / k) *
          (deriv (deriv axisProduct) (x 0) / k)) := by
  have hx6 : x 0 < 6 := by linarith [abs_le.1 hx]
  obtain ⟨-, eQ, hax, ex⟩ := hasDerivAt_axisProduct h1 h2 hx6
  have hline : HasDerivAt (fun s => endCoeff κ k 0 (axisPoint s))
      (fderiv ℝ (endCoeff κ k 0) x (EuclideanSpace.single 0 1)) (x 0) :=
    (show HasFDerivAt (endCoeff κ k 0) (fderiv ℝ (endCoeff κ k 0) x) (axisPoint (x 0)) by
      rw [ex]; exact (hasFDerivAt_endCoeff κ k hx h1 h2).1).comp_hasDerivAt (x 0) hax
  refine hline.unique ?_
  have hQd := (contDiff_infty_iff_deriv.1 contDiff_axisProduct).2
  have hev : (fun s => κ * (s ^ 2 - 1) + deriv expNegInvGlue (9 / 20 - axisProduct s / k) *
      (deriv axisProduct s / k)) =ᶠ[𝓝 (x 0)] fun s => endCoeff κ k 0 (axisPoint s) := by
    filter_upwards [eventually_lt_nhds hx6] with s hs
    obtain ⟨hd, e, -, -⟩ := hasDerivAt_axisProduct (x := axisPoint s) (by simp [axisPoint])
      (by simp [axisPoint]) (by simpa [axisPoint] using hs)
    have h0 : axisPoint s 0 = s := by simp [axisPoint]
    rw [h0] at hd e
    rw [hd.deriv, e]
    simp [endCoeff, axisPoint]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev.symm
  have hd2 := (((contDiff_infty_iff_deriv.1 (expNegInvGlue.contDiff (n := ⊤))).2).differentiable
    (by simp) (9 / 20 - axisProduct (x 0) / k)).hasDerivAt.comp (x 0)
      (((contDiff_axisProduct.differentiable (by simp) (x 0)).hasDerivAt.div_const k).const_sub
        (9 / 20))
  have h := (((hasDerivAt_pow 2 (x 0)).sub_const 1).const_mul κ).add
    (hd2.mul ((hQd.differentiable (by simp) (x 0)).hasDerivAt.div_const k))
  rw [eQ] at h
  refine h.congr_deriv ?_
  simp [eQ]

/-- **The second derivative on the axis** beyond `2 / 5` is diagonal. -/
theorem hessian_blendTop {c κ k : ℝ} {x : Space} (hx : |x 0| ≤ 5) (h1 : x 1 = 0) (h2 : x 2 = 0)
    (hp : ovalProduct x / k ∈ Ioo (2 / 5 : ℝ) (9 / 20)) (u v : Space) :
    fderiv ℝ (fderiv ℝ (blendTop c κ k)) x u v =
      fderiv ℝ (endCoeff κ k 0) x (EuclideanSpace.single 0 1) * u 0 * v 0 +
      2 * (κ + deriv expNegInvGlue (9 / 20 - ovalProduct x / k) / k * ovalPlane x) * u 1 * v 1 +
      (-2 * κ + deriv expNegInvGlue (9 / 20 - ovalProduct x / k) / k *
          (3 / 8 * ovalLift x * sideFactor x)) * u 2 * v 2 := by
  obtain ⟨g0, g1, g2⟩ := hasFDerivAt_endCoeff κ k hx h1 h2
  set a₁ := 2 * (κ + deriv expNegInvGlue (9 / 20 - ovalProduct x / k) / k * ovalPlane x)
  set a₂ := -2 * κ + deriv expNegInvGlue (9 / 20 - ovalProduct x / k) / k *
    (3 / 8 * ovalLift x * sideFactor x)
  set G' : Fin 3 → Space →L[ℝ] ℝ := ![fderiv ℝ (endCoeff κ k 0) x,
    a₁ • (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ), a₂ • (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ)]
  have hG' : ∀ l, HasFDerivAt (endCoeff κ k l) (G' l) x :=
    Fin.forall_fin_succ.2 ⟨g0, Fin.forall_fin_two.2 ⟨g1, g2⟩⟩
  have hGd := eventually_hasFDerivAt_blendTop c κ k (by linarith [abs_le.1 hx]) hp
  have hs : HasFDerivAt (fun y => ∑ l, endCoeff κ k l y •
      (EuclideanSpace.proj l : Space →L[ℝ] ℝ))
      (∑ l, (G' l).smulRight (EuclideanSpace.proj l : Space →L[ℝ] ℝ)) x :=
    HasFDerivAt.fun_sum fun l _ => (hG' l).smul_const (EuclideanSpace.proj l : Space →L[ℝ] ℝ)
  have he := hGd.mono fun y hy => hy.fderiv
  have hsecond : ∀ u v : Space,
      fderiv ℝ (fderiv ℝ (blendTop c κ k)) x u v = ∑ l, G' l u * v l := fun u v => by
    rw [EventuallyEq.fderiv_eq he, hs.fderiv]
    simp
  have hsym : ∀ u v : Space, fderiv ℝ (fderiv ℝ (blendTop c κ k)) x u v =
      fderiv ℝ (fderiv ℝ (blendTop c κ k)) x v u := fun u v =>
    second_derivative_symmetric_of_eventually (f' := fderiv ℝ (blendTop c κ k))
      (hGd.mono fun y hy => hy.differentiableAt.hasFDerivAt)
      ((hs.congr_of_eventuallyEq he).differentiableAt.hasFDerivAt) u v
  have hij : ∀ i : Fin 3, i ≠ 0 →
      fderiv ℝ (endCoeff κ k 0) x (EuclideanSpace.single i 1) = 0 := by
    intro i hi
    have h := (hsecond (EuclideanSpace.single i 1) (EuclideanSpace.single 0 1)).symm.trans
      ((hsym _ _).trans (hsecond _ _))
    fin_cases i
    · exact absurd rfl hi
    all_goals simpa [Fin.sum_univ_three, G'] using h
  have hu : u = ∑ i, u i • (EuclideanSpace.single i 1 : Space) := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_three]
  rw [hsecond]
  conv_lhs => rw [hu]
  simp [Fin.sum_univ_three, G', hij 1 (by decide), hij 2 (by decide), map_add, map_smul]
  ring

/-- **The critical points in the transition.** For a small multiple of the birth each is on the
axis, and the second derivative there is diagonal with the last two squares positive. -/
theorem exists_blend_critical {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hslab : ∀ x ∈ ovalSlab ε, 0 < ovalPlane x ∧
      (0 < (x 0 ^ 2 - 1) * sideFactor x + 2 * productFactor x) ∧
      (x 2 = 0 → x 0 < -1 →
        productFactor x < 0 ∧ -2 * productFactor x - (x 0 ^ 2 - 1) * sideFactor x < 0) ∧
      (x 2 = 0 → -1 ≤ x 0 → 0 < productFactor x ∧ 0 < x 0))
    {k : ℝ} (hk : 0 < k) :
    ∃ κ₀ > (0 : ℝ), ∀ c ≥ (3 : ℝ), ∀ κ ∈ Ioo 0 κ₀, ∀ x ∈ ovalSlab ε,
      ovalProduct x / k ∈ Ioo (9 / 25 : ℝ) (9 / 20) → fderiv ℝ (blendTop c κ k) x = 0 →
      ∃ d : Fin 3 → ℝ, (∀ l, d l ≠ 0) ∧ 0 < d 1 ∧ 0 < d 2 ∧
        ∀ u v, fderiv ℝ (fderiv ℝ (blendTop c κ k)) x u v = ∑ l, d l * u l * v l := by
  obtain ⟨κ₀, hκ₀, hend⟩ := exists_blend_end hslab hε hk
  refine ⟨κ₀, hκ₀.1, fun c hc κ hκ x hx hp hcrit => ?_⟩
  have hκI : κ ∈ Ioc (0 : ℝ) (1 / 200) := ⟨hκ.1, hκ.2.le.trans hκ₀.2⟩
  obtain ⟨h1, h2, hlt, hp25, hneg⟩ := hend c hc κ hκ x hx hp hcrit
  obtain ⟨-, -, -, -, hbal⟩ := critical_blendTop (hslab x hx) hk hc hκI hx hp hcrit
  obtain ⟨-, -, hRone⟩ := blendRate_bounds hc ⟨hκI.1.le, hκI.2⟩ (abs_birthTop_le hx) hp
  obtain ⟨hRt, hw1⟩ := hRone hp25.le
  rw [hRt, hw1] at hbal
  obtain ⟨hA, -, hleft, -⟩ := hslab x hx
  obtain ⟨hpf, hside⟩ := hleft h2 hlt
  set t := 9 / 20 - ovalProduct x / k
  have ht : 0 < t := sub_pos.2 hp.2
  obtain ⟨he1, he2⟩ := expNegInvGlue_derivs t
  have hη : 0 < deriv expNegInvGlue t := by
    rw [he1]; exact mul_pos (pow_pos (inv_pos.2 ht) 2) (expNegInvGlue.pos_of_pos ht)
  have hS : fderiv ℝ (endCoeff κ k 0) x (EuclideanSpace.single 0 1) < 0 := by
    rw [fderiv_endCoeff_zero κ k hx.1 h1 h2]
    have e2' : deriv (deriv expNegInvGlue) t = deriv expNegInvGlue t * (t⁻¹ ^ 2 - 2 * t⁻¹) := by
      rw [he1, he2]; ring
    rw [e2']
    nlinarith [mul_neg_of_pos_of_neg hη hneg, hκ.1]
  have ha₁ : 0 < 2 * (κ + deriv expNegInvGlue t / k * ovalPlane x) := by
    have := hκ.1
    positivity
  have ha₂ : 0 < -2 * κ + deriv expNegInvGlue t / k * (3 / 8 * ovalLift x * sideFactor x) := by
    have : (-2 * κ + deriv expNegInvGlue t / k * (3 / 8 * ovalLift x * sideFactor x)) *
        -productFactor x = -(κ * (-2 * productFactor x - (x 0 ^ 2 - 1) * sideFactor x)) := by
      field_simp
      linear_combination (-8 * sideFactor x) * hbal
    nlinarith [mul_neg_of_pos_of_neg hκ.1 hside]
  refine ⟨![fderiv ℝ (endCoeff κ k 0) x (EuclideanSpace.single 0 1),
    2 * (κ + deriv expNegInvGlue t / k * ovalPlane x),
    -2 * κ + deriv expNegInvGlue t / k * (3 / 8 * ovalLift x * sideFactor x)],
    fun l => ?_, ha₁, ha₂, fun u v => ?_⟩
  · fin_cases l
    exacts [hS.ne, ha₁.ne', ha₂.ne']
  · rw [hessian_blendTop hx.1 h1 h2 ⟨hp25, hp.2⟩]
    simp [Fin.sum_univ_three, t]

end HandleCalculus.PieceSplitting

end
