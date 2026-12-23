/-
The legs that run from the coupons on the floor and on the ceiling to the faces of the cube.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Coupons
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Carry
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardFeet

/-!
# The outer legs of a picture

The coupon of a handle on the floor has a leg that runs down to the bottom of the cube, the coupon
of a handle on the ceiling has one that runs up to the top.

## Main definitions

* `FurtherNotions.RelativeHandlebody.outerLeg`: the core of such a leg.
-/

open Set Function Metric Topology RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The height of the leg over a foot on the ceiling, for `top = true`, or below a foot on the
floor, measured from the centre of the foot. -/
def legHeight (top : Bool) (r σ : ℝ) : ℝ :=
  (if top then r / 8 else -1) + σ * (1 - r / 8)

/-- The core of the leg at the foot `d` of the standard handle `i`, on the ceiling of height `h` for
`top = true` and on the floor for `top = false`, in the cube.  It is attached to the coupon of
radius `r`. -/
def outerLeg (h : ℝ) (top : Bool) (i : ℕ) (d : Bool) (r σ : ℝ) : ℝ × ℝ × ℝ :=
  toCube h (raise (legHeight top r σ) (standardFoot i (if top then h else 0) d 0))

/-- The first coordinate of the centre of a standard foot does not depend on the height of the foot.
-/
theorem standardFoot_zero_zero (i : ℕ) (z : ℝ) (d : Bool) :
    standardFoot i z d 0 0 = standardFoot i 0 d 0 0 := by
  cases d <;> rfl

/-- The core of an outer leg runs along a vertical line of the cube. -/
theorem outerLeg_eq (h : ℝ) (top : Bool) (i : ℕ) (d : Bool) (r σ : ℝ) : outerLeg h top i d r σ =
    (1 / 2, toUnitInterval (standardFoot i 0 d 0 0),
      ((if top then h else 0) + legHeight top r σ + 1) / (h + 2)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have : standardFoot i (if top then h else 0) d 0 1 = 0 := by cases d <;> simp [standardFoot]
    simp [outerLeg, toCube, this, toUnitInterval]
  · simp only [outerLeg, toCube, raise_apply_zero]
    rw [standardFoot_zero_zero]
  · simp only [outerLeg, toCube, raise_apply_two, standardFoot_zero_two]

/-- The velocity of an outer leg is vertical. -/
theorem hasDerivAt_outerLeg (h : ℝ) (top : Bool) (i : ℕ) (d : Bool) (r σ : ℝ) :
    HasDerivAt (outerLeg h top i d r) (0, 0, (1 - r / 8) / (h + 2)) σ := by
  rw [funext (outerLeg_eq h top i d r)]
  refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ?_)
  have h1 := (((((hasDerivAt_id σ).mul_const (1 - r / 8)).const_add
    (if top then r / 8 else -1)).const_add (if top then h else 0)).add_const 1).div_const (h + 2)
  rwa [one_mul] at h1

/-- The core of an outer leg is smooth. -/
theorem contDiff_outerLeg (h : ℝ) (top : Bool) (i : ℕ) (d : Bool) (r : ℝ) :
    ContDiff ℝ ∞ (outerLeg h top i d r) := by
  rw [funext (outerLeg_eq h top i d r)]
  unfold legHeight
  fun_prop

/-- The feet of the standard handles are upright. -/
theorem isUprightFoot_standardFoot (i : ℕ) (z : ℝ) (d : Bool) :
    IsUprightFoot (standardFoot i z) d (1 / 8) := by
  refine ⟨by norm_num, fun v _ => ?_⟩
  ext j
  cases d <;> fin_cases j <;> simp [standardFoot, mirror] <;> ring

/-- The middle points of the bases of a coupon. -/
theorem couponSquare_half (r : ℝ) (d top : Bool) :
    couponSquare r d (1 / 2, level top) = EuclideanSpace.single 2 (outward top * r) := by
  ext j
  cases d <;> cases top <;> fin_cases j <;> simp [couponSquare, mirror, level, outward] <;> ring

variable {h r : ℝ} {top : Bool} {i : ℕ} {d : Bool} {σ : ℝ}

/-- The middle of a base of a coupon lies vertically above or below the centre of its foot. -/
theorem standardFoot_couponSquare_half (i : ℕ) (z r : ℝ) (d top : Bool) :
    standardFoot i z d (couponSquare r d (1 / 2, level top)) =
      raise (outward top * r / 8) (standardFoot i z d 0) := by
  rw [couponSquare_half]
  ext j
  cases d <;> fin_cases j <;> simp [standardFoot, raise]

/-- The leg starts at the base of the coupon. -/
theorem legHeight_not (top : Bool) (r : ℝ) :
    legHeight top r (level !top) = outward top * r / 8 := by
  cases top <;> simp [legHeight, level, outward]
  ring

/-- The leg ends at the distance `1` from the centre of the foot. -/
theorem legHeight_self (top : Bool) (r : ℝ) : legHeight top r (level top) = outward top := by
  cases top <;> simp [legHeight, level, outward]

/-- The leg is attached to the coupon. -/
theorem isLegAt_outerLeg (hh : 0 < h) (hr0 : 0 < r) (hr2 : r < 2) (top : Bool) (i : ℕ) (d : Bool) :
    IsLegAt (outerLeg h top i d r) (fun _ => (1, 0, 0))
      (fun q => toCube h (standardFoot i (if top then h else 0) d (couponSquare r d q))) (!top) top
      (1 / 2) := by
  refine isLegAt_couponSquare (isUprightFoot_standardFoot i _ d) hh hr0 hr2 (by norm_num) rfl ?_
    ⟨(1 - r / 8) / r, div_pos (by linarith) hr0, ?_⟩ one_pos
  · rw [outerLeg, legHeight_not, standardFoot_couponSquare_half]
  · rw [(hasDerivAt_outerLeg h top i d r _).deriv, fderiv_toCube, couponSquare_half r false]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp
    · cases top <;> simp [outward] <;> field_simp

/-- The leg ends vertically at the bottom or at the top of the cube. -/
theorem isVerticalEnd_outerLeg (hh : 0 < h) (top : Bool) (i : ℕ) (d : Bool) (r : ℝ) :
    IsVerticalEnd (outerLeg h top i d r) (fun _ => (1, 0, 0)) top top
      (1 / 2, toUnitInterval (standardFoot i 0 d 0 0)) (1, 0) := by
  refine ⟨?_, rfl, Filter.Eventually.of_forall fun σ => ?_⟩
  · rw [outerLeg_eq, legHeight_self]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    cases top
    · simp [level, outward]
    · simp only [level, outward, if_true]
      field_simp
      ring
  · rw [outerLeg_eq]
    exact ⟨rfl, rfl, rfl⟩

/-- The height of the points of the leg, measured upwards on the ceiling and downwards on the
floor. -/
theorem legHeight_mem (hr2 : r < 2) (top : Bool) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    outward top * legHeight top r σ ∈ Icc (r / 8) 1 := by
  cases top <;> simp only [legHeight, outward] <;> simp <;> constructor <;> nlinarith [hσ.1, hσ.2]

/-- The leg contains all points between these heights. -/
theorem exists_legHeight_eq (hr2 : r < 2) (top : Bool) {z : ℝ}
    (hz : outward top * z ∈ Icc (r / 8) 1) : ∃ σ ∈ Icc (0 : ℝ) 1, legHeight top r σ = z := by
  have h1 : 0 < 1 - r / 8 := by linarith
  refine ⟨(z - if top then r / 8 else -1) / (1 - r / 8), ?_, ?_⟩
  · cases top <;> simp [outward] at hz ⊢
    · exact ⟨div_nonneg (by linarith [hz.2]) h1.le, (div_le_one h1).2 (by linarith [hz.1])⟩
    · exact ⟨div_nonneg (by linarith [hz.1]) h1.le, (div_le_one h1).2 (by linarith [hz.2])⟩
  · rw [legHeight, div_mul_cancel₀ _ h1.ne', add_sub_cancel]

/-- The points of a leg lie below the floor or above the ceiling. -/
theorem apply_two_outerLeg (hr0 : 0 < r) (hr2 : r < 2) (h : ℝ) (i : ℕ) (d : Bool)
    (hσ : σ ∈ Icc (0 : ℝ) 1) :
    if top then h < raise (legHeight top r σ) (standardFoot i (if top then h else 0) d 0) 2
      else raise (legHeight top r σ) (standardFoot i (if top then h else 0) d 0) 2 < 0 := by
  have h1 := (legHeight_mem hr2 top hσ).1
  rw [raise_apply_two, standardFoot_zero_two]
  cases top <;> simp only [outward] at h1 ⊢ <;> simp at h1 ⊢ <;> linarith

/-- Different legs are disjoint, and each of them is embedded. -/
theorem eq_of_outerLeg_eq {r' : ℝ} (hh : 0 < h) (hr0 : 0 < r) (hr2 : r < 2) (hr0' : 0 < r')
    (hr2' : r' < 2) {top' : Bool} {i' : ℕ} {d' : Bool} {σ' : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hσ' : σ' ∈ Icc (0 : ℝ) 1) (e : outerLeg h top i d r σ = outerLeg h top' i' d' r' σ') :
    top = top' ∧ i = i' ∧ d = d' ∧ (r = r' → σ = σ') := by
  have e := (fromCube_toCube hh _).symm.trans ((congrArg (fromCube h) e).trans
    (fromCube_toCube hh _))
  have h1 := apply_two_outerLeg hr0 hr2 h i d (top := top) hσ
  have h2 := apply_two_outerLeg hr0' hr2' h i' d' (top := top') hσ'
  rw [e] at h1
  obtain rfl : top = top' := by
    cases top <;> cases top' <;> simp only at h1 h2 <;> simp at h1 h2 ⊢ <;> linarith
  have h3 := congrArg (fun p : Space => p 0) e
  have h4 := congrArg (fun p : Space => p 2) e
  simp only [raise_apply_zero] at h3
  simp only [raise_apply_two, standardFoot_zero_two] at h4
  obtain ⟨rfl, rfl⟩ := eq_of_standardFoot_apply_zero (by simp) (by simp) h3
  refine ⟨rfl, rfl, rfl, ?_⟩
  rintro rfl
  have h5 : σ * (1 - r / 8) = σ' * (1 - r / 8) := by
    simpa [legHeight] using h4
  exact mul_right_cancel₀ (by linarith) h5

/-- Only the end of a leg lies on the boundary of the cube. -/
theorem outerLeg_mem_openCube (hh : 0 < h) (hr0 : 0 < r) (hr2 : r < 2) (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hσ' : σ ≠ level top) : outerLeg h top i d r σ ∈ openCube := by
  rw [outerLeg, toCube_mem_openCube_iff hh, raise_apply_two, standardFoot_zero_two]
  cases top
  · have h1 : 0 < σ := lt_of_le_of_ne hσ.1 (Ne.symm hσ')
    simp only [legHeight]
    simp
    constructor <;> nlinarith [hσ.2]
  · have h1 : σ < 1 := lt_of_le_of_ne hσ.2 hσ'
    simp only [legHeight]
    simp
    constructor <;> nlinarith [hσ.1]

/-- The leg over a foot in the coordinates of this foot. -/
theorem raise_standardFoot_zero (i : ℕ) (z : ℝ) (d : Bool) (y : ℝ) :
    raise y (standardFoot i z d 0) = standardFoot i z d (EuclideanSpace.single 2 (8 * y)) := by
  ext j
  cases d <;> fin_cases j <;> simp [standardFoot, raise]

/-- A leg meets the coupons only where it is attached. -/
theorem OneHandlebody.eq_of_outerLeg_eq_coupon {s t : ℕ} (V : OneHandlebody s t)
    {ρ : AttachingMap → Bool → ℝ} (hρ : V.IsCut ρ) (hi : i < if top then t else s)
    (hσ : σ ∈ Icc (0 : ℝ) 1) {φ : AttachingMap} (hφ : φ ∈ V.region.feet) {d' : Bool} {q : ℝ × ℝ}
    (hq : q ∈ unitSquare)
    (e : outerLeg V.height top i d (ρ (standardFoot i (if top then V.height else 0)) d) σ =
      toCube V.height (φ d' (couponSquare (ρ φ d') d' q))) :
    φ = standardFoot i (if top then V.height else 0) ∧ d' = d ∧ σ = level !top ∧
      q = (1 / 2, level top) := by
  have hh := V.height_pos
  have hφ' : standardFoot i (if top then V.height else 0) ∈ V.region.feet := by
    cases top
    exacts [Or.inl (Or.inl ⟨i, hi, rfl⟩), Or.inr ⟨i, hi, rfl⟩]
  have hr := hρ.mem _ hφ' d
  have hr' := hρ.mem _ hφ d'
  have hw : ‖couponSquare (ρ φ d') d' q‖ ≤ ρ φ d' :=
    norm_couponSquare_le (by linarith [hr'.1]) d' hq
  have hw2 := mem_closedBall_zero_iff.2 (hw.trans hr'.2.le)
  have e := (fromCube_toCube hh _).symm.trans ((congrArg (fromCube V.height) e).trans
    (fromCube_toCube hh _))
  have h1 := apply_two_outerLeg (by linarith [hr.1]) hr.2 V.height i d (top := top) hσ
  rw [e] at h1
  obtain ⟨j, rfl⟩ : ∃ j, φ = standardFoot j (if top then V.height else 0) := by
    cases top
    · by_contra hj
      exact (apply_two_pos hφ (fun h => hj (h.imp fun _ h => h.2)) d' hw2).not_gt h1
    · by_contra hj
      exact (apply_two_lt hφ (fun h => hj (h.imp fun _ h => h.2)) d' hw2).not_gt h1
  have h3 := congrArg (fun p : Space => p 0) e
  simp only [raise_apply_zero] at h3
  obtain ⟨rfl, rfl⟩ := eq_of_standardFoot_apply_zero (by simp)
    ((abs_apply_le hw2 0).trans_lt (by norm_num)) h3
  rw [raise_standardFoot_zero] at e
  have e := standardFoot_injective _ _ _ e
  generalize ρ (standardFoot i (if top then V.height else 0)) d = r at *
  have h4 := (legHeight_mem hr.2 top hσ).1
  have h5 : outward top * legHeight top r σ ≤ r / 8 := by
    have h6 : |legHeight top r σ| ≤ r / 8 := by
      rw [← e, PiLp.norm_single, Real.norm_eq_abs, abs_mul] at hw
      norm_num at hw
      linarith
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    cases top <;> simpa [outward] using h6
  have h6 : legHeight top r σ = outward top * r / 8 := by
    have h7 := le_antisymm h5 h4
    cases top <;> simp only [outward] at h7 ⊢ <;> simp at h7 ⊢ <;> linarith
  have h0 : 0 < r := by linarith [hr.1]
  refine ⟨rfl, rfl, ?_, injOn_couponSquare h0 d hq ⟨by norm_num, ?_⟩ ?_⟩
  · rw [← legHeight_not] at h6
    have h7 : σ * (1 - r / 8) = level (!top) * (1 - r / 8) := by simpa [legHeight] using h6
    exact mul_right_cancel₀ (by linarith [hr.2]) h7
  · cases top <;> simp [level]
  · rw [← e, couponSquare_half, h6]
    congr 1
    ring

end FurtherNotions.RelativeHandlebody

end
