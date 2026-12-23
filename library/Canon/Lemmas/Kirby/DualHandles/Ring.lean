/-
The ring in the 4-ball, its coordinates, and its self-maps.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Kirby.ProjectivePlane
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The ring in the 4-ball

With complex coordinates `(z, w)` of `ℝ⁴` and `r = ‖z‖` the ring is the set `‖w‖² ≤ cap r`,
where `cap r = (1 - r²)(1 - bump r)` vanishes only at `1/4` and `1` for `r ≥ 0` and is `1 - r²`
for `r ≥ 1/2`.  It is a smooth copy of `S¹ × B³` in the closed 4-ball, equal to the ball where
`r ≥ 1/2`: the coordinates `(u, a, b)`, with `r = rad a` and `w = width a • b`, carry
`a² + ‖b‖² ≤ 1` onto it, the upper half `0 ≤ a` to `1/2 ≤ r`.

## Main definitions

* `Kirby.DualHandles.solidRing`, `Kirby.DualHandles.ringPoint`, `Kirby.DualHandles.ringCoord`.
* `Kirby.DualHandles.RingMap`: orientation preserving diffeomorphisms of the ring.

## Main results

* `Kirby.DualHandles.closure_interior_ring`, `Kirby.DualHandles.isPreconnected_ring`.
* `Kirby.DualHandles.RingMap.mem_interior_iff`, `Kirby.DualHandles.RingMap.exists_ringMap`.
-/

open Set Metric Filter Function
open scoped Topology ContDiff

noncomputable section

namespace Kirby.DualHandles

/-- The first complex coordinate of a point of `ℝ⁴`. -/
def zPart (x : EuclideanSpace ℝ (Fin 4)) : ℂ := (toR4.symm x).1

/-- The second complex coordinate of a point of `ℝ⁴`. -/
def wPart (x : EuclideanSpace ℝ (Fin 4)) : ℂ := (toR4.symm x).2

/-- The first coordinate is smooth. -/
theorem contDiff_zPart : ContDiff ℝ ∞ zPart := contDiff_fst.comp toR4.symm.contDiff

/-- The second coordinate is smooth. -/
theorem contDiff_wPart : ContDiff ℝ ∞ wPart := contDiff_snd.comp toR4.symm.contDiff

/-- A point has the given coordinates. -/
@[simp]
theorem zPart_toR4 (q : ℂ × ℂ) : zPart (toR4 q) = q.1 := by simp [zPart]

/-- A point has the given coordinates. -/
@[simp]
theorem wPart_toR4 (q : ℂ × ℂ) : wPart (toR4 q) = q.2 := by simp [wPart]

/-- A point is given by its coordinates. -/
theorem toR4_parts (x : EuclideanSpace ℝ (Fin 4)) : toR4 (zPart x, wPart x) = x :=
  toR4.apply_symm_apply x

/-- The norm in the two coordinates. -/
theorem norm_sq_eq (x : EuclideanSpace ℝ (Fin 4)) : ‖x‖ ^ 2 = ‖zPart x‖ ^ 2 + ‖wPart x‖ ^ 2 := by
  rw [← toR4_parts x, norm_toR4_sq]
  simp

/-- A point with nonzero first coordinate has positive radius. -/
theorem norm_zPart_pos {x : EuclideanSpace ℝ (Fin 4)} (h : zPart x ≠ 0) : 0 < ‖zPart x‖ :=
  norm_pos_iff.2 h

/-! ### The profile -/

/-- A smooth decreasing function, zero from `1/2` on and one at `1/4`. -/
def bump (r : ℝ) : ℝ := Real.exp 4 * expNegInvGlue (1 / 2 - r)

/-- The bump is smooth. -/
theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The bump is nonnegative. -/
theorem bump_nonneg (r : ℝ) : 0 ≤ bump r := mul_nonneg (Real.exp_pos 4).le (expNegInvGlue.nonneg _)

/-- The bump vanishes from `1/2` on. -/
theorem bump_eq_zero {r : ℝ} (h : 1 / 2 ≤ r) : bump r = 0 := by
  rw [bump, expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]

/-- Below `1/2` the bump is an exponential. -/
theorem bump_eq_exp {r : ℝ} (h : r < 1 / 2) : bump r = Real.exp (4 - (1 / 2 - r)⁻¹) := by
  rw [bump, expNegInvGlue, if_neg (by linarith), ← Real.exp_add]
  rfl

/-- The bump is one at `1/4`. -/
theorem bump_quarter : bump (1 / 4) = 1 := by
  rw [bump_eq_exp (by norm_num)]
  norm_num

/-- The bump is below one beyond `1/4`. -/
theorem bump_lt_one {r : ℝ} (h : 1 / 4 < r) : bump r < 1 := by
  rcases lt_or_ge r (1 / 2) with h' | h'
  · rw [bump_eq_exp h', Real.exp_lt_one_iff]
    have h4 : (4 : ℝ) < (1 / 2 - r)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (by linarith)]
      linarith
    linarith
  · rw [bump_eq_zero h']
    exact one_pos

/-- The bump is above one before `1/4`. -/
theorem one_lt_bump {r : ℝ} (h : r < 1 / 4) : 1 < bump r := by
  rw [bump_eq_exp (by linarith), Real.one_lt_exp_iff]
  have h4 : (1 / 2 - r)⁻¹ < 4 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- The profile of the ring. -/
def cap (r : ℝ) : ℝ := (1 - r ^ 2) * (1 - bump r)

/-- The profile is smooth. -/
theorem contDiff_cap : ContDiff ℝ ∞ cap :=
  (contDiff_const.sub (contDiff_id.pow 2)).mul (contDiff_const.sub contDiff_bump)

/-- From `1/2` on the profile is that of the ball. -/
theorem cap_eq {r : ℝ} (h : 1 / 2 ≤ r) : cap r = 1 - r ^ 2 := by
  rw [cap, bump_eq_zero h, sub_zero, mul_one]

/-- The profile is positive between its two zeros. -/
theorem cap_pos {r : ℝ} (h1 : 1 / 4 < r) (h2 : r < 1) : 0 < cap r :=
  mul_pos (by nlinarith) (by linarith [bump_lt_one h1])

/-- The profile is negative before the first zero and after the second. -/
theorem cap_neg {r : ℝ} (h0 : 0 ≤ r) (h : r < 1 / 4 ∨ 1 < r) : cap r < 0 := by
  rcases h with h | h
  · exact mul_neg_of_pos_of_neg (by nlinarith) (by linarith [one_lt_bump h])
  · exact mul_neg_of_neg_of_pos (by nlinarith) (by linarith [bump_lt_one (by linarith : 1 / 4 < r)])

/-- The profile is at most that of the ball in the interval `[0, 1]`. -/
theorem cap_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : cap r ≤ 1 - r ^ 2 :=
  mul_le_of_le_one_right (by nlinarith) (by linarith [bump_nonneg r])

/-! ### The ring -/

/-- The ring. -/
def solidRing : Set (EuclideanSpace ℝ (Fin 4)) := {x | ‖wPart x‖ ^ 2 ≤ cap ‖zPart x‖}

/-- On the ring the radius lies between `1/4` and `1`. -/
theorem norm_zPart_mem {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ solidRing) :
    ‖zPart x‖ ∈ Icc (1 / 4 : ℝ) 1 := by
  constructor <;> by_contra h
  · exact absurd ((sq_nonneg _).trans hx) (cap_neg (norm_nonneg _) (Or.inl (not_le.1 h))).not_ge
  · exact absurd ((sq_nonneg _).trans hx) (cap_neg (norm_nonneg _) (Or.inr (not_le.1 h))).not_ge

/-- The first coordinate does not vanish on the ring. -/
theorem zPart_ne_zero {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ solidRing) : zPart x ≠ 0 :=
  norm_pos_iff.1 (by linarith [(norm_zPart_mem hx).1])

/-- The ring lies in the ball. -/
theorem ring_subset_closedBall : solidRing ⊆ closedBall 0 1 := fun x hx => by
  obtain ⟨h1, h2⟩ := norm_zPart_mem hx
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg x), norm_sq_eq]
  linarith [cap_le (norm_nonneg (zPart x)) h2, (show ‖wPart x‖ ^ 2 ≤ cap ‖zPart x‖ from hx)]

/-- Where `1/2 ≤ r` the ring is the ball. -/
theorem mem_ring_iff_of_half_le {x : EuclideanSpace ℝ (Fin 4)} (h : 1 / 2 ≤ ‖zPart x‖) :
    x ∈ solidRing ↔ ‖x‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg x), norm_sq_eq, solidRing, mem_ofPred_eq, cap_eq h]
  constructor <;> intro h <;> linarith

/-- The ring is closed. -/
theorem isClosed_ring : IsClosed solidRing :=
  isClosed_le (contDiff_wPart.continuous.norm.pow 2)
    (contDiff_cap.continuous.comp contDiff_zPart.continuous.norm)

/-- The ring is compact. -/
theorem isCompact_ring : IsCompact solidRing :=
  (isCompact_closedBall 0 1).of_isClosed_subset isClosed_ring ring_subset_closedBall

/-- Strict inequality gives an interior point. -/
theorem mem_interior_ring_of_lt {x : EuclideanSpace ℝ (Fin 4)}
    (h : ‖wPart x‖ ^ 2 < cap ‖zPart x‖) : x ∈ interior solidRing :=
  mem_interior.2 ⟨{y | ‖wPart y‖ ^ 2 < cap ‖zPart y‖}, fun _ hy => le_of_lt (α := ℝ) hy,
    isOpen_lt (contDiff_wPart.continuous.norm.pow 2)
      (contDiff_cap.continuous.comp contDiff_zPart.continuous.norm), h⟩

/-- At a point of equality the two coordinates may be scaled towards the inside. -/
theorem exists_inward {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ solidRing)
    (h : ‖wPart x‖ ^ 2 = cap ‖zPart x‖) :
    ∃ α β : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖(1 + β * t) • wPart x‖ ^ 2 < cap ‖(1 + α * t) • zPart x‖ ∧
        cap ‖(1 - α * t) • zPart x‖ < ‖(1 - β * t) • wPart x‖ ^ 2 := by
  have hsmall : ∀ {c : ℝ}, 0 < c → ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < c := fun hc =>
    (eventually_nhdsWithin_of_forall fun _ ht => ht).and
      (nhdsWithin_le_nhds (Iio_mem_nhds hc))
  obtain ⟨hr1, hr2⟩ := norm_zPart_mem hx
  rcases eq_or_ne (wPart x) 0 with hw | hw
  · rw [hw, norm_zero, zero_pow two_ne_zero] at h
    rcases hr2.lt_or_eq with hlt | heq
    · have hq : ‖zPart x‖ = 1 / 4 := by
        by_contra hne
        exact (cap_pos (lt_of_le_of_ne hr1 (Ne.symm hne)) hlt).ne h
      refine ⟨1, 0, (hsmall one_half_pos).mono fun t ⟨ht0, ht⟩ => ?_⟩
      simp only [hw, smul_zero, norm_zero, zero_pow two_ne_zero, norm_smul, hq, Real.norm_eq_abs,
        one_mul, abs_of_pos (by linarith : 0 < 1 + t), abs_of_pos (by linarith : 0 < 1 - t)]
      exact ⟨cap_pos (by linarith) (by linarith), cap_neg (by linarith) (Or.inl (by linarith))⟩
    · refine ⟨-1, 0, (hsmall one_half_pos).mono fun t ⟨ht0, ht⟩ => ?_⟩
      simp only [hw, smul_zero, norm_zero, zero_pow two_ne_zero, norm_smul, heq, Real.norm_eq_abs,
        neg_mul, one_mul, ← sub_eq_add_neg, sub_neg_eq_add,
        abs_of_pos (by linarith : 0 < 1 + t), abs_of_pos (by linarith : 0 < 1 - t), mul_one]
      exact ⟨cap_pos (by linarith) (by linarith), cap_neg (by linarith) (Or.inr (by linarith))⟩
  · refine ⟨0, -1, (hsmall one_pos).mono fun t ⟨ht0, ht⟩ => ?_⟩
    have hpos : 0 < ‖wPart x‖ ^ 2 := pow_pos (norm_pos_iff.2 hw) 2
    simp only [zero_mul, add_zero, sub_zero, one_smul, ← h, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, neg_mul, one_mul, ← sub_eq_add_neg, sub_neg_eq_add]
    exact ⟨mul_lt_of_lt_one_left hpos (by nlinarith), lt_mul_of_one_lt_left hpos (by nlinarith)⟩

/-- The scaled points tend to the point. -/
theorem tendsto_scaled (x : EuclideanSpace ℝ (Fin 4)) (α β : ℝ) :
    Tendsto (fun t : ℝ => toR4 ((1 + α * t) • zPart x, (1 + β * t) • wPart x)) (𝓝[>] 0) (𝓝 x) := by
  have hc : Continuous fun t : ℝ => toR4 ((1 + α * t) • zPart x, (1 + β * t) • wPart x) := by
    fun_prop
  simpa [toR4_parts] using hc.continuousWithinAt.tendsto (x := (0 : ℝ))

/-- The interior of the ring is where the inequality is strict. -/
theorem mem_interior_ring_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ interior solidRing ↔ ‖wPart x‖ ^ 2 < cap ‖zPart x‖ := by
  refine ⟨fun hx => ?_, mem_interior_ring_of_lt⟩
  refine lt_of_le_of_ne (interior_subset (s := solidRing) hx) fun h => ?_
  obtain ⟨α, β, hev⟩ := exists_inward (interior_subset hx) h
  obtain ⟨t, ht, hin⟩ := (hev.and ((tendsto_scaled x (-α) (-β)).eventually
    (isOpen_interior.mem_nhds hx))).exists
  have h' : ‖wPart _‖ ^ 2 ≤ cap ‖zPart _‖ := interior_subset (s := solidRing) hin
  rw [zPart_toR4, wPart_toR4, neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h'
  exact h'.not_gt ht.2

/-- The ring is the closure of its interior. -/
theorem closure_interior_ring : closure (interior solidRing) = solidRing := by
  refine (closure_minimal interior_subset isClosed_ring).antisymm fun x hx => ?_
  rcases (show ‖wPart x‖ ^ 2 ≤ cap ‖zPart x‖ from hx).lt_or_eq with h | h
  · exact subset_closure (mem_interior_ring_of_lt h)
  · obtain ⟨α, β, hev⟩ := exists_inward hx h
    refine mem_closure_of_tendsto (tendsto_scaled x α β) (hev.mono fun t ht => ?_)
    exact mem_interior_ring_iff.2 (by rw [zPart_toR4, wPart_toR4]; exact ht.1)

/-! ### Coordinates of the ring -/

/-- The radius at the height `a`. -/
def rad (a : ℝ) : ℝ := (3 + a) / (2 * (3 - a))

/-- The height at the radius `r`. -/
def height (r : ℝ) : ℝ := (6 * r - 3) / (2 * r + 1)

/-- The radius is positive. -/
theorem rad_pos {a : ℝ} (h : a ∈ Ioo (-3 : ℝ) 3) : 0 < rad a :=
  div_pos (by linarith [h.1]) (by linarith [h.2])

/-- The height lies between `-3` and `3`. -/
theorem height_mem {r : ℝ} (h : 0 < r) : height r ∈ Ioo (-3 : ℝ) 3 :=
  ⟨by rw [height, lt_div_iff₀ (by linarith)]; linarith,
    by rw [height, div_lt_iff₀ (by linarith)]; linarith⟩

/-- The radius at the height of `r` is `r`. -/
theorem rad_height {r : ℝ} (h : 0 < r) : rad (height r) = r := by
  have h' := height_mem h
  rw [rad, div_eq_iff (by linarith [h'.2] : 0 < 2 * (3 - height r)).ne', height]
  field_simp
  ring

/-- The height at the radius of `a` is `a`. -/
theorem height_rad {a : ℝ} (h : a ∈ Ioo (-3 : ℝ) 3) : height (rad a) = a := by
  have h' := rad_pos h
  rw [height, div_eq_iff (by linarith : 0 < 2 * rad a + 1).ne', rad]
  field_simp [(by linarith [h.2] : 0 < 3 - a).ne']
  ring

/-- The radius is smooth. -/
theorem contDiffAt_rad {a : ℝ} (h : a < 3) : ContDiffAt ℝ ∞ rad a :=
  (contDiffAt_const.add contDiffAt_id).div
    (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id))
    (ne_of_gt (by linarith))

/-- The height is smooth. -/
theorem contDiffAt_height {r : ℝ} (h : 0 < r) : ContDiffAt ℝ ∞ height r :=
  ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).div
    ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const) (ne_of_gt (by linarith))

/-- The radius is at least `1/2` exactly in the upper half. -/
theorem half_le_rad_iff {a : ℝ} (h : a < 3) : 1 / 2 ≤ rad a ↔ 0 ≤ a := by
  rw [rad, le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- The quotient `(1 - bump r) / (r - 1/4)`, continued across `1/4`. -/
def bumpSlope (r : ℝ) : ℝ := Hadamard.meanFDeriv (fun s => 1 - bump (1 / 4 + s)) (r - 1 / 4) 1

/-- The shifted bump is smooth. -/
theorem contDiff_bump_shift : ContDiff ℝ ∞ fun s => 1 - bump (1 / 4 + s) :=
  contDiff_const.sub (contDiff_bump.comp (contDiff_const.add contDiff_id))

/-- The quotient is smooth. -/
theorem contDiff_bumpSlope : ContDiff ℝ ∞ bumpSlope :=
  ((Hadamard.contDiff_meanFDeriv contDiff_bump_shift).comp
    (contDiff_id.sub contDiff_const)).clm_apply contDiff_const

/-- The quotient times `r - 1/4`. -/
theorem sub_mul_bumpSlope (r : ℝ) : (r - 1 / 4) * bumpSlope r = 1 - bump r := by
  have h := Hadamard.meanFDeriv_apply contDiff_bump_shift (r - 1 / 4)
  simp only [add_sub_cancel, add_zero, bump_quarter, sub_self, sub_zero] at h
  rw [← h, ← smul_eq_mul, bumpSlope, ← map_smul, smul_eq_mul, mul_one]

/-- The quotient is positive. -/
theorem bumpSlope_pos (r : ℝ) : 0 < bumpSlope r := by
  rcases lt_trichotomy r (1 / 4) with h | h | h
  · by_contra hn
    nlinarith [sub_mul_bumpSlope r, one_lt_bump h]
  · subst h
    have hd : HasDerivAt (fun s => 1 - bump (1 / 4 + s)) 16 0 := by
      have he : HasDerivAt (fun s : ℝ => 1 - Real.exp (4 - (1 / 4 - s)⁻¹)) 16 0 := by
        have h := (((((hasDerivAt_id (0 : ℝ)).const_sub (1 / 4 : ℝ)).inv
          (by norm_num)).const_sub (4 : ℝ)).exp).const_sub (1 : ℝ)
        convert! h using 1
        norm_num
      refine he.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
      rw [bump_eq_exp (by linarith [mem_Iio.1 hs])]
      norm_num [sub_add_eq_sub_sub]
    rw [bumpSlope, sub_self, Hadamard.meanFDeriv_zero, hd.hasFDerivAt.fderiv]
    simp
  · by_contra hn
    nlinarith [sub_mul_bumpSlope r, bump_lt_one h]

/-- The square of the width. -/
def widthSq (a : ℝ) : ℝ := 9 * (1 + rad a) * bumpSlope (rad a) / (8 * (3 - a) ^ 2)

/-- The width of the ring at the height `a`. -/
def width (a : ℝ) : ℝ := √(widthSq a)

/-- The square of the width is positive. -/
theorem widthSq_pos {a : ℝ} (h : a ∈ Ioo (-3 : ℝ) 3) : 0 < widthSq a :=
  div_pos (mul_pos (mul_pos (by norm_num) (by linarith [rad_pos h])) (bumpSlope_pos _))
    (mul_pos (by norm_num) (pow_pos (by linarith [h.2]) 2))

/-- The width is positive. -/
theorem width_pos {a : ℝ} (h : a ∈ Ioo (-3 : ℝ) 3) : 0 < width a :=
  Real.sqrt_pos.2 (widthSq_pos h)

/-- The square of the width is smooth. -/
theorem contDiffAt_width {a : ℝ} (h : a ∈ Ioo (-3 : ℝ) 3) : ContDiffAt ℝ ∞ width a := by
  refine ((((contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_rad h.2))).mul
    (contDiff_bumpSlope.contDiffAt.comp a (contDiffAt_rad h.2))).div
    (contDiffAt_const.mul ((contDiffAt_const.sub contDiffAt_id).pow 2)) ?_).sqrt
    (widthSq_pos h).ne')
  have : 0 < (3 : ℝ) - a := by linarith [h.2]
  simp only [id_eq]
  positivity

/-- The profile at the height `a`. -/
theorem cap_rad {a : ℝ} (h : a ∈ Ioo (-3 : ℝ) 3) :
    cap (rad a) = width a ^ 2 * (1 - a ^ 2) := by
  have h3 : (3 : ℝ) - a ≠ 0 := (sub_pos.2 h.2).ne'
  rw [width, Real.sq_sqrt (widthSq_pos h).le, cap, ← sub_mul_bumpSlope, widthSq]
  simp only [rad]
  field_simp
  ring

/-- The point with coordinates `(u, a, b)`. -/
def ringPoint (c : ℂ × ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  toR4 (rad c.2.1 • c.1, width c.2.1 • c.2.2)

/-- The coordinates `(u, a, b)` of a point. -/
def ringCoord (x : EuclideanSpace ℝ (Fin 4)) : ℂ × ℝ × ℂ :=
  (‖zPart x‖⁻¹ • zPart x, height ‖zPart x‖, (width (height ‖zPart x‖))⁻¹ • wPart x)

/-- The point is smooth in the coordinates. -/
theorem contDiffAt_ringPoint {c : ℂ × ℝ × ℂ} (h : c.2.1 ∈ Ioo (-3 : ℝ) 3) :
    ContDiffAt ℝ ∞ ringPoint c := by
  have ha : ContDiffAt ℝ ∞ (fun c : ℂ × ℝ × ℂ => c.2.1) c :=
    contDiffAt_fst.comp c contDiffAt_snd
  exact toR4.contDiff.contDiffAt.comp c
    ((((contDiffAt_rad h.2).comp c ha).smul contDiffAt_fst).prodMk
      (((contDiffAt_width h).comp c ha).smul (contDiffAt_snd.comp c contDiffAt_snd)))

/-- The coordinates are smooth where the first complex coordinate is not zero. -/
theorem contDiffAt_ringCoord {x : EuclideanSpace ℝ (Fin 4)} (h : zPart x ≠ 0) :
    ContDiffAt ℝ ∞ ringCoord x := by
  have hn : ContDiffAt ℝ ∞ (fun x => ‖zPart x‖) x := contDiff_zPart.contDiffAt.norm ℝ h
  have hh : ContDiffAt ℝ ∞ (fun x => height ‖zPart x‖) x :=
    (contDiffAt_height (norm_zPart_pos h)).comp (f := fun x => ‖zPart x‖) x hn
  exact ((hn.inv (norm_zPart_pos h).ne').smul contDiff_zPart.contDiffAt).prodMk (hh.prodMk
    ((((contDiffAt_width (height_mem (norm_zPart_pos h))).comp
      (f := fun x => height ‖zPart x‖) x hh).inv
      (width_pos (height_mem (norm_zPart_pos h))).ne').smul contDiff_wPart.contDiffAt))

/-- The coordinates of a point give the point back. -/
theorem ringPoint_ringCoord {x : EuclideanSpace ℝ (Fin 4)} (h : zPart x ≠ 0) :
    ringPoint (ringCoord x) = x := by
  have h0 := norm_zPart_pos h
  simp only [ringPoint, ringCoord, rad_height h0, smul_smul, mul_inv_cancel₀ h0.ne',
    mul_inv_cancel₀ (width_pos (height_mem h0)).ne', one_smul, toR4_parts]

/-- The radius of the point with coordinates `(u, a, b)`. -/
theorem norm_zPart_ringPoint {c : ℂ × ℝ × ℂ} (hu : ‖c.1‖ = 1) (h : c.2.1 ∈ Ioo (-3 : ℝ) 3) :
    ‖zPart (ringPoint c)‖ = rad c.2.1 := by
  rw [ringPoint, zPart_toR4, norm_smul, hu, mul_one, Real.norm_of_nonneg (rad_pos h).le]

/-- The point has the given coordinates. -/
theorem ringCoord_ringPoint {c : ℂ × ℝ × ℂ} (hu : ‖c.1‖ = 1) (h : c.2.1 ∈ Ioo (-3 : ℝ) 3) :
    ringCoord (ringPoint c) = c := by
  rw [ringCoord, norm_zPart_ringPoint hu h, height_rad h]
  simp [ringPoint, (rad_pos h).ne', (width_pos h).ne']

/-- The first coordinate of a point is a unit. -/
theorem norm_ringCoord_fst {x : EuclideanSpace ℝ (Fin 4)} (h : zPart x ≠ 0) :
    ‖(ringCoord x).1‖ = 1 := by
  rw [ringCoord, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_zPart_pos h).ne']

/-- The height of a point lies between `-3` and `3`. -/
theorem ringCoord_height_mem {x : EuclideanSpace ℝ (Fin 4)} (h : zPart x ≠ 0) :
    (ringCoord x).2.1 ∈ Ioo (-3 : ℝ) 3 :=
  height_mem (norm_zPart_pos h)

/-- The coordinates carry `a² + ‖b‖² ≤ 1` onto the ring. -/
theorem ringPoint_mem_ring_iff {c : ℂ × ℝ × ℂ} (hu : ‖c.1‖ = 1) (h : c.2.1 ∈ Ioo (-3 : ℝ) 3) :
    ringPoint c ∈ solidRing ↔ c.2.1 ^ 2 + ‖c.2.2‖ ^ 2 ≤ 1 := by
  rw [solidRing, mem_ofPred_eq, norm_zPart_ringPoint hu h, cap_rad h, ringPoint, wPart_toR4,
    norm_smul,
    Real.norm_of_nonneg (width_pos h).le, mul_pow,
    mul_le_mul_iff_right₀ (pow_pos (width_pos h) 2)]
  exact le_sub_iff_add_le'

/-- The coordinates of a point of the ring. -/
theorem ringCoord_mem {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ solidRing) :
    (ringCoord x).2.1 ^ 2 + ‖(ringCoord x).2.2‖ ^ 2 ≤ 1 :=
  (ringPoint_mem_ring_iff (norm_ringCoord_fst (zPart_ne_zero hx))
    (ringCoord_height_mem (zPart_ne_zero hx))).1
      (by rwa [ringPoint_ringCoord (zPart_ne_zero hx)])

/-- The ring is connected. -/
theorem isPreconnected_ring : IsPreconnected solidRing := by
  set S : Set (ℝ × ℝ × ℂ) := {p | p.2.1 ^ 2 + ‖p.2.2‖ ^ 2 ≤ 1}
  have hS : IsPreconnected S := by
    have h0 : ((0 : ℝ), (0 : ℝ), (0 : ℂ)) ∈ S := by
      show (0 : ℝ) ^ 2 + ‖(0 : ℂ)‖ ^ 2 ≤ 1
      norm_num
    refine (StarConvex.isPathConnected (a := ((0 : ℝ), (0 : ℝ), (0 : ℂ))) ?_
      h0).isConnected.isPreconnected
    refine starConvex_iff_forall_pos h0 |>.2 fun p hp s t hs ht hst => ?_
    have ht1 : t ≤ 1 := by linarith
    simp only [Prod.smul_mk, smul_zero, zero_add, S, mem_ofPred_eq, Prod.smul_snd,
      Prod.smul_fst, Prod.snd_add, Prod.fst_add, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg ht.le] at hp ⊢
    nlinarith [sq_nonneg p.2.1, sq_nonneg ‖p.2.2‖, mul_pos ht ht]
  have hI : ∀ p ∈ S, p.2.1 ∈ Ioo (-3 : ℝ) 3 := fun p hp => by
    have hp' : p.2.1 ^ 2 + ‖p.2.2‖ ^ 2 ≤ 1 := hp
    constructor <;> nlinarith [sq_nonneg ‖p.2.2‖]
  have h : solidRing = (fun p : ℝ × ℝ × ℂ => ringPoint ((Circle.exp p.1 : ℂ), p.2)) '' S := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · refine ⟨(Complex.arg (ringCoord x).1, (ringCoord x).2), ringCoord_mem hx, ?_⟩
      have := Circle.exp_arg ⟨(ringCoord x).1,
        mem_sphere_zero_iff_norm.2 (norm_ringCoord_fst (zPart_ne_zero hx))⟩
      show ringPoint ((Circle.exp (Complex.arg (ringCoord x).1) : ℂ), (ringCoord x).2) = x
      rw [this]
      exact ringPoint_ringCoord (zPart_ne_zero hx)
    · rintro _ ⟨p, hp, rfl⟩
      exact (ringPoint_mem_ring_iff (Circle.norm_coe _) (hI p hp)).2 hp
  rw [h]
  refine hS.image _ fun p hp => ?_
  exact ((contDiffAt_ringPoint (c := ((Circle.exp p.1 : ℂ), p.2)) (hI p hp)).continuousAt.comp
    (f := fun p : ℝ × ℝ × ℂ => ((Circle.exp p.1 : ℂ), p.2))
    (Continuous.continuousAt (by fun_prop))).continuousWithinAt

/-! ### Self-maps of the ring -/

/-- An orientation preserving diffeomorphism of the ring, with its inverse: both are smooth at
every point of the ring and inverse to each other on it. -/
structure RingMap where
  /-- The map. -/
  toFun : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)
  /-- The inverse. -/
  invFun : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)
  /-- The map keeps the ring. -/
  mapsTo : MapsTo toFun solidRing solidRing
  /-- The inverse keeps the ring. -/
  mapsTo_inv : MapsTo invFun solidRing solidRing
  /-- The inverse after the map is the identity on the ring. -/
  left_inv : ∀ x ∈ solidRing, invFun (toFun x) = x
  /-- The map after the inverse is the identity on the ring. -/
  right_inv : ∀ x ∈ solidRing, toFun (invFun x) = x
  /-- The map is smooth on the ring. -/
  smooth : ∀ x ∈ solidRing, ContDiffAt ℝ ∞ toFun x
  /-- The inverse is smooth on the ring. -/
  smooth_inv : ∀ x ∈ solidRing, ContDiffAt ℝ ∞ invFun x
  /-- The map preserves the orientation. -/
  det_pos : ∀ x ∈ solidRing, 0 < (fderiv ℝ toFun x).det

/-- The differentials of two maps inverse to each other on the ring are inverse to each other. -/
theorem fderiv_comp_eq_id {f g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hf : ∀ x ∈ solidRing, ContDiffAt ℝ ∞ f x) (hg : ∀ x ∈ solidRing, ContDiffAt ℝ ∞ g x)
    (hm : MapsTo f solidRing solidRing) (hgf : ∀ x ∈ solidRing, g (f x) = x)
    {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ solidRing) : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
  have hcg : ∀ y ∈ solidRing, ContDiffAt ℝ ∞ (g ∘ f) y := fun y hy =>
    (hg _ (hm hy)).comp y (hf y hy)
  have hkey : EqOn (fderiv ℝ (g ∘ f)) (fun _ => ContinuousLinearMap.id ℝ _) (interior solidRing) :=
    fun y hy => by
      have h : g ∘ f =ᶠ[𝓝 y] id :=
        eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 hy) fun z hz => hgf z hz
      rw [h.fderiv_eq, fderiv_id]
  have hcl : EqOn (fderiv ℝ (g ∘ f)) (fun _ => ContinuousLinearMap.id ℝ _) solidRing :=
    hkey.of_subset_closure (fun y hy => ((hcg y hy).continuousAt_fderiv
      (by simp)).continuousWithinAt) continuousOn_const interior_subset closure_interior_ring.ge
  rw [← fderiv_comp x ((hg _ (hm hx)).differentiableAt (by simp))
    ((hf x hx).differentiableAt (by simp))]
  exact hcl hx

/-- The determinants of the differentials of inverse maps are inverse to each other. -/
theorem det_mul_det_eq_one {f g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hf : ∀ x ∈ solidRing, ContDiffAt ℝ ∞ f x) (hg : ∀ x ∈ solidRing, ContDiffAt ℝ ∞ g x)
    (hm : MapsTo f solidRing solidRing) (hgf : ∀ x ∈ solidRing, g (f x) = x)
    {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ solidRing) : (fderiv ℝ g (f x)).det * (fderiv ℝ f x).det = 1 := by
  have h := congrArg ContinuousLinearMap.det (fderiv_comp_eq_id hf hg hm hgf hx)
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
  refine h.trans ?_
  exact LinearMap.det_id

namespace RingMap

instance : CoeFun RingMap fun _ => EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  ⟨toFun⟩

/-- The inverse self-map of the ring. -/
def symm (Φ : RingMap) : RingMap where
  toFun := Φ.invFun
  invFun := Φ.toFun
  mapsTo := Φ.mapsTo_inv
  mapsTo_inv := Φ.mapsTo
  left_inv := Φ.right_inv
  right_inv := Φ.left_inv
  smooth := Φ.smooth_inv
  smooth_inv := Φ.smooth
  det_pos x hx := by
    have h := det_mul_det_eq_one Φ.smooth_inv Φ.smooth Φ.mapsTo_inv Φ.right_inv hx
    exact pos_of_mul_pos_right (h ▸ one_pos) (Φ.det_pos _ (Φ.mapsTo_inv hx)).le

/-- The composite of two self-maps of the ring. -/
def trans (Φ Ψ : RingMap) : RingMap where
  toFun := Ψ.toFun ∘ Φ.toFun
  invFun := Φ.invFun ∘ Ψ.invFun
  mapsTo := Ψ.mapsTo.comp Φ.mapsTo
  mapsTo_inv := Φ.mapsTo_inv.comp Ψ.mapsTo_inv
  left_inv x hx := by
    simp only [comp_apply, Ψ.left_inv _ (Φ.mapsTo hx), Φ.left_inv x hx]
  right_inv x hx := by
    simp only [comp_apply, Φ.right_inv _ (Ψ.mapsTo_inv hx), Ψ.right_inv x hx]
  smooth x hx := (Ψ.smooth _ (Φ.mapsTo hx)).comp x (Φ.smooth x hx)
  smooth_inv x hx := (Φ.smooth_inv _ (Ψ.mapsTo_inv hx)).comp x (Ψ.smooth_inv x hx)
  det_pos x hx := by
    rw [fderiv_comp x ((Ψ.smooth _ (Φ.mapsTo hx)).differentiableAt (by simp))
      ((Φ.smooth x hx).differentiableAt (by simp))]
    show 0 < LinearMap.det ((fderiv ℝ Ψ.toFun (Φ.toFun x)).toLinearMap ∘ₗ
      (fderiv ℝ Φ.toFun x).toLinearMap)
    rw [LinearMap.det_comp]
    exact mul_pos (Ψ.det_pos _ (Φ.mapsTo hx)) (Φ.det_pos x hx)

/-- Two inverse smooth maps of the ring that preserve the orientation at one point give a
self-map of the ring. -/
theorem exists_ringMap {f g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hfm : MapsTo f solidRing solidRing) (hgm : MapsTo g solidRing solidRing)
    (hgf : ∀ x ∈ solidRing, g (f x) = x)
    (hfg : ∀ x ∈ solidRing, f (g x) = x) (hf : ∀ x ∈ solidRing, ContDiffAt ℝ ∞ f x)
    (hg : ∀ x ∈ solidRing, ContDiffAt ℝ ∞ g x) {x₀ : EuclideanSpace ℝ (Fin 4)}
    (hx₀ : x₀ ∈ solidRing)
    (h₀ : 0 < (fderiv ℝ f x₀).det) : ∃ Φ : RingMap, Φ.toFun = f ∧ Φ.invFun = g := by
  refine ⟨⟨f, g, hfm, hgm, hgf, hfg, hf, hg, fun x hx => ?_⟩, rfl, rfl⟩
  by_contra hn
  have hc : ContinuousOn (fun y => (fderiv ℝ f y).det) solidRing := fun y hy =>
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hf y hy).continuousAt_fderiv (by simp))).continuousWithinAt
  obtain ⟨y, hy, hy0⟩ := isPreconnected_ring.intermediate_value hx hx₀ hc
    ⟨not_lt.1 hn, h₀.le⟩
  have h := det_mul_det_eq_one hf hg hfm hgf hy
  rw [show (fderiv ℝ f y).det = 0 from hy0, mul_zero] at h
  exact zero_ne_one h

/-- The differential is bijective. -/
theorem bijective_fderiv (Φ : RingMap) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ solidRing) :
    Bijective (fderiv ℝ Φ x) := by
  exact (LinearMap.equivOfDetNeZero (fderiv ℝ Φ x).toLinearMap (Φ.det_pos x hx).ne').bijective

/-- Interior points go to interior points. -/
theorem mapsTo_interior (Φ : RingMap) : MapsTo Φ (interior solidRing) (interior solidRing) := by
  intro x hx
  have hx' := interior_subset hx
  let A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (LinearEquiv.ofBijective (fderiv ℝ Φ x).toLinearMap
      (Φ.bijective_fderiv hx')).toContinuousLinearEquiv
  have hA : HasStrictFDerivAt Φ.toFun
      (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) x :=
    ((Φ.smooth x hx').hasStrictFDerivAt (by simp)).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  rw [mem_interior_iff_mem_nhds, ← hA.map_nhds_eq_of_equiv]
  exact mem_map.2 (mem_of_superset (mem_interior_iff_mem_nhds.1 hx) Φ.mapsTo)

/-- A point of the ring is interior exactly when its image is. -/
theorem mem_interior_iff (Φ : RingMap) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ solidRing) :
    Φ x ∈ interior solidRing ↔ x ∈ interior solidRing :=
  ⟨fun h => Φ.left_inv x hx ▸ Φ.symm.mapsTo_interior h, fun h => Φ.mapsTo_interior h⟩

/-- The condition under which two dual handles may be glued: the map and its inverse carry the
part `r ≤ 11/20` of the ring to the part `3/5 < r`. -/
def IsSpread (Φ : RingMap) : Prop :=
  ∀ x ∈ solidRing, ‖zPart x‖ ≤ 11 / 20 →
    3 / 5 < ‖zPart (Φ x)‖ ∧ 3 / 5 < ‖zPart (Φ.invFun x)‖

/-- The inverse of a spreading map is spreading. -/
theorem IsSpread.symm {Φ : RingMap} (h : Φ.IsSpread) : Φ.symm.IsSpread := fun x hx hr =>
  ⟨(h x hx hr).2, (h x hx hr).1⟩

end RingMap

end Kirby.DualHandles
