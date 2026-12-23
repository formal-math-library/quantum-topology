/-
The loop through a standing 1-handle that is closed by a cap.
-/
import Canon.Lemmas.FurtherNotions.KirbyErase.Deleted
import Canon.Lemmas.FurtherNotions.KirbyErase.Shapes
import Canon.Lemmas.FurtherNotions.KirbySlide.RadialCable
import Canon.Lemmas.Skein.OpensRestrict

/-!
# The loop through a standing 1-handle under a cap

The innermost legs on the two feet of a standing 1-handle and the cap that joins them form a loop
through the handle.

## Main definitions

* `FurtherNotions.KirbyErase.capLoop i n ε`: the loop through the standard handle `i`, drawn outside its
  feet as a strip of half width `ε`.

## Main results

* `FurtherNotions.KirbyErase.isHoop_capStrip`: it is a strip from one foot to the other.
-/

open Set Function Metric Skein
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbyErase

open RelativeHandlebody

/-! ### The height along a cap -/

/-- An odd increasing function that is `v ^ 2 + 1` for `1 ≤ v`. -/
def bend (v : ℝ) : ℝ :=
  2 * v + (v - 1) ^ 2 * Real.smoothTransition v - (v + 1) ^ 2 * Real.smoothTransition (-v)

/-- The function `bend` is odd. -/
theorem bend_neg (v : ℝ) : bend (-v) = -bend v := by
  rw [bend, bend, neg_neg]
  ring

/-- From `1` on, the function `bend` is `v ^ 2 + 1`. -/
theorem bend_of_one_le {v : ℝ} (hv : 1 ≤ v) : bend v = v ^ 2 + 1 := by
  rw [bend, Real.smoothTransition.one_of_one_le hv,
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The function `bend` is an increasing diffeomorphism of the line. -/
theorem isIncrDiffeo_bend : TangleB.IsIncrDiffeo bend := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : ContDiff ℝ ∞ bend := ((contDiff_const.mul contDiff_id).add
    (((contDiff_id.sub contDiff_const).pow 2).mul hs)).sub
    (((contDiff_id.add contDiff_const).pow 2).mul (hs.comp contDiff_neg))
  refine ⟨h1, fun v => ?_, ?_⟩
  · have hd : ∀ x, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x := fun x =>
      (hs.differentiable (by simp) x).hasDerivAt
    have h0 : ∀ x, 0 ≤ deriv Real.smoothTransition x := fun x =>
      Real.smoothTransition.monotone.deriv_nonneg
    have h2 : HasDerivAt bend (2 * 1 + (2 * (v - 1) ^ 1 * 1 * Real.smoothTransition v +
        (v - 1) ^ 2 * deriv Real.smoothTransition v) -
        (2 * (v + 1) ^ 1 * 1 * Real.smoothTransition (-v) +
          (v + 1) ^ 2 * (deriv Real.smoothTransition (-v) * -1))) v :=
      (((hasDerivAt_id v).const_mul 2).add ((((hasDerivAt_id v).sub_const 1).pow 2).mul (hd v))).sub
        ((((hasDerivAt_id v).add_const 1).pow 2).mul ((hd (-v)).comp v (hasDerivAt_neg v)))
    rw [h2.deriv]
    have h3 := mul_nonneg (sq_nonneg (v - 1)) (h0 v)
    have h4 := mul_nonneg (sq_nonneg (v + 1)) (h0 (-v))
    have key : ∀ x, 0 < x → 0 < 1 + (x - 1) * Real.smoothTransition x := fun x hx => by
      have h5 := Real.smoothTransition.nonneg x
      obtain h6 | h6 := (Real.smoothTransition.le_one x).lt_or_eq
      · nlinarith
      · rw [h6]
        linarith
    obtain hv | rfl | hv := lt_trichotomy v 0
    · have h5 := key (-v) (by linarith)
      rw [Real.smoothTransition.zero_of_nonpos hv.le]
      linarith
    · rw [neg_zero, Real.smoothTransition.zero_of_nonpos le_rfl] at *
      linarith
    · have h5 := key v hv
      rw [Real.smoothTransition.zero_of_nonpos (by linarith : -v ≤ 0)]
      linarith
  · have h2 : ∀ y, 2 ≤ y → ∃ v, bend v = y := fun y hy => by
      have h3 : 1 ≤ √(y - 1) := by
        rw [Real.one_le_sqrt]
        linarith
      exact ⟨√(y - 1), by rw [bend_of_one_le h3, Real.sq_sqrt (by linarith), sub_add_cancel]⟩
    intro y
    obtain ⟨v, hv⟩ := h2 (|y| + 2) (by linarith [abs_nonneg y])
    refine mem_range_of_exists_le_of_exists_ge h1.continuous ⟨-v, ?_⟩ ⟨v, ?_⟩
    · rw [bend_neg, hv]
      linarith [neg_abs_le y]
    · rw [hv]
      linarith [le_abs_self y]

/-! ### The loop in coordinates -/

/-- The points of the loop: `q.1` runs along the loop, from one foot to the other, and `q.2` across
it. -/
def capPoint (i : ℕ) (o : ℝ) (q : ℝ × ℝ) : Space :=
  !₂[2 * i + 1 + (arch (1 / 2 - o * spread (5 / 2 - q.1 ^ 2)) 2 (-1) q.1).1,
    q.2 * spread (5 / 2 - q.1 ^ 2), 3 - q.1 ^ 2]

/-- The height along the loop, from `-7 / 2` on one foot to `7 / 2` on the other: the parameter
`bend` of its points. -/
def along (x : ℝ × ℝ) (s : ℝ) : ℝ :=
  cableHeight (x, 17 / 2 * s) - cableHeight (x, 17 / 2 * (1 - s)) + 17 / 2 * (1 / 2 - s)

/-- On the first part of the loop, `along` is the height above the first foot, less `7 / 2`. -/
theorem along_of_le (x : ℝ × ℝ) {s : ℝ} (hs : s ≤ 3 / 5) :
    along x s = cableHeight (x, 17 / 2 * s) - 7 / 2 := by
  rw [along, cableHeight_of_ge (q := (x, 17 / 2 * (1 - s)))
    (show 6 / 5 ≤ 17 / 2 * (1 - s) by linarith)]
  ring

/-- The function `along` changes its sign when the loop is run through backwards. -/
theorem along_one_sub (x : ℝ × ℝ) (s : ℝ) : along x (1 - s) = -along x s := by
  rw [along, along, sub_sub_cancel]
  ring

/-- The function `along` has a positive derivative in the parameter of the loop. -/
theorem exists_hasDerivAt_along (x : ℝ × ℝ) (s : ℝ) : ∃ d, 0 < d ∧ HasDerivAt (along x) d s := by
  have key : ∀ s < 3 / 5, ∃ d, 0 < d ∧ HasDerivAt (along x) d s := fun s hs => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_cableHeight x (17 / 2 * s)
    refine ⟨d * (17 / 2 * 1), by positivity, HasDerivAt.congr_of_eventuallyEq
      ((h.comp s ((hasDerivAt_id s).const_mul (17 / 2))).sub_const (7 / 2)) ?_⟩
    filter_upwards [Iio_mem_nhds hs] with r hr using along_of_le x (le_of_lt hr)
  obtain hs | hs := lt_or_ge s (3 / 5)
  · exact key s hs
  · obtain ⟨d, hd, h⟩ := key (1 - s) (by linarith)
    refine ⟨d, hd, ((h.comp s ((hasDerivAt_id s).const_sub 1)).neg.congr_of_eventuallyEq
      (.of_forall fun r => ?_)).congr_deriv (by ring)⟩
    simp [along_one_sub]

/-- The function `along` is smooth in all its variables. -/
theorem contDiff_along : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => along p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => (p.1, 17 / 2 * p.2) := by fun_prop
  have h2 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => (p.1, 17 / 2 * (1 - p.2)) := by fun_prop
  have h3 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => 17 / 2 * (1 / 2 - p.2) := by fun_prop
  exact ((contDiff_cableHeight.comp h1).sub (contDiff_cableHeight.comp h2)).add h3

/-- The points of the loop depend smoothly on their coordinates. -/
theorem contDiff_capPoint (i : ℕ) (o : ℝ) : ContDiff ℝ ∞ (capPoint i o) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => spread (5 / 2 - q.1 ^ 2) :=
    contDiff_spread.comp (contDiff_const.sub (contDiff_fst.pow 2))
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 / √(flare (q.1 ^ 2)) :=
    contDiff_fst.div ((contDiff_flare.comp (contDiff_fst.pow 2)).sqrt fun q => (flare_pos _).ne')
      fun q => (Real.sqrt_pos.2 (flare_pos _)).ne'
  refine (contDiff_piLp 2).2 fun j => ?_
  fin_cases j
  · exact contDiff_const.add ((contDiff_const.sub (contDiff_const.mul h1)).mul h2)
  · exact contDiff_snd.mul h1
  · exact contDiff_const.sub (contDiff_fst.pow 2)

/-- Near its ends the loop consists of the legs on the feet. -/
theorem capPoint_sqrt (i : ℕ) (b : Bool) {q : (ℝ × ℝ) × ℝ} (hq : cableHeight q ≤ 3 / 2) :
    capPoint i q.1.1 ((if b then 1 else -1) * √(5 / 2 - cableHeight q), q.1.2) =
      standardFoot i (1 / 2) b (cableRay 1 q) := by
  have h1 : 1 ≤ √(5 / 2 - cableHeight q) := by
    rw [Real.one_le_sqrt]
    linarith
  have h2 : ((if b then 1 else -1) * √(5 / 2 - cableHeight q)) ^ 2 = 5 / 2 - cableHeight q := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    cases b <;> simp
  have h3 : 5 / 2 - (5 / 2 - cableHeight q) = cableHeight q := sub_sub_cancel _ _
  rw [capPoint, h2, h3]
  cases b
  · rw [if_neg (by simp), neg_one_mul, arch_neg, arch_of_one_le h1]
    ext j
    fin_cases j <;> simp [standardFoot, cableRay] <;> ring
  · rw [if_pos rfl, one_mul, arch_of_one_le h1]
    ext j
    fin_cases j <;> simp [standardFoot, cableRay] <;> ring

/-- The function `along` is strictly increasing in the parameter of the loop. -/
theorem strictMono_along (x : ℝ × ℝ) : StrictMono (along x) :=
  strictMono_of_deriv_pos fun s => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_along x s
    rwa [h.deriv]

/-- The parameters between the two feet. -/
theorem abs_bend_lt_iff {v : ℝ} : |bend v| < 7 / 2 ↔ v ^ 2 < 5 / 2 := by
  have h3 : 1 ≤ √(5 / 2) := by
    rw [Real.one_le_sqrt]
    norm_num
  have h4 : bend √(5 / 2) = 7 / 2 := by
    rw [bend_of_one_le h3, Real.sq_sqrt (by norm_num)]
    norm_num
  have h6 := isIncrDiffeo_bend.strictMono
  rw [abs_lt, ← h4, ← bend_neg, h6.lt_iff_lt, h6.lt_iff_lt, ← abs_lt, Real.lt_sqrt (abs_nonneg v),
    sq_abs]

/-- The parameter stays between the two feet. -/
theorem sq_invFun_bend_lt (x : ℝ × ℝ) {s : ℝ} (hs : -1 < 17 / 2 * s) (hs' : -1 < 17 / 2 * (1 - s)) :
    invFun bend (along x s) ^ 2 < 5 / 2 := by
  have key : ∀ s, -1 < 17 / 2 * s → -(7 / 2) < along x s := fun s hs => by
    obtain h | h := le_total s (3 / 5)
    · rw [along_of_le x h]
      linarith [cableHeight_pos (q := (x, 17 / 2 * s)) hs]
    · refine lt_of_lt_of_le ?_ ((strictMono_along x).monotone h)
      rw [along_of_le x le_rfl]
      linarith [cableHeight_pos (q := (x, 17 / 2 * (3 / 5))) (by norm_num)]
  have h2 := key (1 - s) hs'
  rw [along_one_sub] at h2
  rw [← abs_bend_lt_iff, isIncrDiffeo_bend.apply_invFun]
  exact abs_lt.2 ⟨key s hs, by linarith⟩

/-- Every parameter between the two feet occurs. -/
theorem exists_along_eq (x : ℝ × ℝ) {y : ℝ} (hy : |y| < 7 / 2) : ∃ s, along x s = y := by
  have key : ∀ y, -(7 / 2) < y → y ≤ 0 → ∃ s, along x s = y := fun y hy hy' => by
    obtain ⟨u, hu⟩ := exists_cableHeight_eq x (show 0 < y + 7 / 2 by linarith)
    have h1 : u ≤ 17 / 4 := by
      rw [← (strictMono_cableHeight x).le_iff_le, hu, cableHeight_of_ge (by norm_num)]
      norm_num
      linarith
    refine ⟨u / (17 / 2), ?_⟩
    rw [along_of_le x (by linarith), mul_div_cancel₀ _ (by norm_num), hu, add_sub_cancel_right]
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  obtain h | h := le_total y 0
  · exact key y h1 h
  · obtain ⟨s, hs⟩ := key (-y) (by linarith) (by linarith)
    exact ⟨1 - s, by rw [along_one_sub, hs, neg_neg]⟩

/-- The coordinates of the points of the loop. -/
def capCoord (i : ℕ) (o : ℝ) (p : Space) : ℝ × ℝ :=
  ((p 0 - (2 * i + 1)) * √(flare (3 - p 2)) / (1 / 2 - o * spread (p 2 - 1 / 2)),
    p 1 / spread (p 2 - 1 / 2))

/-- The loop as a strip that runs from one foot to the other. -/
def capStrip (i : ℕ) (o ε : ℝ) (p : ℝ × ℝ) : Space :=
  capPoint i o (invFun bend (along (o, ε * widthClamp 1 p.2) p.1), ε * widthClamp 1 p.2)

/-- The first and the last part of the strip are the legs above the two feet. -/
theorem capStrip_side (i : ℕ) (o ε : ℝ) (b : Bool) {s : ℝ} (hs : 17 / 2 * s ≤ 9 / 4) (t : ℝ) :
    capStrip i o ε (if b then 1 - s else s, t) =
      standardFoot i (1 / 2) b (cableRay 1 ((o, ε * widthClamp 1 t), 17 / 2 * s)) := by
  set x : ℝ × ℝ := (o, ε * widthClamp 1 t) with hx
  have h1 : cableHeight (x, 17 / 2 * s) ≤ 3 / 2 :=
    ((strictMono_cableHeight x).monotone hs).trans_eq <| by
      rw [cableHeight_of_ge (q := (x, 9 / 4)) (by norm_num)]
      norm_num
  have h2 : 1 ≤ √(5 / 2 - cableHeight (x, 17 / 2 * s)) := by
    rw [Real.one_le_sqrt]
    linarith
  have h3 := along_of_le x (show s ≤ 3 / 5 by linarith)
  have h4 : along x (if b then 1 - s else s) =
      bend ((if b then 1 else -1) * √(5 / 2 - cableHeight (x, 17 / 2 * s))) := by
    have h5 := bend_of_one_le h2
    rw [Real.sq_sqrt (by linarith)] at h5
    cases b
    · rw [if_neg (by simp), if_neg (by simp), neg_one_mul, bend_neg, h5, h3]
      ring
    · rw [if_pos rfl, if_pos rfl, one_mul, h5, along_one_sub, h3]
      ring
  rw [← capPoint_sqrt i b h1, capStrip, ← hx, h4, isIncrDiffeo_bend.invFun_apply]

variable {i : ℕ} {o : ℝ}

/-- The half width of the loop is positive at every height above the feet. -/
theorem half_sub_pos (ho : |o| < 3 / 16) (z : ℝ) (hz : 0 < z) : 0 < 1 / 2 - o * spread z := by
  have h1 := abs_lt.1 ho
  have h2 := spread_le_one z
  have h3 := spread_pos hz
  nlinarith

/-- The coordinates of a point of the loop are those from which it is made. -/
theorem capCoord_capPoint (ho : |o| < 3 / 16) {q : ℝ × ℝ} (hq : q.1 ^ 2 < 5 / 2) :
    capCoord i o (capPoint i o q) = q := by
  have h1 := half_sub_pos ho (5 / 2 - q.1 ^ 2) (by linarith)
  have h2 := spread_pos (show 0 < 5 / 2 - q.1 ^ 2 by linarith)
  have h3 := Real.sqrt_pos.2 (flare_pos (q.1 ^ 2))
  have e1 : 3 - (3 - q.1 ^ 2) = q.1 ^ 2 := by ring
  have e2 : 3 - q.1 ^ 2 - 1 / 2 = 5 / 2 - q.1 ^ 2 := by ring
  ext
  · simp only [capCoord, capPoint, arch, Matrix.cons_val_zero, Matrix.cons_val, e1, e2]
    generalize 1 / 2 - o * spread (5 / 2 - q.1 ^ 2) = B at h1
    field_simp
    ring
  · simp only [capCoord, capPoint, Matrix.cons_val_one, Matrix.cons_val, e2]
    exact mul_div_cancel_right₀ _ h2.ne'

/-- The points of the loop form an immersed strip between its feet. -/
theorem injective_fderiv_capPoint (ho : |o| < 3 / 16) {q : ℝ × ℝ} (hq : q.1 ^ 2 < 5 / 2) :
    Injective (fderiv ℝ (capPoint i o) q) := by
  have h1 := half_sub_pos ho (5 / 2 - q.1 ^ 2) (by linarith)
  have h2 := spread_pos (show 0 < 5 / 2 - q.1 ^ 2 by linarith)
  have e2 : 3 - q.1 ^ 2 - 1 / 2 = 5 / 2 - q.1 ^ 2 := by ring
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : Space => p j := fun j =>
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff
  have hs : ContDiff ℝ ∞ fun p : Space => spread (p 2 - 1 / 2) :=
    contDiff_spread.comp ((hp 2).sub contDiff_const)
  have hf : ContDiff ℝ ∞ fun p : Space => √(flare (3 - p 2)) :=
    (contDiff_flare.comp (contDiff_const.sub (hp 2))).sqrt fun p => (flare_pos _).ne'
  have hg : ContDiffAt ℝ ∞ (capCoord i o) (capPoint i o q) :=
    (((((hp 0).sub contDiff_const).mul hf).contDiffAt.div
      (contDiff_const.sub (contDiff_const.mul hs)).contDiffAt (by
        show 1 / 2 - o * spread (3 - q.1 ^ 2 - 1 / 2) ≠ 0
        rw [e2]
        exact h1.ne')).prodMk ((hp 1).contDiffAt.div hs.contDiffAt (by
        show spread (3 - q.1 ^ 2 - 1 / 2) ≠ 0
        rw [e2]
        exact h2.ne')))
  refine injective_fderiv_of_leftInverse ((contDiff_capPoint i o).differentiable (by simp) q)
    (hg.differentiableAt (by simp)) ?_
  have ho' : IsOpen {q : ℝ × ℝ | q.1 ^ 2 < 5 / 2} :=
    isOpen_lt (continuous_fst.pow 2) continuous_const
  filter_upwards [ho'.mem_nhds hq] with q hq using capCoord_capPoint ho hq

/-- Up to the sphere of radius `2` the legs are radial. -/
theorem cableRay_eq_smul {σ : ℝ} (x : ℝ × ℝ) {u : ℝ} (hu : u ≤ 1) :
    cableRay σ (x, u) = (2 : ℝ) ^ u • cableRay σ (x, 0) := by
  have h0 : ((x, (0 : ℝ)) : (ℝ × ℝ) × ℝ).2 ≤ 1 := zero_le_one
  have hu : ((x, u) : (ℝ × ℝ) × ℝ).2 ≤ 1 := hu
  ext j
  fin_cases j <;>
  · simp only [cableRay, spread_cableHeight hu, spread_cableHeight h0, PiLp.smul_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    simp only [cableHeight_of_le hu, cableHeight_of_le h0, Real.rpow_zero, smul_eq_mul]
    ring

/-- An arch of half width `b` stays within the distance `b` of its middle line, also for `b = 0`. -/
theorem abs_arch_le {b : ℝ} (hb : 0 ≤ b) (h c v : ℝ) : |(arch b h c v).1| ≤ b := by
  have h1 := Real.sqrt_pos.2 (flare_pos (v ^ 2))
  have h2 : v ^ 2 ≤ flare (v ^ 2) := by
    obtain h3 | h3 := le_total 1 (v ^ 2)
    · rw [flare_of_one_le h3]
    · have h4 := Real.smoothTransition.le_one (v ^ 2)
      rw [flare]
      nlinarith
  rw [arch, abs_mul, abs_of_nonneg hb, abs_div, abs_of_pos h1]
  refine mul_le_of_le_one_right hb ((div_le_one h1).2 ?_)
  exact Real.abs_le_sqrt h2

/-- The box that contains the loop. -/
theorem capPoint_mem (ho : |o| < 3 / 16) {q : ℝ × ℝ} (hq : q.1 ^ 2 < 5 / 2) :
    |capPoint i o q 0 - (2 * i + 1)| < 1 ∧ 1 / 2 < capPoint i o q 2 ∧ capPoint i o q 2 ≤ 3 := by
  have h1 := half_sub_pos ho (5 / 2 - q.1 ^ 2) (by linarith)
  have h2 := abs_arch_le h1.le 2 (-1) q.1
  have h3 := spread_pos (show 0 < 5 / 2 - q.1 ^ 2 by linarith)
  have h4 := spread_le_one (5 / 2 - q.1 ^ 2)
  have h5 := abs_lt.1 ho
  refine ⟨?_, ?_, ?_⟩
  · show |2 * (i : ℝ) + 1 + _ - (2 * i + 1)| < 1
    rw [add_sub_cancel_left]
    nlinarith
  · show 1 / 2 < 3 - q.1 ^ 2
    linarith
  · show 3 - q.1 ^ 2 ≤ 3
    linarith [sq_nonneg q.1]

/-- The loop is far above the feet, except for the lower parts of the legs. -/
theorem two_lt_capStrip (i : ℕ) (o ε : ℝ) {s : ℝ} (hs : 9 / 4 < 17 / 2 * s)
    (hs' : 9 / 4 < 17 / 2 * (1 - s)) (t : ℝ) : 2 < capStrip i o ε (s, t) 2 := by
  set x : ℝ × ℝ := (o, ε * widthClamp 1 t)
  have key : ∀ s, 9 / 4 < 17 / 2 * s → -2 < along x s := fun s hs => by
    refine lt_of_eq_of_lt ?_ (strictMono_along x (show 9 / 34 < s by linarith))
    rw [along_of_le x (by norm_num), cableHeight_of_ge (by norm_num)]
    norm_num
  have h1 := key s hs
  have h2 := key (1 - s) hs'
  rw [along_one_sub] at h2
  have h3 : bend 1 = 2 := by
    rw [bend_of_one_le le_rfl]
    norm_num
  have h4 := isIncrDiffeo_bend.strictMono
  have h5 := isIncrDiffeo_bend.apply_invFun (along x s)
  have h6 : invFun bend (along x s) < 1 := by
    rw [← h4.lt_iff_lt, h5, h3]
    linarith
  have h7 : -1 < invFun bend (along x s) := by
    rw [← h4.lt_iff_lt, h5, bend_neg, h3]
    exact h1
  show 2 < 3 - invFun bend (along x s) ^ 2
  nlinarith

/-- A map of the plane that keeps the second coordinate up to a change of parameter. -/
theorem injective_fderiv_prodMk {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {s t d e : ℝ}
    (hF : DifferentiableAt ℝ F (s, t)) (hd : HasDerivAt (fun s => F (s, t)) d s) (hd0 : d ≠ 0)
    (hg : HasDerivAt g e t) (he0 : e ≠ 0) :
    Injective (fderiv ℝ (fun p : ℝ × ℝ => (F p, g p.2)) (s, t)) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => g p.2) (e • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
    HasDerivAt.comp_hasFDerivAt (f := fun p : ℝ × ℝ => p.2) (s, t) hg hasFDerivAt_snd
  have h2 : fderiv ℝ F (s, t) (1, 0) = d := (HasFDerivAt.comp_hasDerivAt (f := fun r => (r, t)) s
    hF.hasFDerivAt ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))).unique hd
  rw [(hF.hasFDerivAt.prodMk h1).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h3 : e * v.2 = 0 := congrArg Prod.snd hv
  have h4 : fderiv ℝ F (s, t) v = 0 := congrArg Prod.fst hv
  have h5 : v.2 = 0 := (mul_eq_zero.1 h3).resolve_left he0
  have h6 : v = v.1 • ((1, 0) : ℝ × ℝ) := Prod.ext (by simp) (by simp [h5])
  rw [h6, map_smul, h2, smul_eq_mul] at h4
  rw [h6, (mul_eq_zero.1 h4).resolve_right hd0, zero_smul]

/-- The coordinate across the strip is a smooth function of its parameters. -/
theorem contDiff_capStrip_snd (ε : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => ε * widthClamp 1 p.2 :=
  contDiff_const.mul ((contDiff_widthClamp 1).comp contDiff_snd)

/-- The coordinate along the strip is a smooth function of its parameters. -/
theorem contDiff_capStrip_fst (o ε : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
    invFun bend (along (o, ε * widthClamp 1 p.2) p.1) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (((o, ε * widthClamp 1 p.2), p.1) : (ℝ × ℝ) × ℝ) :=
    (contDiff_const.prodMk (contDiff_capStrip_snd ε)).prodMk contDiff_fst
  exact isIncrDiffeo_bend.invFun.contDiff.comp (contDiff_along.comp h1 :)

/-- The strip is immersed, up to its edges. -/
theorem injective_fderiv_capStrip (ho : |o| < 3 / 16) {ε s t : ℝ} (hε : 0 < ε)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : |t| ≤ 1) :
    Injective (fderiv ℝ (capStrip i o ε) (s, t)) := by
  have h1 := contDiff_capStrip_fst o ε
  have h2 := contDiff_capStrip_snd ε
  have h3 : HasDerivAt (fun t => ε * widthClamp 1 t) (ε * 1) t := by
    refine ((hasDerivAt_id t).congr_of_eventuallyEq ?_).const_mul ε
    have h4 : IsOpen {t : ℝ | |t| < 1 + 1 / 2} := isOpen_lt continuous_abs continuous_const
    filter_upwards [h4.mem_nhds (show |t| < 1 + 1 / 2 by linarith)] with r hr using
      widthClamp_of_abs_le one_pos (le_of_lt hr)
  obtain ⟨d, hd, h4⟩ := exists_hasDerivAt_along (o, ε * widthClamp 1 t) s
  have h5 := (isIncrDiffeo_bend.invFun.hasDerivAt (along (o, ε * widthClamp 1 t) s)).comp s h4
  have h6 := injective_fderiv_prodMk (h1.differentiable (by simp) (s, t)) h5
    (mul_pos (isIncrDiffeo_bend.invFun.deriv_pos _) hd).ne' h3 (by positivity)
  have h7 := sq_invFun_bend_lt (o, ε * widthClamp 1 t) (s := s) (by linarith [hs.1])
    (by linarith [hs.2])
  have h8 := fderiv_comp (s, t) ((contDiff_capPoint i o).differentiable (by simp) _)
    ((h1.prodMk h2).differentiable (by simp) (s, t))
  rw [show capStrip i o ε = capPoint i o ∘ fun p : ℝ × ℝ =>
    (invFun bend (along (o, ε * widthClamp 1 p.2) p.1), ε * widthClamp 1 p.2) from rfl, h8]
  exact (injective_fderiv_capPoint ho h7).comp h6

/-- Different parameters belong to different points of the strip. -/
theorem eq_of_capStrip_eq (ho : |o| < 3 / 16) {ε s s' t t' : ℝ} (hε : 0 < ε)
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (e : capStrip i o ε (s, t) = capStrip i o ε (s', t')) : s = s' ∧ t = t' := by
  have h0 : ∀ {s}, s ∈ Icc (0 : ℝ) 1 → -1 < 17 / 2 * s ∧ -1 < 17 / 2 * (1 - s) := fun hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 := congrArg (capCoord i o) e
  rw [capStrip, capStrip, capCoord_capPoint ho (sq_invFun_bend_lt _ (h0 hs).1 (h0 hs).2),
    capCoord_capPoint ho (sq_invFun_bend_lt _ (h0 hs').1 (h0 hs').2), Prod.mk.injEq] at h1
  obtain ⟨h1, h2⟩ := h1
  simp only [widthClamp_of_abs_le one_pos (ht.trans (by norm_num : (1 : ℝ) ≤ 1 + 1 / 2)),
    widthClamp_of_abs_le one_pos (ht'.trans (by norm_num : (1 : ℝ) ≤ 1 + 1 / 2))] at h1 h2
  obtain rfl := mul_left_cancel₀ hε.ne' h2
  exact ⟨(strictMono_along _).injective (isIncrDiffeo_bend.invFun.strictMono.injective h1), rfl⟩

/-- Outside the tube of the handle the loop does not meet its feet. -/
theorem capStrip_ne_standardFoot (ho : |o| < 3 / 16) (ε : ℝ) {s : ℝ} (hs : 1 ≤ 17 / 2 * s)
    (hs' : 1 ≤ 17 / 2 * (1 - s)) (t : ℝ) (b : Bool) {v : Space} (hv : v ∈ ball (0 : Space) 2) :
    capStrip i o ε (s, t) ≠ standardFoot i (1 / 2) b v := fun e => by
  have hv' := mem_ball_zero_iff.1 hv
  have key : ∀ (c : Bool) (r : ℝ), 1 ≤ 17 / 2 * r → 17 / 2 * r ≤ 9 / 4 →
      capStrip i o ε (if c then 1 - r else r, t) ≠ standardFoot i (1 / 2) b v :=
    fun c r hr hr' e => by
      rw [capStrip_side i o ε c hr' t] at e
      have h2 : |cableRay 1 ((o, ε * widthClamp 1 t), 17 / 2 * r) 0| ≤ 4 := by
        have h3 := spread_pos (cableHeight_pos (q := ((o, ε * widthClamp 1 t), 17 / 2 * r))
          (by linarith))
        have h4 := spread_le_one (cableHeight ((o, ε * widthClamp 1 t), 17 / 2 * r))
        show |8 * (o * spread _)| ≤ 4
        rw [abs_mul, abs_mul, abs_of_pos h3, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        nlinarith [abs_nonneg o]
      obtain ⟨-, rfl⟩ := eq_of_standardFoot_apply_zero h2
        ((abs_apply_le (ball_subset_closedBall hv) 0).trans_lt (by norm_num))
        (congrArg (fun p : Space => p 0) e)
      rw [← standardFoot_injective _ _ _ e, norm_cableRay_lt_two_iff (by norm_num)
        (show -1 < 17 / 2 * r by linarith)] at hv'
      exact hv'.not_ge hr
  obtain h2 | h2 := le_or_gt (17 / 2 * s) (9 / 4)
  · exact key false s hs h2 e
  obtain h3 | h3 := le_or_gt (17 / 2 * (1 - s)) (9 / 4)
  · exact key true (1 - s) hs' h3 (by simpa using e)
  have h4 := two_lt_capStrip i o ε h2 h3 t
  rw [e, standardFoot_apply_two] at h4
  linarith [(le_abs_self _).trans (abs_apply_le (ball_subset_closedBall hv) 2)]

/-- **The loop is a strip from one foot to the other.** -/
theorem isHoop_capStrip (ho : |o| < 3 / 16) {R : Region} {ε : ℝ} (hε : 0 < ε)
    (hi : standardFoot i (1 / 2) ∈ R.feet)
    (hR : ∀ p : Space, |p 0 - (2 * i + 1)| < 1 → 1 / 2 < p 2 → p 2 ≤ 3 → p ∈ R.carrier ∧
      ∀ ψ ∈ R.feet, ∀ b, ∀ v ∈ closedBall (0 : Space) 2, ψ b v = p → ψ = standardFoot i (1 / 2)) :
    R.IsHoop (standardFoot i (1 / 2)) (17 / 2) (fun t => cableRay 1 ((o, ε * widthClamp 1 t), 0))
      (capStrip i o ε) where
  mem_feet := hi
  two_lt := by norm_num
  contDiff := (contDiff_capPoint i o).comp
    ((contDiff_capStrip_fst o ε).prodMk (contDiff_capStrip_snd ε))
  injective_fderiv s hs t ht := injective_fderiv_capStrip ho hε hs ht
  injective s hs s' hs' t t' ht ht' := eq_of_capStrip_eq ho hε hs hs' ht ht'
  norm_eq t := by
    rw [norm_cableRay_of_le (by norm_num) (show (0 : ℝ) ≤ 1 by norm_num), Real.rpow_zero]
  start s t hs := by
    rw [← cableRay_eq_smul _ (abs_lt.1 hs).2.le,
      ← capStrip_side i o ε false (by linarith [(abs_lt.1 hs).2]) t]
    simp
  finish s t hs := by
    rw [← cableRay_eq_smul _ (abs_lt.1 hs).2.le,
      ← capStrip_side i o ε true (by linarith [(abs_lt.1 hs).2]) t]
    simp
  mem_carrier s t hs hs' := by
    have h1 := capPoint_mem (i := i) (q := (_, ε * widthClamp 1 t)) ho
      (sq_invFun_bend_lt (o, ε * widthClamp 1 t) hs hs')
    exact (hR _ h1.1 h1.2.1 h1.2.2).1
  ne s t hs hs' ψ hψ b v hv e := by
    have h1 := capPoint_mem (i := i) (q := (_, ε * widthClamp 1 t)) ho
      (sq_invFun_bend_lt (o, ε * widthClamp 1 t) (s := s) (by linarith) (by linarith))
    obtain rfl := (hR _ h1.1 h1.2.1 h1.2.2).2 ψ hψ b v (ball_subset_closedBall hv) e.symm
    exact capStrip_ne_standardFoot ho ε hs hs' t b hv e

/-! ### The loop as a set -/

/-- The innermost legs on the feet of the standard handle `i` at the height `1 / 2`, with `n + 1`
legs on each foot, up to the height `1`, and the cap that joins them. -/
def capLoop (i n : ℕ) (ε : ℝ) : Set Space :=
  {p | 1 / 2 < p 2 ∧ p 2 ≤ 1 ∧ |p 1| ≤ ε * spread (p 2 - 1 / 2) ∧
    |p 0 - (2 * i + 1)| = 1 / 2 - offset (n + 1) n * spread (p 2 - 1 / 2)} ∪
  {p | |p 1| ≤ ε ∧ (p 0, p 2 - 1) ∈ cap (2 * i + 1) n}

/-- The loop consists of the points between the two feet whose coordinate across it is at most `ε`.
-/
theorem mem_capLoop_iff {n : ℕ} {ε : ℝ} {p : Space} : p ∈ capLoop i n ε ↔ ∃ q : ℝ × ℝ,
    q.1 ^ 2 < 5 / 2 ∧ |q.2| ≤ ε ∧ p = capPoint i (offset (n + 1) n) q := by
  have hB : ∀ z : ℝ, 0 < z → 0 < 1 / 2 - offset (n + 1) n * spread z :=
    half_sub_pos (abs_offset_lt n.lt_succ_self)
  constructor
  · rintro (⟨h0, h1, h2, h3⟩ | ⟨h1, h2, v, h3⟩)
    · have hs := spread_pos (show 0 < p 2 - 1 / 2 by linarith)
      have h4 : 1 ≤ √(3 - p 2) := by
        rw [Real.one_le_sqrt]
        linarith
      have h5 : √(3 - p 2) ^ 2 = 3 - p 2 := Real.sq_sqrt (by linarith)
      have e2 : 5 / 2 - (3 - p 2) = p 2 - 1 / 2 := by ring
      have key : ∀ v, v ^ 2 = 3 - p 2 →
          p 0 - (2 * i + 1) = (arch (1 / 2 - offset (n + 1) n * spread (p 2 - 1 / 2)) 2 (-1) v).1 →
          ∃ q : ℝ × ℝ, q.1 ^ 2 < 5 / 2 ∧ |q.2| ≤ ε ∧ p = capPoint i (offset (n + 1) n) q :=
        fun v hv hv' => by
          refine ⟨(v, p 1 / spread (p 2 - 1 / 2)), by rw [hv]; linarith, ?_, ?_⟩
          · rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
            exact h2
          · rw [capPoint]
            simp only [hv, e2, ← hv']
            ext j
            fin_cases j
            · simp
            · exact (div_mul_cancel₀ _ hs.ne').symm
            · simp
      obtain h6 | h6 := (abs_eq (hB _ (by linarith)).le).1 h3
      · exact key _ h5 (by rw [arch_of_one_le h4, h6])
      · exact key (-√(3 - p 2)) (by rw [neg_sq, h5]) (by rw [arch_neg, arch_of_one_le h4, h6])
    · have h4 : p 2 - 1 = 2 + -1 * v ^ 2 := congrArg Prod.snd h3
      have h5 : p 0 - (2 * i + 1) = _ := congrArg Prod.fst h3
      have h6 : spread (5 / 2 - v ^ 2) = 1 := spread_of_ge (by linarith)
      refine ⟨(v, p 1), by dsimp only; linarith, h1, ?_⟩
      rw [capPoint]
      simp only [h6, mul_one]
      rw [← half, ← h5]
      ext j
      fin_cases j
      · simp
      · simp
      · show p 2 = 3 - v ^ 2
        linarith
  · rintro ⟨⟨v, τ⟩, hv, hτ, rfl⟩
    dsimp only at hv hτ
    have hs := spread_pos (show 0 < 5 / 2 - v ^ 2 by linarith)
    have e2 : 3 - v ^ 2 - 1 / 2 = 5 / 2 - v ^ 2 := by ring
    obtain h1 | h1 := le_total (v ^ 2) 2
    · have h2 : spread (5 / 2 - v ^ 2) = 1 := spread_of_ge (by linarith)
      refine Or.inr ⟨?_, ?_, v, ?_⟩
      · show |τ * spread (5 / 2 - v ^ 2)| ≤ ε
        rwa [h2, mul_one]
      · show 0 ≤ 3 - v ^ 2 - 1
        linarith
      · show (2 * (i : ℝ) + 1 + _ - (2 * i + 1), 3 - v ^ 2 - 1) = _
        rw [add_sub_cancel_left, h2, mul_one, ← half]
        exact Prod.ext rfl (by simp only [arch]; ring)
    · refine Or.inl ⟨?_, ?_, ?_, ?_⟩
      · show 1 / 2 < 3 - v ^ 2
        linarith
      · show 3 - v ^ 2 ≤ 1
        linarith
      · show |τ * spread (5 / 2 - v ^ 2)| ≤ ε * spread (3 - v ^ 2 - 1 / 2)
        rw [e2, abs_mul, abs_of_pos hs]
        exact mul_le_mul_of_nonneg_right hτ hs.le
      · show |2 * (i : ℝ) + 1 + _ - (2 * i + 1)| = _ - _ * spread (3 - v ^ 2 - 1 / 2)
        have h2 := (hB _ (show 0 < 5 / 2 - v ^ 2 by linarith)).le
        rw [e2, add_sub_cancel_left]
        obtain h3 | h3 := le_total 0 v
        · rw [arch_of_one_le (by nlinarith), abs_of_nonneg h2]
        · rw [← neg_neg v, arch_neg, arch_of_one_le (by nlinarith), neg_neg, abs_neg,
            abs_of_nonneg h2]

/-- The strip is the part of the loop outside the feet. -/
theorem image_capStrip {R : Region} {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (h : R.IsHoop (standardFoot i (1 / 2)) (17 / 2)
      (fun t => cableRay 1 ((offset (n + 1) n, ε * widthClamp 1 t), 0))
      (capStrip i (offset (n + 1) n) ε)) :
    capStrip i (offset (n + 1) n) ε ''
      {p | -1 < 17 / 2 * p.1 ∧ -1 < 17 / 2 * (1 - p.1) ∧ |p.2| ≤ 1} =
      (R.outside : Set Space) ∩ capLoop i n ε := by
  have hw : ∀ {t : ℝ}, |t| ≤ 1 → widthClamp 1 t = t := fun ht =>
    widthClamp_of_abs_le one_pos (by linarith)
  ext p
  constructor
  · rintro ⟨⟨s, t⟩, ⟨hs, hs', ht⟩, rfl⟩
    refine ⟨h.mem_outside hs hs' t, mem_capLoop_iff.2 ⟨_, sq_invFun_bend_lt _ hs hs', ?_, rfl⟩⟩
    show |ε * widthClamp 1 t| ≤ ε
    rw [hw ht, abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le ht
  · rintro ⟨hp, hp'⟩
    obtain ⟨⟨v, τ⟩, hv, hτ, rfl⟩ := mem_capLoop_iff.1 hp'
    have ht : |τ / ε| ≤ 1 := by
      rwa [abs_div, abs_of_pos hε, div_le_one hε]
    obtain ⟨s, hs⟩ := exists_along_eq (offset (n + 1) n, τ) (abs_bend_lt_iff.2 hv)
    have e : capStrip i (offset (n + 1) n) ε (s, τ / ε) = capPoint i (offset (n + 1) n) (v, τ) := by
      rw [capStrip]
      simp only [hw ht, mul_div_cancel₀ _ hε.ne', hs, isIncrDiffeo_bend.invFun_apply]
    have key : ∀ (b : Bool) (r : ℝ), (if b then 1 - r else r) = s → -1 < 17 / 2 * r :=
      fun b r hr => by
        by_contra hle
        have hle := not_lt.1 hle
        have h1 := capStrip_side i (offset (n + 1) n) ε b (show 17 / 2 * r ≤ 9 / 4 by linarith)
          (τ / ε)
        rw [hr, e] at h1
        refine hp.2 (mem_biUnion h.mem_feet (mem_iUnion.2 ⟨b, _, ?_, h1.symm⟩))
        rw [mem_closedBall_zero_iff, norm_cableRay_of_le (by norm_num) (by linarith)]
        exact (Real.rpow_le_rpow_of_exponent_le one_le_two hle).trans_eq (by
          rw [Real.rpow_neg_one, one_div])
    exact ⟨(s, τ / ε), ⟨key false s (by simp), key true (1 - s) (by simp), ht⟩, e⟩

/-- **The loop through the last standing handle** is a strip from one foot to the other. -/
theorem isHoop_capStrip_last {s t m n : ℕ} {W : Handlebody s t} (hh : 13 / 4 < W.height)
    (hV : W.handles = {φ | ∃ i < m + 1, φ = standardFoot (s + i) (1 / 2)}) {ε : ℝ} (hε : 0 < ε) :
    W.region.IsHoop (standardFoot (s + m) (1 / 2)) (17 / 2)
      (fun t => cableRay 1 ((offset (n + 1) n, ε * widthClamp 1 t), 0))
      (capStrip (s + m) (offset (n + 1) n) ε) := by
  refine isHoop_capStrip (abs_offset_lt n.lt_succ_self) hε (Or.inl (Or.inr ?_))
    fun p h0 h1 h2 => ⟨⟨show 0 < p 2 by linarith, show p 2 < W.height by linarith⟩,
      fun ψ hψ b v hv e => ?_⟩
  · rw [hV]
    exact ⟨m, m.lt_succ_self, rfl⟩
  have hv0 := abs_le.1 (abs_apply_le hv 0)
  have hv2 := abs_le.1 (abs_apply_le hv 2)
  have key : ∀ k z, ψ = standardFoot k z → k = s + m := fun k z hk => by
    subst hk
    have h3 : |(if b then -1 else 1) * v 0 / 8| ≤ 1 / 4 := by
      rw [abs_le]
      cases b <;> constructor <;> simp <;> linarith
    rw [← e, standardFoot_apply_zero] at h0
    rw [abs_le] at h3
    rw [abs_lt] at h0
    have h4 : 2 * (s + m) < 2 * k + b.toNat + 1 := by
      have : (2 * (s + m : ℕ) : ℝ) < (2 * k + b.toNat : ℕ) + 1 := by linarith
      exact_mod_cast this
    have h5 : 2 * k + b.toNat < 2 * (s + m) + 2 := by
      have : ((2 * k + b.toNat : ℕ) : ℝ) < 2 * (s + m : ℕ) + 2 := by linarith
      exact_mod_cast this
    cases b <;> simp at h4 h5 <;> omega
  obtain (⟨k, hk, rfl⟩ | hψ) | ⟨k, hk, rfl⟩ := hψ
  · have := key k 0 rfl
    omega
  · rw [hV] at hψ
    obtain ⟨k, hk, rfl⟩ := hψ
    rw [key _ _ rfl]
  · rw [← e, standardFoot_apply_two] at h2
    linarith

end FurtherNotions.KirbyErase

end
