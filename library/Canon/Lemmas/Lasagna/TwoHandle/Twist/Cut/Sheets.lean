/-
The sheets of the cut are sheets.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Chart
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Steps

/-!
# Regularity of the sheets of the cut

A neck put into a sheet which is `x³ - x` where `bump > 5/8` has regular zeros, and so do the born
band and the finger.

## Main results

* `Lasagna.TwistModel.fderiv_sheetOver_ne_zero`: regularity.
* `Lasagna.TwistModel.deriv_bornTerm_pos`: the band turns back only once.
* `Lasagna.TwistModel.isSheet_bornFn`, `isSheet_fingerFn`, `isSheet_bornTube`,
  `isSheet_fingerTube`.
-/

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet BornSphere

/-! ### The band -/

theorem contDiff_bornGrowth : ContDiff ℝ ∞ bornGrowth :=
  contDiff_id.mul (contDiff_const.add (contDiff_const.mul contDiff_rise))

theorem bornGrowth_of_ge {ρ : ℝ} (h : 18 / 25 ≤ ρ) : bornGrowth ρ = 31 / 24 * ρ := by
  rw [bornGrowth, rise_eq_one (by norm_num) (by linarith)]
  ring

theorem bornGrowth_le {ρ : ℝ} (h : 0 ≤ ρ) : bornGrowth ρ ≤ 31 / 24 * ρ := by
  have := (rise_mem_Icc (a := 3 / 5) (w := 3 / 25) (u := ρ)).2
  rw [bornGrowth]
  nlinarith

theorem bornGrowth_of_le {ρ : ℝ} (h : ρ ≤ 3 / 5) : bornGrowth ρ = ρ := by
  rw [bornGrowth, rise_eq_zero (by norm_num) h]
  ring

theorem contDiff_bornLag : ContDiff ℝ ∞ bornLag :=
  contDiff_bornBend.comp (contDiff_const.mul (contDiff_const.sub
    (contDiff_bornGrowth.comp (contDiff_const.sub contDiff_root))))

theorem bornLag_nonneg (u : ℝ) : 0 ≤ bornLag u := bornBend_nonneg _

theorem contDiff_bornTerm : ContDiff ℝ ∞ bornTerm :=
  (contDiff_bornLag.div (contDiff_const.mul (contDiff_const.add contDiff_bornLag))
    fun u => by have := bornLag_nonneg u; positivity).add (contDiff_const.mul contDiff_rise)

theorem bornTerm_nonneg (u : ℝ) : 0 ≤ bornTerm u := by
  have := bornLag_nonneg u
  have := (rise_mem_Icc (a := 49 / 25) (w := 2 / 25) (u := u)).1
  unfold bornTerm
  positivity

theorem bornTerm_le (u : ℝ) : bornTerm u ≤ 5 / 2 := by
  have h0 := bornLag_nonneg u
  have h1 : bornLag u / (2 * (1 + bornLag u)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have := (rise_mem_Icc (a := 49 / 25) (w := 2 / 25) (u := u)).2
  unfold bornTerm
  linarith

theorem bornTerm_eq_zero {u : ℝ} (h : u ≤ 25 / 16) : bornTerm u = 0 := by
  have hρ : 3 / 4 ≤ 2 - root u := by
    rcases le_or_gt (1 / 2) u with hu | hu
    · rw [root_of_le hu]
      have : Real.sqrt u ≤ 5 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
      linarith
    · have : root u ≤ 1 := by
        rw [root]
        refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
        unfold clamp
        nlinarith [Real.smoothTransition.nonneg (4 * u - 1)]
      linarith
  rw [bornTerm, bornLag, bornBend_eq_zero (by rw [bornGrowth_of_ge (by linarith)]; linarith),
    rise_eq_zero (by norm_num) (by linarith)]
  ring

theorem two_le_bornTerm {u : ℝ} (h : 51 / 25 ≤ u) : 2 ≤ bornTerm u := by
  have := bornLag_nonneg u
  rw [bornTerm, rise_eq_one (by norm_num) (by linarith)]
  have : 0 ≤ bornLag u / (2 * (1 + bornLag u)) := by positivity
  linarith

/-- Beyond `25/16` the term of the band increases strictly. -/
theorem deriv_bornTerm_pos {u : ℝ} (h1 : 25 / 16 < u) (h2 : u < 4) : 0 < deriv bornTerm u := by
  have hroot : HasDerivAt root (1 / (2 * Real.sqrt u)) u :=
    (Real.hasDerivAt_sqrt (by linarith)).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds (show (1 / 2 : ℝ) < u by linarith))
        fun v hv => root_of_le (le_of_lt hv))
  have hs1 : 5 / 4 < Real.sqrt u := Real.lt_sqrt_of_sq_lt (by linarith)
  have hs2 : Real.sqrt u < 2 := (Real.sqrt_lt' two_pos).2 (by linarith)
  set ρ := 2 - root u with hρ
  have hρ0 : 0 < ρ ∧ ρ < 3 / 4 := by
    rw [hρ, root_of_le (by linarith)]
    constructor <;> linarith
  have hr := (contDiff_rise (a := 3 / 5) (w := 3 / 25)).differentiable (by simp) ρ |>.hasDerivAt
  have hg : HasDerivAt bornGrowth
      (1 * (1 + 7 / 24 * rise (3 / 5) (3 / 25) ρ) +
        ρ * (7 / 24 * deriv (rise (3 / 5) (3 / 25)) ρ)) ρ :=
    (hasDerivAt_id ρ).mul ((hr.const_mul _).const_add 1)
  have hgpos : 0 < 1 * (1 + 7 / 24 * rise (3 / 5) (3 / 25) ρ) +
      ρ * (7 / 24 * deriv (rise (3 / 5) (3 / 25)) ρ) := by
    have := (rise_mem_Icc (a := 3 / 5) (w := 3 / 25) (u := ρ)).1
    have := mul_nonneg hρ0.1.le (deriv_rise_nonneg (a := 3 / 5) (u := ρ)
      (by norm_num : (0 : ℝ) < 3 / 25))
    linarith
  have ha : 1 / 8 < 4 * (1 - bornGrowth ρ) := by
    have := bornGrowth_le hρ0.1.le
    linarith [hρ0.2]
  have hb := (contDiff_bornBend.differentiable (by simp) (4 * (1 - bornGrowth ρ))).hasDerivAt
  have hgr : HasDerivAt (fun v => bornGrowth (2 - root v)) _ u :=
    hg.comp_of_eq u (hroot.const_sub 2) hρ
  have hin : HasDerivAt (fun v => 4 * (1 - bornGrowth (2 - root v))) _ u :=
    (hgr.const_sub 1).const_mul 4
  have hl : HasDerivAt bornLag _ u := hb.comp u hin
  have hl0 := bornLag_nonneg u
  have ht : HasDerivAt bornTerm _ u := (hl.div ((hl.const_add 1).const_mul 2) (by linarith)).add
    (((contDiff_rise (a := 49 / 25) (w := 2 / 25)).differentiable
      (by simp) u).hasDerivAt.const_mul 2)
  rw [ht.deriv]
  refine add_pos_of_pos_of_nonneg (div_pos ?_ (by positivity))
    (mul_nonneg two_pos.le (deriv_rise_nonneg (by norm_num)))
  have hbpos := deriv_bornBend_pos ha
  have hsq : 0 < 1 / (2 * Real.sqrt u) := by positivity
  have := mul_pos hbpos (mul_pos hgpos hsq)
  nlinarith

/-! ### The bases -/

theorem fingerTerm_mem_Icc (w : ℂ) : fingerTerm w ∈ Icc (0 : ℝ) 1 := fall_mem_Icc

theorem contDiff_fingerTerm : ContDiff ℝ ∞ fingerTerm := contDiff_fall.comp contDiff_bump

theorem contDiff_fingerFn : ContDiff ℝ ∞ fingerFn :=
  (contDiff_snd.add contDiff_const).mul
    ((contDiff_snd.mul (contDiff_snd.sub contDiff_const)).add
      (contDiff_fingerTerm.comp contDiff_fst))

theorem contDiff_bornFn : ContDiff ℝ ∞ bornFn := by
  have hu : ContDiff ℝ ∞ fun q : Slice => ‖q.1‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_fst
  have hη : ContDiff ℝ ∞ fun q : Slice => rise (43 / 20) (7 / 100) (‖q.1‖ ^ 2) :=
    contDiff_rise.comp hu
  have hr : ContDiff ℝ ∞ fun q : Slice => bornTerm (‖q.1‖ ^ 2) := contDiff_bornTerm.comp hu
  exact ((contDiff_const.sub hη).mul (((contDiff_snd.pow 3).sub
    ((contDiff_const.sub hr).mul contDiff_snd)).add hr)).add
      (hη.mul (((contDiff_snd.add contDiff_const).pow 3).add (contDiff_snd.add contDiff_const)))

theorem bornFn_of_le {q : Slice} (h : ‖q.1‖ ^ 2 ≤ 43 / 20) :
    bornFn q = (q.2 + 1) * (q.2 * (q.2 - 1) + bornTerm (‖q.1‖ ^ 2)) := by
  rw [bornFn, rise_eq_zero (by norm_num) h]
  ring

theorem bornFn_of_low {q : Slice} (h : ‖q.1‖ ^ 2 ≤ 25 / 16) : bornFn q = q.2 ^ 3 - q.2 := by
  rw [bornFn_of_le (by linarith), bornTerm_eq_zero h]
  ring

theorem fingerFn_of_high {q : Slice} (h : 5 / 8 ≤ bump q.1) : fingerFn q = q.2 ^ 3 - q.2 := by
  rw [fingerFn, fingerTerm, fall_eq_zero (by norm_num) h]
  ring

theorem norm_sq_le_of_bump {w : ℂ} (h : 5 / 8 ≤ bump w) : ‖w‖ ^ 2 ≤ 25 / 16 := by
  have := (mem_band_of_bump_ne_zero (show bump w ≠ 0 by linarith)).2
  linarith

/-- Right of `3` a base is positive, left of `-3` negative. -/
theorem bornFn_sign {q : Slice} :
    (3 < q.2 → 0 < bornFn q) ∧ (q.2 < -3 → bornFn q < 0) := by
  obtain ⟨e0, e1⟩ := rise_mem_Icc (a := 43 / 20) (w := 7 / 100) (u := ‖q.1‖ ^ 2)
  have r0 := bornTerm_nonneg (‖q.1‖ ^ 2)
  have r1 := bornTerm_le (‖q.1‖ ^ 2)
  constructor <;> intro h <;> unfold bornFn
  · have a : 0 < q.2 ^ 3 - (1 - bornTerm (‖q.1‖ ^ 2)) * q.2 + bornTerm (‖q.1‖ ^ 2) := by
      nlinarith [mul_pos (show 0 < q.2 by linarith) (show 0 < q.2 ^ 2 - 1 by nlinarith)]
    have b : 0 < (q.2 + 1) ^ 3 + (q.2 + 1) := by positivity
    rcases eq_or_lt_of_le e0 with e | e
    · rw [← e]; linarith
    · nlinarith [mul_pos e b, mul_nonneg (sub_nonneg.2 e1) a.le]
  · have a : q.2 ^ 3 - (1 - bornTerm (‖q.1‖ ^ 2)) * q.2 + bornTerm (‖q.1‖ ^ 2) < 0 := by
      nlinarith [mul_pos (show 0 < -q.2 by linarith) (show 0 < q.2 ^ 2 - 1 by nlinarith)]
    have b : (q.2 + 1) ^ 3 + (q.2 + 1) < 0 := by
      nlinarith [mul_pos (show 0 < -(q.2 + 1) by linarith)
        (show 0 < (q.2 + 1) ^ 2 + 1 by positivity)]
    rcases eq_or_lt_of_le e0 with e | e
    · rw [← e]; linarith
    · nlinarith [mul_neg_of_pos_of_neg e b,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 e1) a.le]

theorem fingerFn_sign {q : Slice} :
    (3 < q.2 → 0 < fingerFn q) ∧ (q.2 < -3 → fingerFn q < 0) := by
  obtain ⟨a, b⟩ := fingerTerm_mem_Icc q.1
  constructor <;> intro h <;> unfold fingerFn
  · exact mul_pos (by linarith) (by nlinarith)
  · exact mul_neg_of_neg_of_pos (by linarith) (by nlinarith)

/-- The zeros of the born band and strand are regular. -/
theorem fderiv_bornFn_ne_zero {q : Slice} (hu : ‖q.1‖ ^ 2 < 4) (h0 : bornFn q = 0) :
    fderiv ℝ bornFn q ≠ 0 := by
  intro hzero
  set u := ‖q.1‖ ^ 2 with hu'
  set e := rise (43 / 20) (7 / 100) u with he
  set r := bornTerm u with hr
  have hl : HasDerivAt (fun x : ℝ => bornFn (q.1, x))
      ((1 - e) * (3 * q.2 ^ 2 - (1 - r)) + e * (3 * (q.2 + 1) ^ 2 + 1)) q.2 := by
    have h := (((((hasDerivAt_pow 3 q.2)).sub ((hasDerivAt_id q.2).const_mul (1 - r))).add_const
      r).const_mul (1 - e)).add (((((hasDerivAt_id q.2).add_const 1).pow 3).add
        ((hasDerivAt_id q.2).add_const 1)).const_mul e)
    exact h.congr_deriv (by simp)
  have hx : (1 - e) * (3 * q.2 ^ 2 - (1 - r)) + e * (3 * (q.2 + 1) ^ 2 + 1) = 0 := by
    refine hl.unique ?_
    have h := (contDiff_bornFn.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)) rfl
    exact h.congr_deriv (by rw [hzero]; rfl)
  rcases lt_or_ge u (51 / 25) with hlow | hhigh
  · have he0 : e = 0 := rise_eq_zero (by norm_num) (by linarith)
    rw [he0] at hx
    rw [bornFn_of_le (by linarith), ← hr] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · rw [show q.2 = -1 by linarith] at hx
      linarith [bornTerm_nonneg u]
    · have hx2 : q.2 = 1 / 2 := by
        rcases mul_eq_zero.1 (show (q.2 + 1) * (2 * q.2 - 1) = 0 by linear_combination hx - h)
          with e | e
        · rw [show q.2 = -1 by linarith] at h
          linarith [bornTerm_nonneg u]
        · linarith
      have hr4 : r = 1 / 4 := by rw [hx2] at h; linarith
      have hu1 : 25 / 16 < u := by
        by_contra hc
        rw [hr, bornTerm_eq_zero (not_lt.1 hc)] at hr4
        norm_num at hr4
      have hn : HasDerivAt (fun t : ℝ => ‖(1 + t) • q.1‖ ^ 2) (2 * u) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * ‖q.1‖ ^ 2) (2 * u) 0 := by
          refine ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const _).congr_deriv ?_
          simp [hu']
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by
          simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs])
      have hd := (((contDiff_bornTerm.differentiable (by simp) u).hasDerivAt.comp_of_eq (0 : ℝ) hn
        (by simp [hu'])).const_add (q.2 * (q.2 - 1))).const_mul (q.2 + 1)
      have hrad : HasDerivAt (fun t : ℝ => bornFn ((1 + t) • q.1, q.2))
          ((q.2 + 1) * (deriv bornTerm u * (2 * u))) 0 := by
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [hn.continuousAt.preimage_mem_nhds (Iio_mem_nhds
          (show ‖(1 + (0 : ℝ)) • q.1‖ ^ 2 < 43 / 20 by simp [← hu']; linarith))] with t ht
        exact bornFn_of_le (q := ((1 + t) • q.1, q.2)) (le_of_lt ht)
      have hz : (q.2 + 1) * (deriv bornTerm u * (2 * u)) = 0 := by
        refine hrad.unique ?_
        have hline : HasDerivAt (fun t : ℝ => (((1 + t) • q.1, q.2) : Slice))
            (((1 : ℝ) • q.1, (0 : ℝ)) : Slice) 0 :=
          (((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const q.1).prodMk (hasDerivAt_const _ _)
        have h := (contDiff_bornFn.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq
          (0 : ℝ) hline (by simp)
        exact h.congr_deriv (by rw [hzero]; rfl)
      have := mul_pos (deriv_bornTerm_pos hu1 hu) (show 0 < 2 * u by linarith)
      rw [hx2] at hz
      linarith
  · have h2 := two_le_bornTerm hhigh
    obtain ⟨e0, e1⟩ := rise_mem_Icc (a := 43 / 20) (w := 7 / 100) (u := u)
    rw [← he] at e0 e1
    have a : 0 < 3 * q.2 ^ 2 - (1 - r) := by nlinarith [sq_nonneg q.2]
    rcases eq_or_lt_of_le e0 with h | h
    · rw [← h] at hx; linarith
    · nlinarith [mul_pos h (show 0 < 3 * (q.2 + 1) ^ 2 + 1 by positivity),
        mul_nonneg (sub_nonneg.2 e1) a.le]

/-- The zeros of the finger are regular. -/
theorem fderiv_fingerFn_ne_zero {q : Slice} (h0 : fingerFn q = 0) :
    fderiv ℝ fingerFn q ≠ 0 := by
  intro hzero
  set r := fingerTerm q.1 with hr
  have hd := (contDiff_fingerTerm.differentiable (by simp) q.1).hasFDerivAt
  have hF : HasFDerivAt fingerFn _ q :=
    (hasFDerivAt_snd.add_const 1).mul ((hasFDerivAt_snd.mul (hasFDerivAt_snd.sub_const 1)).add
      (hd.comp q hasFDerivAt_fst))
  have hval : ∀ v : Slice, (q.2 + 1) * ((2 * q.2 - 1) * v.2 + fderiv ℝ fingerTerm q.1 v.1) +
      (q.2 * (q.2 - 1) + r) * v.2 = 0 := fun v => by
    have h := DFunLike.congr_fun (hF.fderiv.symm.trans hzero) v
    simp [← hr] at h
    linear_combination h
  have hx := hval (0, 1)
  simp at hx
  obtain ⟨r0, r1⟩ := fingerTerm_mem_Icc q.1
  rcases mul_eq_zero.1 h0 with h | h
  · rw [show q.2 = -1 by linarith] at hx
    norm_num at hx
    linarith
  · rw [← hr] at h
    have hx2 : q.2 = 1 / 2 := by
      rcases mul_eq_zero.1 (show (q.2 + 1) * (2 * q.2 - 1) = 0 by linear_combination hx - h)
        with e | e
      · rw [show q.2 = -1 by linarith] at h; linarith
      · linarith
    have hr4 : r = 1 / 4 := by rw [hx2] at h; linarith
    have hb1 : 3 / 5 < bump q.1 := by
      by_contra hc
      rw [hr, fingerTerm, fall_eq_one (by norm_num) (by linarith)] at hr4
      norm_num at hr4
    have hb2 : bump q.1 < 5 / 8 := by
      by_contra hc
      rw [hr, fingerTerm, fall_eq_zero (by norm_num) (by linarith)] at hr4
      norm_num at hr4
    refine fderiv_bump_ne_zero (show bump q.1 ≠ 0 by linarith) (by linarith) ?_
    refine ContinuousLinearMap.ext fun v => ?_
    have hv := hval (v, 0)
    rw [hx2, show fingerTerm = fall (5 / 8) (1 / 40) ∘ bump from rfl,
      (((contDiff_fall (b := 5 / 8) (w := 1 / 40)).differentiable (by simp)
        _).hasDerivAt.comp_hasFDerivAt q.1
          (contDiff_bump.differentiable (by simp) q.1).hasFDerivAt).fderiv] at hv
    simp at hv
    norm_num at hv
    have hn := deriv_fall_neg (b := 5 / 8) (w := 1 / 40) (u := bump q.1) (by norm_num) (by linarith)
      hb2
    norm_num at hn
    exact hv.resolve_left hn.ne

/-! ### The neck put in -/

theorem cutWeight_mem_Icc (w : ℂ) : cutWeight w ∈ Icc (0 : ℝ) 1 := rise_mem_Icc

theorem cutWeight_eq_one {w : ℂ} (h : 3 / 4 ≤ bump w) : cutWeight w = 1 :=
  rise_eq_one (by norm_num) (by linarith)

theorem cutWeight_eq_zero {w : ℂ} (h : bump w ≤ 5 / 8) : cutWeight w = 0 :=
  rise_eq_zero (by norm_num) h

theorem contDiff_cutWeight : ContDiff ℝ ∞ cutWeight := contDiff_rise.comp contDiff_bump

theorem contDiff_sheetOver {B : Slice → ℝ} (hB : ContDiff ℝ ∞ B) {R : ℝ → ℝ}
    (hR : ContDiff ℝ ∞ R) (τ : ℝ) : ContDiff ℝ ∞ (sheetOver B R τ) :=
  hB.add ((contDiff_cutWeight.comp contDiff_fst).mul (((contDiff_snd.sub contDiff_const).mul
    (((hR.comp ((contDiff_const.mul contDiff_snd).add contDiff_const)).sub contDiff_const).add
      (contDiff_const.mul (contDiff_neckBump.comp contDiff_fst)))).sub hB))

theorem sheetOver_of_le {B : Slice → ℝ} {R : ℝ → ℝ} {τ : ℝ} {q : Slice} (h : bump q.1 ≤ 5 / 8) :
    sheetOver B R τ q = B q := by rw [sheetOver, cutWeight_eq_zero h]; ring

theorem sheetOver_of_ge {B : Slice → ℝ} {R : ℝ → ℝ} {τ : ℝ} {q : Slice} (h : 3 / 4 ≤ bump q.1) :
    sheetOver B R τ q = (q.2 - 1) * (R (3 * q.2 + 3 / 2) - 1 + τ * neckBump q.1) := by
  rw [sheetOver, cutWeight_eq_one h]; ring

variable {B : Slice → ℝ} (hB : ContDiff ℝ ∞ B)
  (hBeq : ∀ q : Slice, 5 / 8 < bump q.1 → B q = q.2 ^ 3 - q.2) {R : ℝ → ℝ} (hR : IsNeckProfile R)
  {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {q : Slice}

include hR hτ

theorem abs_le_of_sheetOver_eq_zero (hpos : 3 < q.2 → 0 < B q) (hneg : q.2 < -3 → B q < 0)
    (h0 : sheetOver B R τ q = 0) : |q.2| ≤ 3 := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨k0, k1⟩ := cutWeight_mem_Icc q.1
  obtain ⟨f0, -⟩ := neckBump_mem_Icc q.1
  have e : (1 - cutWeight q.1) * B q + cutWeight q.1 *
      ((q.2 - 1) * (R (3 * q.2 + 3 / 2) - 1 + τ * neckBump q.1)) = 0 := by
    rw [sheetOver] at h0; linear_combination h0
  have hR1 : 1 < R (3 * q.2 + 3 / 2) := by
    refine hR.one_lt ?_
    rcases abs_cases q.2 with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rw [ha] at hc
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  have hS : 0 < R (3 * q.2 + 3 / 2) - 1 + τ * neckBump q.1 := by
    have := mul_nonneg hτ.1 f0; linarith
  rcases abs_cases q.2 with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rw [ha] at hc
  · rcases eq_or_lt_of_le k0 with h | h
    · rw [← h] at e; linarith [hpos hc]
    · nlinarith [mul_pos h (mul_pos (show 0 < q.2 - 1 by linarith) hS),
        mul_nonneg (sub_nonneg.2 k1) (hpos hc).le]
  · rcases eq_or_lt_of_le k0 with h | h
    · rw [← h] at e; linarith [hneg (by linarith)]
    · nlinarith [mul_neg_of_pos_of_neg h (mul_neg_of_neg_of_pos
        (show q.2 - 1 < 0 by linarith) hS),
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 k1) (hneg (by linarith)).le]

include hB

/-- **Regularity with a neck of any weight and bump put in**: where the bump is positive the
weight is one, and the bump has no other critical value. -/
theorem fderiv_weighted_ne_zero {k f : ℂ → ℝ} (hk : ContDiff ℝ ∞ k) (hf : ContDiff ℝ ∞ f)
    (hk01 : ∀ w, k w ∈ Icc (0 : ℝ) 1) (hf01 : ∀ w, f w ∈ Icc (0 : ℝ) 1)
    (hkf : ∀ w, f w ≠ 0 → k w = 1) (hfd : ∀ w, f w ≠ 0 → f w ≠ 1 → fderiv ℝ f w ≠ 0)
    (hBk : k q.1 ≠ 0 → B =ᶠ[𝓝 q] fun y => y.2 ^ 3 - y.2)
    (hcrit : ∀ X, R X = 1 - τ → deriv R X ≠ 0) (hBreg : B q = 0 → fderiv ℝ B q ≠ 0)
    (h0 : B q + k q.1 * ((q.2 - 1) * (R (3 * q.2 + 3 / 2) - 1 + τ * f q.1) - B q) = 0) :
    fderiv ℝ (fun y : Slice => B y + k y.1 *
      ((y.2 - 1) * (R (3 * y.2 + 3 / 2) - 1 + τ * f y.1) - B y)) q ≠ 0 := by
  obtain ⟨hb0, hb1⟩ := hk01 q.1
  obtain ⟨hf0, hf1⟩ := hf01 q.1
  set X := 3 * q.2 + 3 / 2 with hX
  have hx : HasFDerivAt (fun y : Slice => y.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) q := hasFDerivAt_snd
  have hfd' := ((hf.differentiable (by simp) q.1).hasFDerivAt).comp q hasFDerivAt_fst
  have hcd := ((hk.differentiable (by simp) q.1).hasFDerivAt).comp q hasFDerivAt_fst
  have hRd : HasDerivAt R (deriv R X) X := (hR.contDiff.differentiable (by simp) X).hasDerivAt
  have hK := (hx.sub_const 1).mul (((hRd.comp_hasFDerivAt q
    ((hx.const_mul 3).add_const (3 / 2))).sub_const 1).add (hfd'.const_mul τ))
  have hG : HasFDerivAt (fun y : Slice => B y + k y.1 *
      ((y.2 - 1) * (R (3 * y.2 + 3 / 2) - 1 + τ * f y.1) - B y)) _ q :=
    ((hB.differentiable (by simp) q).hasFDerivAt).add
      (hcd.mul (hK.sub ((hB.differentiable (by simp) q).hasFDerivAt)))
  rw [hG.fderiv]
  intro hzero
  by_cases hk0 : k q.1 = 0
  · have hd0 : fderiv ℝ k q.1 = 0 := (show IsLocalMin k q.1 from
      Eventually.of_forall fun v => by rw [hk0]; exact (hk01 v).1).fderiv_eq_zero
    refine hBreg (by simpa [hk0] using h0) (ContinuousLinearMap.ext fun v => ?_)
    have h := DFunLike.congr_fun hzero v
    simpa [hk0, hd0] using h
  have hB0 : B q = q.2 ^ 3 - q.2 := (hBk hk0).self_of_nhds
  have hB' : fderiv ℝ B q = (3 * q.2 ^ 2 - 1) • ContinuousLinearMap.snd ℝ ℂ ℝ := by
    rw [(hBk hk0).fderiv_eq]
    refine ((hx.pow 3).sub hx).fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
    simp
    ring
  have hval : ∀ v : Slice, (3 * q.2 ^ 2 - 1) * v.2 + fderiv ℝ k q.1 v.1 *
        ((q.2 - 1) * (R X - 1 + τ * f q.1) - (q.2 ^ 3 - q.2)) +
      k q.1 * ((R X - 1 + τ * f q.1) * v.2 +
        (q.2 - 1) * (deriv R X * (3 * v.2) + τ * fderiv ℝ f q.1 v.1) -
          (3 * q.2 ^ 2 - 1) * v.2) = 0 := fun v => by
    have h := DFunLike.congr_fun hzero v
    simp [hB', hB0, ← hX] at h
    linear_combination h
  have hvx := hval (0, 1)
  simp at hvx
  rw [hB0] at h0
  rcases le_or_gt 1 q.2 with hx1 | hx1
  · exact hR.right_ne_zero hx1 hb0 hb1 (mul_nonneg hτ.1 hf0) hvx
  by_cases hfz : f q.1 = 0
  · rw [hfz] at h0 hvx
    exact hR.flat_ne_zero hx1 hb0 hb1 (by linear_combination h0) (by linear_combination hvx)
  have hk1 : k q.1 = 1 := hkf _ hfz
  rw [hk1] at h0 hvx
  have hz : R X - 1 + τ * f q.1 = 0 := by
    have : (q.2 - 1) * (R X - 1 + τ * f q.1) = 0 := by linear_combination h0
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have hR' : deriv R X = 0 := by
    have : (q.2 - 1) * (deriv R X * 3) = 0 := by linear_combination hvx - hz
    simpa [show q.2 - 1 ≠ 0 by linarith] using this
  by_cases hf2 : f q.1 = 1
  · rw [hf2] at hz
    exact hcrit X (by linarith) hR'
  · have hd0 : fderiv ℝ k q.1 = 0 := (show IsLocalMax k q.1 from
      Eventually.of_forall fun v => by rw [hk1]; exact (hk01 v).2).fderiv_eq_zero
    refine hfd _ hfz hf2 (ContinuousLinearMap.ext fun v => ?_)
    have h := hval (v, 0)
    simp [hd0, hk1, show q.2 - 1 ≠ 0 by linarith] at h
    rcases h with h | h
    · rw [h] at hz
      exact absurd hR' (hcrit X (by linarith))
    · simpa using h

include hBeq

/-- **Regularity with the neck put in.** -/
theorem fderiv_sheetOver_ne_zero (hcrit : ∀ X, R X = 1 - τ → deriv R X ≠ 0)
    (hBreg : B q = 0 → fderiv ℝ B q ≠ 0) (h0 : sheetOver B R τ q = 0) :
    fderiv ℝ (sheetOver B R τ) q ≠ 0 :=
  fderiv_weighted_ne_zero hB hR hτ contDiff_cutWeight contDiff_neckBump cutWeight_mem_Icc
    neckBump_mem_Icc
    (fun w h => cutWeight_eq_one (by
      by_contra hc
      exact h (neckBump_eq_zero (by linarith [not_le.1 hc]))))
    (fun w h1 h2 => fderiv_neckBump_ne_zero h1 h2)
    (fun h => eventually_of_mem
      ((contDiff_bump.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show 5 / 8 < bump q.1 by
          by_contra hc
          exact h (cutWeight_eq_zero (not_lt.1 hc))))) fun y hy => hBeq y hy)
    hcrit hBreg h0

omit hR hτ hB hBeq

/-- The straight ends of the sheets. -/
theorem isSheet_of_ends {G : Slice → ℝ} (hG : ContDiff ℝ ∞ G)
    (hreg : ∀ q : Slice, ‖q.1‖ ^ 2 < 4 → G q = 0 → fderiv ℝ G q ≠ 0)
    (hb : ∀ q, G q = 0 → |q.2| ≤ 3) (hbig : ∀ q : Slice, 4 ≤ ‖q.1‖ ^ 2 → G q = 0 →
      fderiv ℝ G q ≠ 0)
    (hlow : ∀ q : Slice, ‖q.1‖ ^ 2 = 1 → ∃ f : ℝ → ℝ, Differentiable ℝ f ∧
      G =ᶠ[𝓝 q] fun y => f y.2)
    (hhigh : ∀ q : Slice, ‖q.1‖ ^ 2 = 9 / 4 → ∃ f : ℝ → ℝ, Differentiable ℝ f ∧
      G =ᶠ[𝓝 q] fun y => f y.2) : IsSheet G where
  contDiff := hG
  regular q h := (lt_or_ge (‖q.1‖ ^ 2) 4).elim (fun h' => hreg q h' h) fun h' => hbig q h' h
  bounded := ⟨3, fun q h => hb q h.1⟩
  transverse q _ hw := by
    refine ⟨(q.1, 0), ?_, fderiv_windowFun_radial_ne_zero hw⟩
    obtain ⟨f, hf, he⟩ := (norm_sq_eq_of_windowFun_eq_zero hw).elim (hlow q) (hhigh q)
    rw [fderiv_of_eventuallyEq_snd he (hf q.2).hasDerivAt, mul_zero]

/-- Far out the born base is straight. -/
theorem bornFn_eventuallyEq_high {q : Slice} (h : 111 / 50 < ‖q.1‖ ^ 2) :
    bornFn =ᶠ[𝓝 q] fun y => (y.2 + 1) ^ 3 + (y.2 + 1) := by
  filter_upwards [(continuous_fst.norm.pow 2).continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds h)] with y hy
  have hy' : 111 / 50 < ‖y.1‖ ^ 2 := hy
  rw [bornFn, rise_eq_one (by norm_num) (by linarith)]
  ring

theorem bornFn_eventuallyEq_low {q : Slice} (h : ‖q.1‖ ^ 2 < 25 / 16) :
    bornFn =ᶠ[𝓝 q] fun y => y.2 ^ 3 - y.2 := by
  filter_upwards [(continuous_fst.norm.pow 2).continuousAt.preimage_mem_nhds
    (Iio_mem_nhds h)] with y hy
  exact bornFn_of_low (le_of_lt hy)

theorem fingerFn_eventuallyEq_edge {q : Slice} (h : bump q.1 < 3 / 5) :
    fingerFn =ᶠ[𝓝 q] fun y => (y.2 + 1) * (y.2 * (y.2 - 1) + 1) := by
  filter_upwards [(contDiff_bump.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
    (Iio_mem_nhds h)] with y hy
  have hy' : bump y.1 < 3 / 5 := hy
  rw [fingerFn, fingerTerm, fall_eq_one (by norm_num) (by linarith)]

theorem bornFn_regular {q : Slice} (h0 : bornFn q = 0) : fderiv ℝ bornFn q ≠ 0 := by
  rcases lt_or_ge (‖q.1‖ ^ 2) 4 with h | h
  · exact fderiv_bornFn_ne_zero h h0
  · intro hz
    have h' := fderiv_of_eventuallyEq_snd (bornFn_eventuallyEq_high (q := q) (by linarith))
      (f := fun x => (x + 1) ^ 3 + (x + 1)) (f' := 3 * (q.2 + 1) ^ 2 + 1)
      (((((hasDerivAt_id q.2).add_const 1).pow 3).add
        ((hasDerivAt_id q.2).add_const 1)).congr_deriv (by simp)) ((0 : ℂ), (1 : ℝ))
    rw [hz] at h'
    simp at h'
    nlinarith [sq_nonneg (q.2 + 1)]

theorem hcrit_tube : ∀ X, tubeProfile X = 1 - 1 → deriv tubeProfile X ≠ 0 := fun X h =>
  absurd h (by linarith [tubeProfile_pos X])

theorem bump_eq_zero_of_edge {w : ℂ} (h : ‖w‖ ^ 2 = 1 ∨ ‖w‖ ^ 2 = 9 / 4) : bump w = 0 :=
  bump_eq_zero (h.imp (fun e => by rw [e]; norm_num) fun e => by rw [e]; norm_num)

theorem isSheet_bornFn : IsSheet bornFn :=
  isSheet_of_ends contDiff_bornFn (fun _ _ h => bornFn_regular h)
    (fun q h => abs_le.2 ⟨le_of_not_gt fun h' => (bornFn_sign.2 h').ne h,
      le_of_not_gt fun h' => (bornFn_sign.1 h').ne' h⟩)
    (fun _ _ h => bornFn_regular h)
    (fun q h => ⟨fun x => x ^ 3 - x, by fun_prop, bornFn_eventuallyEq_low (by rw [h]; norm_num)⟩)
    fun q h => ⟨fun x => (x + 1) ^ 3 + (x + 1), by fun_prop,
      bornFn_eventuallyEq_high (by rw [h]; norm_num)⟩

theorem isSheet_fingerFn : IsSheet fingerFn :=
  isSheet_of_ends contDiff_fingerFn (fun _ _ h => fderiv_fingerFn_ne_zero h)
    (fun q h => abs_le.2 ⟨le_of_not_gt fun h' => (fingerFn_sign.2 h').ne h,
      le_of_not_gt fun h' => (fingerFn_sign.1 h').ne' h⟩)
    (fun _ _ h => fderiv_fingerFn_ne_zero h)
    (fun q h => ⟨fun x => (x + 1) * (x * (x - 1) + 1), by fun_prop, fingerFn_eventuallyEq_edge
      (by rw [bump_eq_zero_of_edge (Or.inl h)]; norm_num)⟩)
    fun q h => ⟨fun x => (x + 1) * (x * (x - 1) + 1), by fun_prop, fingerFn_eventuallyEq_edge
      (by rw [bump_eq_zero_of_edge (Or.inr h)]; norm_num)⟩

theorem sheetOver_eventuallyEq {q : Slice} (h : bump q.1 = 0) (B : Slice → ℝ) (R : ℝ → ℝ)
    (τ : ℝ) : sheetOver B R τ =ᶠ[𝓝 q] B :=
  eventually_of_mem ((contDiff_bump.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
    (Iio_mem_nhds (show bump q.1 < 5 / 8 by rw [h]; norm_num))) fun _ hy =>
      sheetOver_of_le (le_of_lt hy)

theorem isSheet_bornTube : IsSheet bornTube := by
  have hR := isNeckProfile_tubeProfile
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hBeq : ∀ q : Slice, 5 / 8 < bump q.1 → bornFn q = q.2 ^ 3 - q.2 := fun q h =>
    bornFn_of_low (norm_sq_le_of_bump h.le)
  refine isSheet_of_ends (contDiff_sheetOver contDiff_bornFn hR.contDiff 1)
    (fun q _ h => fderiv_sheetOver_ne_zero contDiff_bornFn hBeq hR h1 hcrit_tube bornFn_regular h)
    (fun q h => abs_le_of_sheetOver_eq_zero hR h1 bornFn_sign.1 bornFn_sign.2 h)
    (fun q _ h => fderiv_sheetOver_ne_zero contDiff_bornFn hBeq hR h1 hcrit_tube bornFn_regular h)
    (fun q h => ⟨fun x => x ^ 3 - x, by fun_prop,
      (sheetOver_eventuallyEq (bump_eq_zero_of_edge (Or.inl h)) _ _ _).trans
        (bornFn_eventuallyEq_low (by rw [h]; norm_num))⟩)
    fun q h => ⟨fun x => (x + 1) ^ 3 + (x + 1), by fun_prop,
      (sheetOver_eventuallyEq (bump_eq_zero_of_edge (Or.inr h)) _ _ _).trans
        (bornFn_eventuallyEq_high (by rw [h]; norm_num))⟩

theorem isSheet_fingerTube : IsSheet fingerTube := by
  have hR := isNeckProfile_tubeProfile
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hBeq : ∀ q : Slice, 5 / 8 < bump q.1 → fingerFn q = q.2 ^ 3 - q.2 := fun q h =>
    fingerFn_of_high h.le
  refine isSheet_of_ends (contDiff_sheetOver contDiff_fingerFn hR.contDiff 1)
    (fun q _ h => fderiv_sheetOver_ne_zero contDiff_fingerFn hBeq hR h1 hcrit_tube
      fderiv_fingerFn_ne_zero h)
    (fun q h => abs_le_of_sheetOver_eq_zero hR h1 fingerFn_sign.1 fingerFn_sign.2 h)
    (fun q _ h => fderiv_sheetOver_ne_zero contDiff_fingerFn hBeq hR h1 hcrit_tube
      fderiv_fingerFn_ne_zero h)
    (fun q h => ⟨fun x => (x + 1) * (x * (x - 1) + 1), by fun_prop,
      (sheetOver_eventuallyEq (bump_eq_zero_of_edge (Or.inl h)) _ _ _).trans
        (fingerFn_eventuallyEq_edge (by rw [bump_eq_zero_of_edge (Or.inl h)]; norm_num))⟩)
    fun q h => ⟨fun x => (x + 1) * (x * (x - 1) + 1), by fun_prop,
      (sheetOver_eventuallyEq (bump_eq_zero_of_edge (Or.inr h)) _ _ _).trans
        (fingerFn_eventuallyEq_edge (by rw [bump_eq_zero_of_edge (Or.inr h)]; norm_num))⟩

end Lasagna.TwistModel

end
