/-
The sphere which an annulus born in the 0-handle makes with the two new core discs, as a level.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.LevelSurface
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The level of a born sphere

An annulus born at the relative radius `3/4` of the ball of radius `r`, straightened near the
sphere of that ball, makes with the two new discs a sphere.  In the coordinates `(w, s)`, `w` that
of a handle chart and `s` that of the arc, it is the zero set of
`bornBend (4 (1 - (2 - ‖w‖) / r)) - sin π s` over `0 ≤ s ≤ 1`.

## Main definitions and results

* `Lasagna.BornSphere.bornBend`: zero up to `1/8`, increasing, the identity from `1/2` on.
* `Lasagna.BornSphere.bornLevel r`: the equation; it is regular.
* `Lasagna.BornSphere.exists_bornSurface`: the sphere as a surface of the slice.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Lasagna.BornSphere

open LevelSheet

/-- Zero up to `1/8`, increasing afterwards, the identity from `1/2` on. -/
def bornBend (a : ℝ) : ℝ :=
  a * Real.smoothTransition ((8 * a - 1) / 3)

theorem contDiff_bornBend : ContDiff ℝ ∞ bornBend :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _))

theorem bornBend_eq_zero {a : ℝ} (h : a ≤ 1 / 8) : bornBend a = 0 := by
  rw [bornBend, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem bornBend_eq_self {a : ℝ} (h : 1 / 2 ≤ a) : bornBend a = a := by
  rw [bornBend, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem bornBend_pos {a : ℝ} (h : 1 / 8 < a) : 0 < bornBend a :=
  mul_pos (lt_of_le_of_lt (by norm_num) h) (Real.smoothTransition.pos_of_pos (by linarith))

theorem bornBend_nonneg (a : ℝ) : 0 ≤ bornBend a := by
  rcases le_or_gt a (1 / 8) with h | h
  · rw [bornBend_eq_zero h]
  · exact (bornBend_pos h).le

theorem deriv_bornBend_pos {a : ℝ} (h : 1 / 8 < a) : 0 < deriv bornBend a := by
  have h1 : HasDerivAt (fun x : ℝ => (8 * x - 1) / 3) (8 / 3) a := by
    simpa using (((hasDerivAt_id a).const_mul 8).sub_const 1).div_const 3
  have h2 := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    ((8 * a - 1) / 3)).hasDerivAt.comp a h1
  have h3 : HasDerivAt bornBend (1 * Real.smoothTransition ((8 * a - 1) / 3) +
      a * (deriv Real.smoothTransition ((8 * a - 1) / 3) * (8 / 3))) a := (hasDerivAt_id a).mul h2
  have h4 : 0 ≤ deriv Real.smoothTransition ((8 * a - 1) / 3) :=
    Real.smoothTransition.monotone.deriv_nonneg
  rw [h3.deriv, one_mul]
  exact add_pos_of_pos_of_nonneg (Real.smoothTransition.pos_of_pos (by linarith))
    (mul_nonneg (le_trans (by norm_num) h.le) (mul_nonneg h4 (by norm_num)))

theorem monotone_bornBend : Monotone bornBend :=
  monotone_of_deriv_nonneg (contDiff_bornBend.differentiable (by simp)) fun a => by
    rcases lt_or_ge (1 / 8) a with h | h
    · exact (deriv_bornBend_pos h).le
    · refine le_of_eq (Eq.symm ?_)
      have hc : ContinuousAt (deriv bornBend) a :=
        (contDiff_bornBend.continuous_deriv (by simp)).continuousAt
      refine tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
        ((tendsto_const_nhds (x := (0 : ℝ))).congr' ?_) (l := 𝓝[<] a)
      filter_upwards [self_mem_nhdsWithin] with y hy
      have e : bornBend =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (show y < a from hy)] with z hz
        exact bornBend_eq_zero ((le_of_lt hz).trans h)
      rw [e.deriv_eq, deriv_const]

/-- The distance below the sphere of the ball, scaled: `4 (1 - ρ)` at relative radius `ρ`. -/
def bornDepth (r : ℝ) (w : ℂ) : ℝ :=
  4 * (1 - (2 - ‖w‖) / r)

/-- The equation of the born sphere. -/
def bornLevel (r : ℝ) (q : Slice) : ℝ :=
  bornBend (bornDepth r q.1) - Real.sin (Real.pi * q.2)

variable {r : ℝ}

theorem bornDepth_neg (hr : r ∈ Ioo (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 1) : bornDepth r w < 0 := by
  have h : 1 < (2 - ‖w‖) / r := by
    rw [lt_div_iff₀ hr.1]
    linarith [hr.2]
  unfold bornDepth
  exact mul_neg_of_pos_of_neg zero_lt_four (sub_neg.2 h)

theorem contDiff_bend_depth (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContDiff ℝ ∞ fun w : ℂ => bornBend (bornDepth r w) :=
  contDiff_iff_contDiffAt.2 fun w => by
    rcases lt_or_ge ‖w‖ 1 with hw | hw
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hw] with y hy
      exact bornBend_eq_zero ((bornDepth_neg hr (le_of_lt hy)).le.trans (by norm_num))
    · refine contDiff_bornBend.contDiffAt.comp w (contDiffAt_const.mul
        (contDiffAt_const.sub ((contDiffAt_const.sub (contDiffAt_norm ℝ ?_)).div_const _)))
      rintro rfl
      norm_num at hw

theorem contDiff_bornLevel (hr : r ∈ Ioo (0 : ℝ) 1) : ContDiff ℝ ∞ (bornLevel r) :=
  ((contDiff_bend_depth hr).comp contDiff_fst).sub
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))

/-- The derivative along the rays in the first coordinate. -/
theorem fderiv_bornLevel_radial (hr : r ∈ Ioo (0 : ℝ) 1) {q : Slice} (hq : q.1 ≠ 0) :
    fderiv ℝ (bornLevel r) q (q.1, 0) =
      deriv bornBend (bornDepth r q.1) * (4 / r * ‖q.1‖) := by
  have hd := ((contDiff_bornLevel hr).differentiable (by simp) q).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => ((1 + t) • q.1, q.2)) ((q.1, (0 : ℝ)) : Slice) 0 := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const q.1)
  have h1 := hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hn : ‖q.1‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have h2 : HasDerivAt (fun t : ℝ => bornDepth r ((1 + t) • q.1)) (4 / r * ‖q.1‖) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => 4 * (1 - (2 - (1 + t) * ‖q.1‖) / r)) (4 / r * ‖q.1‖) 0 := by
      have := (((((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const ‖q.1‖).const_sub 2).div_const
        r).const_sub 1 |>.const_mul (4 : ℝ)
      refine this.congr_deriv ?_
      ring
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have ht' : (0 : ℝ) < 1 + t := neg_lt_iff_pos_add'.1 (show -1 < t from ht)
    simp only [bornDepth, norm_smul, Real.norm_of_nonneg ht'.le]
  have h4 := (((contDiff_bornBend.differentiable (by simp)) (bornDepth r q.1)).hasDerivAt
    |>.comp_of_eq (0 : ℝ) h2 (by simp)).sub_const (Real.sin (Real.pi * q.2))
  exact h1.unique h4

/-- The derivative along the arc. -/
theorem fderiv_bornLevel_arc (hr : r ∈ Ioo (0 : ℝ) 1) (q : Slice) :
    fderiv ℝ (bornLevel r) q (0, 1) = -(Real.cos (Real.pi * q.2) * Real.pi) := by
  have hd := ((contDiff_bornLevel hr).differentiable (by simp) q).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => (q.1, q.2 + t)) (((0 : ℂ), (1 : ℝ)) : Slice) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id (0 : ℝ)).const_add q.2)
  have h1 := hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 : HasDerivAt (fun t : ℝ => bornLevel r (q.1, q.2 + t))
      (-(Real.cos (Real.pi * q.2) * Real.pi)) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => Real.pi * (q.2 + t)) Real.pi 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add q.2).const_mul Real.pi
    have h4 := h3.sin.const_sub (bornBend (bornDepth r q.1))
    exact h4.congr_deriv (by simp)
  exact h1.unique h2

/-- A zero of the level at depth one: there the depth is the middle of the arc. -/
theorem depth_eq_one_of_zero {q : Slice} (h : bornLevel r q = 0)
    (hs : Real.sin (Real.pi * q.2) = 1) : bornDepth r q.1 = 1 := by
  have e : bornBend (bornDepth r q.1) = 1 := by
    rw [bornLevel, hs] at h
    exact sub_eq_zero.1 h
  have h2 : ¬ bornDepth r q.1 < 1 / 2 := fun hlt => by
    have := monotone_bornBend hlt.le
    rw [bornBend_eq_self (le_refl (1 / 2 : ℝ))] at this
    linarith
  rwa [bornBend_eq_self (not_lt.1 h2)] at e

/-- The equation is regular. -/
theorem fderiv_bornLevel_ne_zero (hr : r ∈ Ioo (0 : ℝ) 1) {q : Slice} (h : bornLevel r q = 0) :
    fderiv ℝ (bornLevel r) q ≠ 0 := fun hz => by
  have h1 := fderiv_bornLevel_arc hr q
  rw [hz, _root_.zero_apply, eq_comm, neg_eq_zero, mul_eq_zero,
    or_iff_left Real.pi_ne_zero] at h1
  have h2 := Real.sin_sq_add_cos_sq (Real.pi * q.2)
  rw [h1] at h2
  have hnn : 0 ≤ Real.sin (Real.pi * q.2) := by
    rw [bornLevel] at h
    exact (bornBend_nonneg (bornDepth r q.1)).trans (sub_nonpos.1 h.le)
  have hd := depth_eq_one_of_zero h (by nlinarith)
  have hq : q.1 ≠ 0 := fun e => by
    have := bornDepth_neg hr (w := q.1) (by simp [e])
    exact this.not_ge (zero_le_one.trans_eq hd.symm)
  have h3 := fderiv_bornLevel_radial hr hq
  rw [hz, _root_.zero_apply, hd] at h3
  exact (mul_pos (deriv_bornBend_pos (by norm_num))
    (mul_pos (div_pos (by norm_num) hr.1) (norm_pos_iff.2 hq))).ne h3

/-- Zeros near the time interval lie over it, and at depth at most one. -/
theorem mem_of_bornLevel_eq_zero {q : Slice} (hq : bornLevel r q = 0)
    (hs : q.2 ∈ Icc (-(1 / 4) : ℝ) (5 / 4)) :
    q.2 ∈ Icc (0 : ℝ) 1 ∧ bornDepth r q.1 ≤ 1 := by
  rw [bornLevel, sub_eq_zero] at hq
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_contra h
    have := Real.sin_neg_of_neg_of_neg_pi_lt (x := Real.pi * q.2)
      (mul_neg_of_pos_of_neg Real.pi_pos (not_le.1 h)) (by nlinarith [Real.pi_pos, hs.1])
    exact (bornBend_nonneg (bornDepth r q.1)).not_gt (hq.trans_lt this)
  · by_contra h
    have := Real.sin_neg_of_neg_of_neg_pi_lt (x := Real.pi * q.2 - 2 * Real.pi)
      (by nlinarith [Real.pi_pos, hs.2]) (by nlinarith [Real.pi_pos, not_le.1 h])
    rw [Real.sin_sub_two_pi] at this
    exact (bornBend_nonneg (bornDepth r q.1)).not_gt (hq.trans_lt this)
  · by_contra h
    rw [bornBend_eq_self (by linarith [not_le.1 h])] at hq
    exact (Real.sin_le_one (Real.pi * q.2)).not_gt ((not_le.1 h).trans_eq hq)

theorem norm_le_of_bornDepth_le (hr : 0 < r) {w : ℂ} (h : bornDepth r w ≤ 1) :
    ‖w‖ ≤ 2 - 3 * r / 4 := by
  unfold bornDepth at h
  have h1 : 3 / 4 ≤ (2 - ‖w‖) / r := by linarith
  rw [le_div_iff₀ hr] at h1
  linarith

/-- The born sphere in the slice. -/
def bornSet (r : ℝ) : Set Slice :=
  {q | bornLevel r q = 0 ∧ q.2 ∈ Icc (0 : ℝ) 1}

theorem isCompact_bornSet (hr : r ∈ Ioo (0 : ℝ) 1) : IsCompact (bornSet r) := by
  refine ((isCompact_closedBall (0 : ℂ) 2).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    |>.of_isClosed_subset ?_ ?_
  · exact (isClosed_eq (contDiff_bornLevel hr).continuous continuous_const).inter
      (isClosed_Icc.preimage continuous_snd)
  · rintro q ⟨hq, hs⟩
    refine ⟨mem_closedBall_zero_iff.2 ?_, hs⟩
    have h := (mem_of_bornLevel_eq_zero hq ⟨by linarith [hs.1], hs.2.trans (by norm_num)⟩).2
    linarith [norm_le_of_bornDepth_le hr.1 h, hr.1]

/-- **The born sphere as a surface of the slice**, oriented by the level, framed by `(0, I)`. -/
theorem exists_bornSurface (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ S : Surface 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ), S.carrier = lift '' bornSet r ∧ S.boundary = ∅ ∧
      S.frames = levelFrames (bornLevel r) (bornSet r) ∧ S.normal = fieldVec '' bornSet r := by
  let Hc : Slice → ℝ := fun q => (q.2 + 1 / 4) * (5 / 4 - q.2)
  have hHs : ∀ q : Slice, 0 ≤ Hc q ↔ q.2 ∈ Icc (-(1 / 4) : ℝ) (5 / 4) := fun q => by
    refine ⟨fun h => ?_, fun h => mul_nonneg (by linarith [h.1]) (by linarith [h.2])⟩
    rcases le_or_gt (-(1 / 4) : ℝ) q.2 with h1 | h1 <;> rcases le_or_gt q.2 (5 / 4) with h2 | h2
    · exact ⟨h1, h2⟩
    all_goals exfalso; simp only [Hc] at h; nlinarith
  have hset : {q | bornLevel r q = 0 ∧ 0 ≤ Hc q} = bornSet r := by
    ext q
    refine ⟨fun h => ⟨h.1, (mem_of_bornLevel_eq_zero h.1 ((hHs q).1 h.2)).1⟩, fun h =>
      ⟨h.1, (hHs q).2 ⟨le_trans (by norm_num) h.2.1, h.2.2.trans (by norm_num)⟩⟩⟩
  have hne : ∀ q, bornLevel r q = 0 → Hc q ≠ 0 := fun q hq h0 => by
    have hs := (mem_of_bornLevel_eq_zero hq ((hHs q).1 h0.ge)).1
    exact (mul_pos (show (0 : ℝ) < q.2 + 1 / 4 from add_pos_of_nonneg_of_pos hs.1 (by norm_num))
      (show (0 : ℝ) < 5 / 4 - q.2 from sub_pos.2 (hs.2.trans_lt (by norm_num)))).ne' h0
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := exists_levelSurface (G := bornLevel r) (H := Hc)
    (contDiff_bornLevel hr)
    ((contDiff_snd.add contDiff_const).mul (contDiff_const.sub contDiff_snd))
    (fun q hq => fderiv_bornLevel_ne_zero hr hq) (hset ▸ isCompact_bornSet hr)
    fun q hq h0 => absurd h0 (hne q hq)
  rw [hset] at hSc hSf hSn
  refine ⟨S, hSc, ?_, hSf, hSn⟩
  rw [hSb]
  exact image_eq_empty.2 (eq_empty_iff_forall_notMem.2 fun q hq => hne q hq.1 hq.2)

end Lasagna.BornSphere

end
