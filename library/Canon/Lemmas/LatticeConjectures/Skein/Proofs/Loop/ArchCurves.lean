/-
The low parts of the chords at a vertex at the end of the move as curves of a cube.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackRows

/-!
# The arches at a vertex

Below the crossing a chord at the end of the move lies in the plane of the vertex over its
places in the body. Run by a parameter of the unit interval and read in the lower left box of
the vertex it is an arch: it starts and ends vertically on the top and has one lowest point.

## Main definitions

* `LatticeConjectures.Skein.archTime`: the time of an arch at a parameter.
* `LatticeConjectures.Skein.StackProfile.archCurve`: the arch of a chord.

## Main results

* `LatticeConjectures.Skein.StackProfile.archCurve_eventually_end`: near its ends it runs straight
  up to the top.
* `LatticeConjectures.Skein.StackProfile.archCurve_critical`: it has one critical point of the
  height, a nondegenerate minimum.
* `LatticeConjectures.Skein.StackProfile.stackBox_archCurve`: in space it is the moved loop.
-/

open CombinatorialMapB Set RibbonGraphB Real Filter
open LatticeConjectures.Skein.ThickGraph (loopPoint loop_split)
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

/-- The time after the middle of a chord at which it leaves the low layer. -/
def lowTime : ℝ :=
  crossTime (25 / 32)

/-- The low layer ends after the chord and well before the time of height one. -/
theorem lowTime_spec : 1 < lowTime ∧ lowTime ^ 2 ≤ 15 / 8 ∧ legHeight lowTime = 25 / 32 := by
  obtain ⟨e, h₁, -⟩ := crossTime_spec (Y := 25 / 32) ⟨by norm_num, by norm_num⟩
  change legHeight lowTime = 25 / 32 at e
  change 1 ≤ lowTime at h₁
  have h1 : squash 1 = 1 / 2 := by rw [squash, arctan_one]; field_simp; norm_num
  refine ⟨lt_of_le_of_ne h₁ fun h => ?_, ?_, e⟩
  · rw [← h, legHeight, show (1 : ℝ) ^ 2 - 2 = -1 by norm_num, squash_neg, h1] at e
    norm_num at e
  · have hs : squash (lowTime ^ 2 - 2) = -(7 / 32) := by
      rw [lowTime] at *
      rw [legHeight] at e
      linarith
    have hle : squash (lowTime ^ 2 - 2) ≤ squash (-(1 / 8)) := by
      rw [hs, squash_neg, neg_le_neg_iff, ← squash_height (r := 7 / 32) ⟨by norm_num, by norm_num⟩]
      refine strictMono_squash.monotone (le_trans ?_ (le_tan (by positivity) ?_))
      · linarith [pi_gt_three]
      · linarith [pi_pos]
    linarith [strictMono_squash.le_iff_le.1 hle]

/-- The time of an arch at a parameter: the unit interval covers the low layer, and no parameter
reaches height one. -/
def archTime (s : ℝ) : ℝ :=
  lowTime * (√17 * (2 * s - 1) / √(16 * (2 * s - 1) ^ 2 + 1))

/-- The time of an arch is smooth. -/
theorem contDiff_archTime : ContDiff ℝ ∞ archTime :=
  contDiff_const.mul ((contDiff_const.mul ((contDiff_const.mul contDiff_id).sub
    contDiff_const)).div (((contDiff_const.mul (((contDiff_const.mul contDiff_id).sub
      contDiff_const).pow 2)).add contDiff_const).sqrt fun s => by positivity)
    fun s => by positivity)

/-- The time of an arch grows. -/
theorem exists_hasDerivAt_archTime (s : ℝ) : ∃ c > 0, HasDerivAt archTime c s := by
  have hu : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
  have hB : 0 < 16 * (2 * s - 1) ^ 2 + 1 := by positivity
  have hsq : HasDerivAt (fun s : ℝ => √(16 * (2 * s - 1) ^ 2 + 1))
      ((16 * (2 * (2 * s - 1) * 2)) / (2 * √(16 * (2 * s - 1) ^ 2 + 1))) s :=
    (((hu.pow 2).const_mul 16).add_const 1).congr_deriv (by simp) |>.sqrt hB.ne'
  have h := (((hu.const_mul √17).div hsq (sqrt_pos.2 hB).ne').const_mul lowTime)
  refine ⟨_, ?_, h⟩
  refine mul_pos (by linarith [lowTime_spec.1]) (div_pos ?_ (by positivity))
  have hr := sq_sqrt hB.le
  have hr0 := sqrt_pos.2 hB
  have h17 : (0 : ℝ) < √17 := by positivity
  have : √17 * 2 * √(16 * (2 * s - 1) ^ 2 + 1) - √17 * (2 * s - 1) *
      (16 * (2 * (2 * s - 1) * 2) / (2 * √(16 * (2 * s - 1) ^ 2 + 1))) =
      √17 * 2 / √(16 * (2 * s - 1) ^ 2 + 1) := by
    field_simp
    linear_combination hr
  rw [this]
  positivity

/-- The time of an arch is strictly increasing. -/
theorem strictMono_archTime : StrictMono archTime :=
  strictMono_of_deriv_pos fun s => by
    obtain ⟨c, hc, h⟩ := exists_hasDerivAt_archTime s
    rwa [h.deriv]

/-- The ends and the middle of the parameters. -/
theorem archTime_values :
    archTime 0 = -lowTime ∧ archTime 1 = lowTime ∧ archTime (1 / 2) = 0 := by
  refine ⟨?_, ?_, by simp [archTime]⟩ <;> simp only [archTime] <;> norm_num

/-- An end of the parameters. -/
theorem archTime_level (e : Bool) : archTime (level e) = outward e * lowTime := by
  cases e <;> simp [level, outward, archTime_values]

/-- The time of an arch stays before the height one. -/
theorem archTime_sq_lt (s : ℝ) : archTime s ^ 2 < 2 := by
  have h := lowTime_spec.2.1
  have hB : 0 < 16 * (2 * s - 1) ^ 2 + 1 := by positivity
  rw [archTime, mul_pow, div_pow, mul_pow, sq_sqrt hB.le, sq_sqrt (by norm_num)]
  have hle : 17 * (2 * s - 1) ^ 2 / (16 * (2 * s - 1) ^ 2 + 1) ≤ 17 / 16 := by
    rw [div_le_div_iff₀ hB (by norm_num)]
    nlinarith [sq_nonneg (2 * s - 1)]
  nlinarith [mul_le_mul h hle (by positivity) (by norm_num)]

/-- In the unit interval the time of an arch is in the low layer. -/
theorem abs_archTime_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : |archTime s| ≤ lowTime := by
  rw [abs_le, ← archTime_values.1]
  exact ⟨strictMono_archTime.monotone hs.1,
    by rw [← archTime_values.2.1]; exact strictMono_archTime.monotone hs.2⟩

namespace ThickGraph

universe u

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} (G : ThickGraph Γ) (L : PlaquetteCurves Γ P)

/-- The height of the point of a chord at a time. -/
def chordRise (x : Γ.SidePoint L.mid L.corner) (w : ℝ) : ℝ :=
  1 + squash (w ^ 2 - 2 - G.chordSlope L x * G.chordRadius L x 0 * sin (turning w))

variable {G L}

/-- The height of a chord is positive and at most that of its ends. -/
theorem chordRise_mem (x : Γ.SidePoint L.mid L.corner) (w : ℝ) :
    G.chordRise L x w ∈ Ioc 0 (legHeight w) := by
  have hA := (chordSlope_mul_radius (G := G) x (t := 0) (by norm_num)).1
  refine ⟨by unfold chordRise; linarith [(squash_mem_Ioo (w ^ 2 - 2 -
    G.chordSlope L x * G.chordRadius L x 0 * sin (turning w))).1], ?_⟩
  exact add_le_add_right (strictMono_squash.monotone
    (by nlinarith [mul_nonneg hA.le (sin_turning_nonneg w)])) 1

/-- The place across of a chord is in the range of the body. -/
theorem chordCoord_fst_mem (x : Γ.SidePoint L.mid L.corner) (w : ℝ) :
    (G.chordCoord L x (w, 1 / 2, 0)).1 ∈ Ioo (-2 : ℝ) 2 :=
  (chordCoord_mem (G := G) x (q := (w, 1 / 2, 0)) (by norm_num) (by norm_num)).1

/-- The velocity of the height of a chord is negative before its middle, zero there and positive
after it, and there it grows. -/
theorem chordRise_deriv (x : Γ.SidePoint L.mid L.corner) :
    ∃ T P : ℝ → ℝ, (∀ w, 0 < P w) ∧ (∀ w, HasDerivAt (G.chordRise L x) (P w * T w) w) ∧
      Differentiable ℝ P ∧ (∀ w, T w = 0 ↔ w = 0) ∧ ∃ c > 0, HasDerivAt T c 0 := by
  set A := G.chordSlope L x * G.chordRadius L x 0
  have hA : 0 < A := (chordSlope_mul_radius (G := G) x (t := 0) (by norm_num)).1
  set f : ℝ → ℝ := fun w => w ^ 2 - 2 - A * sin (turning w)
  have hf : ∀ w, HasDerivAt f (2 * w - A * (cos (turning w) * deriv turning w)) w := fun w =>
    (((hasDerivAt_pow 2 w).sub_const 2).sub
      (((hasDerivAt_sin _).comp w (hasDerivAt_turning w)).const_mul A)).congr_deriv (by simp)
  refine ⟨fun w => 2 * w - A * (cos (turning w) * deriv turning w),
    fun w => 2 / π * (1 / (1 + f w ^ 2)), fun w => squash_deriv_pos _, fun w =>
      ((hasDerivAt_squash (f w)).comp w (hf w)).const_add 1, ?_, fun w => ?_, ?_⟩
  · have : Differentiable ℝ f := fun w => (hf w).differentiableAt
    have hd : Differentiable ℝ fun w => 1 + f w ^ 2 := (this.pow 2).const_add 1
    exact (((differentiable_const (1 : ℝ)).div hd fun w => by positivity).const_mul _)
  · have hn := deriv_turning_nonneg w
    constructor
    · intro h
      by_contra hw
      have := mul_cos_turning_neg hw
      rcases lt_or_gt_of_ne hw with h' | h'
      · nlinarith [mul_nonneg hA.le (mul_nonneg (show 0 ≤ cos (turning w) by nlinarith) hn)]
      · nlinarith [mul_nonneg hA.le (mul_nonneg (show 0 ≤ -cos (turning w) by nlinarith) hn)]
    · rintro rfl
      simp [turning_zero]
  · have hd : HasDerivAt (deriv turning) (deriv (deriv turning) 0) 0 :=
      ((show ContDiff ℝ (1 + 1) turning from contDiff_turning).deriv'.differentiable
        (by simp) 0).hasDerivAt
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul 2).sub
      ((((hasDerivAt_cos _).comp (0 : ℝ) (hasDerivAt_turning 0)).mul hd).const_mul A)
    refine ⟨_, ?_, h⟩
    simp [turning_zero]
    nlinarith [mul_nonneg hA.le (mul_self_nonneg (deriv turning 0))]

end ThickGraph

namespace StackProfile

variable (K : StackProfile)

/-- The height in the cube has the reciprocal velocity. -/
theorem hasDerivAt_heightAt {y : ℝ} (hy : y ∈ range K.upright) :
    HasDerivAt K.heightAt (deriv K.upright (K.heightAt y))⁻¹ y := by
  have hmono := strictMono_of_deriv_pos K.deriv_upright_pos
  obtain ⟨h, rfl⟩ := hy
  rw [K.heightAt_upright]
  refine HasDerivAt.of_local_left_inverse ?_
    (by rw [K.heightAt_upright]
        exact ((K.contDiff_upright.differentiable (by simp)) h).hasDerivAt)
    (K.deriv_upright_pos h).ne' ?_
  · have hcont := K.contDiff_upright.continuous
    rw [Metric.continuousAt_iff']
    intro ε hε
    rw [K.heightAt_upright]
    have hnhds : K.upright '' Ioo (h - ε) (h + ε) ∈ 𝓝 (K.upright h) := by
      refine mem_of_superset (Ioo_mem_nhds (hmono (show h - ε / 2 < h by linarith))
        (hmono (show h < h + ε / 2 by linarith))) ?_
      exact (Ioo_subset_Icc_self.trans (intermediate_value_Icc (by linarith)
        hcont.continuousOn)).trans (image_mono (Icc_subset_Ioo (by linarith) (by linarith)))
    filter_upwards [hnhds] with y hy
    obtain ⟨h', hh', rfl⟩ := hy
    rw [K.heightAt_upright, Real.dist_eq, abs_lt]
    constructor <;> linarith [hh'.1, hh'.2]
  · have hcont := K.contDiff_upright.continuous
    have hnhds : range K.upright ∈ 𝓝 (K.upright h) :=
      mem_of_superset (Ioo_mem_nhds (hmono (show h - 1 < h by linarith))
        (hmono (show h < h + 1 by linarith))) ((Ioo_subset_Icc_self.trans
          (intermediate_value_Icc (by linarith) hcont.continuousOn)).trans
            (image_subset_range _ _))
    filter_upwards [hnhds] with y hy
    exact K.upright_heightAt hy

universe u

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} (G : ThickGraph Γ) (L : PlaquetteCurves Γ P)

/-- The point in the chart of its vertex of an arch at a parameter. -/
def archPoint (x : Γ.SidePoint L.mid L.corner) (s : ℝ) : ℝ × ℝ × ℝ :=
  (bodySlot x.2.2.1 (G.chordCoord L x (archTime s, 1 / 2, 0)).1,
    G.chordRise L x (archTime s), 0)

/-- The arch of a chord in the lower left box of its vertex. -/
def archCurve (x : Γ.SidePoint L.mid L.corner) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 2 * (K.back (archPoint G L x s)).2.1, 4 * (K.back (archPoint G L x s)).2.2)

variable {K G L} {x : Γ.SidePoint L.mid L.corner}

/-- An arch stays in the box, left of its middle and below height one. -/
theorem archPoint_mem (s : ℝ) :
    (archPoint G L x s).1 ∈ Ioo (-(95 / 64) : ℝ) (-(39 / 32)) ∧
      (archPoint G L x s).2.1 ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨bodySlot_mem_box _ (G.chordCoord_fst_mem x _), (G.chordRise_mem x _).1,
    (G.chordRise_mem x _).2.trans_lt ?_⟩
  have := strictMono_squash (show archTime s ^ 2 - 2 < 0 by linarith [archTime_sq_lt s])
  rw [squash_zero] at this
  change 1 + squash (archTime s ^ 2 - 2) < 1
  linarith

variable (hK : 1 ≤ K.upright 1)
include hK

/-- An arch is in the range of the coordinates. -/
theorem archPoint_ranges (s : ℝ) :
    (archPoint G L x s).1 ∈ range K.across ∧ (archPoint G L x s).2.1 ∈ range K.upright ∧
      archPoint G L x s ∈ range K.coords := by
  obtain ⟨hx, hy⟩ := archPoint_mem (G := G) (x := x) s
  have h₁ := K.mem_range_across ⟨hx.1.le, by linarith [hx.2]⟩
  have h₂ := K.mem_range_upright ⟨hy.1.le, hy.2.le.trans hK⟩
  exact ⟨h₁, h₂, K.mem_range_coords h₁ h₂ (mem_range_depthPlace (by norm_num))⟩

/-- An arch by the coordinates of the cube. -/
theorem archCurve_eq (s : ℝ) : K.archCurve G L x s = (1 / 2,
    2 * K.rowAt (archPoint G L x s).1, 4 * K.heightAt (archPoint G L x s).2.1) := by
  obtain ⟨h₁, h₂, -⟩ := archPoint_ranges (G := G) (x := x) hK s
  have h : K.back (archPoint G L x s) = _ :=
    K.back_mk h₁ h₂ (mem_range_depthPlace (z := 0) (by norm_num))
  rw [archCurve, h]
  rfl

/-- An arch is smooth. -/
theorem contDiff_archCurve : ContDiff ℝ ∞ (K.archCurve G L x) := by
  have hq : ContDiff ℝ ∞ fun s : ℝ => ((archTime s, 1 / 2, 0) : ℝ × ℝ × ℝ) :=
    contDiff_archTime.prodMk contDiff_const
  have hc : ContDiff ℝ ∞ fun s => G.chordCoord L x (archTime s, 1 / 2, 0) :=
    contDiff_iff_contDiffAt.2 fun s =>
      (ThickGraph.isPositiveAt_chordCoord (G := G) x (q := (archTime s, 1 / 2, 0))
        (by norm_num)).1.comp
        (f := fun s : ℝ => ((archTime s, 1 / 2, 0) : ℝ × ℝ × ℝ)) s hq.contDiffAt
  have hp : ContDiff ℝ ∞ (archPoint G L x) := by
    refine ((show ContDiff ℝ ∞ (bodySlot x.2.2.1) from
      contDiff_const.add (contDiff_id.div_const 64)).comp hc.fst).prodMk
      (hc.snd.fst.prodMk contDiff_const)
  have hb : ContDiff ℝ ∞ fun s => K.back (archPoint G L x s) :=
    contDiff_iff_contDiffAt.2 fun s => (K.contDiffOn_back.2.contDiffAt
      (K.contDiffOn_back.1.mem_nhds (archPoint_ranges hK s).2.2)).comp s hp.contDiffAt
  exact contDiff_const.prodMk ((contDiff_const.mul hb.snd.fst).prodMk
    (contDiff_const.mul hb.snd.snd))

/-- The inside of an arch lies in the open cube, its ends on the top. -/
theorem archCurve_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (K.archCurve G L x s).2.1 ∈ Ioo (0 : ℝ) 1 ∧ (K.archCurve G L x s).2.2 ∈ Ioc (0 : ℝ) 1 ∧
      ((K.archCurve G L x s).2.2 = 1 → |archTime s| = lowTime) := by
  obtain ⟨h₁, h₂, -⟩ := archPoint_ranges (G := G) (x := x) hK s
  obtain ⟨hx, hy⟩ := archPoint_mem (G := G) (x := x) s
  have hA := strictMono_of_deriv_pos K.deriv_across_pos
  have hU := strictMono_of_deriv_pos K.deriv_upright_pos
  have hle : (archPoint G L x s).2.1 ≤ legHeight (archTime s) := (G.chordRise_mem x _).2
  have habs := abs_archTime_le hs
  have hlow : legHeight (archTime s) ≤ 25 / 32 :=
    (legHeight_le_iff ⟨by norm_num, by norm_num⟩).2 habs
  have r0 : 0 < K.rowAt (archPoint G L x s).1 := hA.lt_iff_lt.1 (by
    rw [K.across_rowAt h₁, K.across_zero]; exact hx.1)
  have r1 : K.rowAt (archPoint G L x s).1 < 1 / 2 := hA.lt_iff_lt.1 (by
    rw [K.across_rowAt h₁, K.across_half]; exact hx.2)
  have y0 : 0 < K.heightAt (archPoint G L x s).2.1 := hU.lt_iff_lt.1 (by
    rw [K.upright_heightAt h₂, K.upright_zero]; exact hy.1)
  have y1 : K.heightAt (archPoint G L x s).2.1 ≤ 1 / 4 := hU.le_iff_le.1 (by
    rw [K.upright_heightAt h₂, K.upright_quarter]; exact hle.trans hlow)
  rw [archCurve_eq hK]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h => ?_⟩
  have e : (archPoint G L x s).2.1 = 25 / 32 := by
    rw [← K.upright_quarter, ← K.upright_heightAt h₂]
    congr 1
    dsimp only at h
    linarith
  refine le_antisymm habs (le_of_not_gt fun hlt => ?_)
  have : legHeight (archTime s) < 25 / 32 := by
    rw [← lowTime_spec.2.2]
    exact add_lt_add_right (strictMono_squash (by
      nlinarith [abs_nonneg (archTime s), sq_abs (archTime s), lowTime_spec.1])) 1
  linarith

/-- **The ends of an arch** stand over the places in the body of the two ends of its chord. -/
theorem archCurve_eventually_end (e : Bool) :
    (∀ᶠ s in 𝓝 (level e), K.archCurve G L x s = (1 / 2,
      2 * K.rowAt (bodySlot x.2.2.1 (G.pointAcross (if e then L.chord x else x))),
        (K.archCurve G L x s).2.2)) ∧ (K.archCurve G L x (level e)).2.2 = 1 := by
  have key : ∀ {s : ℝ}, 1 ≤ outward e * archTime s →
      (G.chordCoord L x (archTime s, 1 / 2, 0)).1 =
        G.pointAcross (if e then L.chord x else x) ∧
      G.chordRise L x (archTime s) = legHeight (archTime s) := by
    intro s h
    cases e <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at h ⊢
    · refine ⟨?_, ?_⟩
      · simp only [ThickGraph.chordCoord, arch_of_le (show archTime s ≤ -1 by linarith),
          ThickGraph.chordMiddle, ThickGraph.chordRadius]
        ring
      · simp [ThickGraph.chordRise, legHeight, turning_of_le (show archTime s ≤ -1 by linarith)]
    · refine ⟨?_, ?_⟩
      · simp only [ThickGraph.chordCoord, arch_of_ge (show 1 ≤ archTime s by linarith),
          ThickGraph.chordMiddle, ThickGraph.chordRadius]
        ring
      · simp [ThickGraph.chordRise, legHeight, turning_of_ge (show 1 ≤ archTime s by linarith)]
  have hev : ∀ᶠ s in 𝓝 (level e), 1 ≤ outward e * archTime s := by
    refine (continuous_const.mul contDiff_archTime.continuous).continuousAt.eventually
      (eventually_ge_nhds ?_)
    simp only [Pi.mul_apply, archTime_level, ← mul_assoc]
    cases e <;> simp [outward] <;> linarith [lowTime_spec.1]
  refine ⟨?_, ?_⟩
  · filter_upwards [hev] with s hs
    rw [archCurve_eq hK, archPoint, (key hs).1]
  · rw [archCurve_eq hK, archPoint, (key hev.self_of_nhds).2, archTime_level,
      show legHeight (outward e * lowTime) = K.upright (1 / 4) by
        rw [K.upright_quarter, ← lowTime_spec.2.2]
        cases e <;> simp [outward, legHeight], K.heightAt_upright]
    norm_num

/-- **An arch has one critical point of the height, a nondegenerate minimum.** -/
theorem archCurve_critical (s : ℝ) :
    ((deriv (K.archCurve G L x) s).2.2 = 0 ↔ s = 1 / 2) ∧
      0 < iteratedDeriv 2 (fun s => (K.archCurve G L x s).2.2) (1 / 2) := by
  obtain ⟨T, R, hR, hd, hR', hT, c, hc, hT0⟩ := G.chordRise_deriv (L := L) x
  set h : ℝ → ℝ := fun s => 4 * K.heightAt (archPoint G L x s).2.1
  set Q : ℝ → ℝ := fun s => 4 * ((deriv K.upright (K.heightAt (archPoint G L x s).2.1))⁻¹ *
    (R (archTime s) * deriv archTime s))
  have hder : ∀ s, HasDerivAt h (Q s * T (archTime s)) s := fun s => by
    obtain ⟨a, -, ha⟩ := exists_hasDerivAt_archTime s
    have h2 := (K.hasDerivAt_heightAt (archPoint_ranges (G := G) (x := x) hK s).2.1).comp s
      ((hd (archTime s)).comp s ha)
    refine (h2.const_mul 4).congr_deriv ?_
    simp only [Q, ha.deriv]
    ring
  have hfun : (fun s => (K.archCurve G L x s).2.2) = h := funext fun s => by rw [archCurve_eq hK]
  have hQ : ∀ s, 0 < Q s := fun s => by
    obtain ⟨a, ha0, ha⟩ := exists_hasDerivAt_archTime s
    have := K.deriv_upright_pos (K.heightAt (archPoint G L x s).2.1)
    have := hR (archTime s)
    simp only [Q, ha.deriv]
    positivity
  have hmid : archTime (1 / 2) = 0 := archTime_values.2.2
  constructor
  · have hs := ((contDiff_archCurve (G := G) (x := x) hK).differentiable (by simp) s).hasDerivAt
    have hs' : HasDerivAt (fun s => (K.archCurve G L x s).2.2)
        (deriv (K.archCurve G L x) s).2.2 s :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hs
    rw [hfun] at hs'
    rw [hs'.unique (hder s), mul_eq_zero, or_iff_right (hQ s).ne', hT, ← hmid]
    exact ⟨fun e => strictMono_archTime.injective e, fun e => by rw [e]⟩
  · rw [hfun, iteratedDeriv_succ, iteratedDeriv_one, funext fun s => (hder s).deriv]
    obtain ⟨a, ha0, ha⟩ := exists_hasDerivAt_archTime (1 / 2)
    have hq : DifferentiableAt ℝ Q (1 / 2) := by
      have e1 : DifferentiableAt ℝ (deriv archTime) (1 / 2) :=
        ((contDiff_infty_iff_deriv.1 contDiff_archTime).2.differentiable (by simp)) _
      have e2 : Differentiable ℝ (deriv K.upright) :=
        (contDiff_infty_iff_deriv.1 K.contDiff_upright).2.differentiable (by simp)
      have e3 := ((K.hasDerivAt_heightAt (archPoint_ranges (G := G) (x := x) hK _).2.1).comp
        (1 / 2 : ℝ) ((hd (archTime (1 / 2))).comp _ ha)).differentiableAt
      exact ((((e2 _).comp _ e3).inv (K.deriv_upright_pos _).ne').mul
        (((hR' _).comp _ ha.differentiableAt).mul e1)).const_mul 4
    have hT' : HasDerivAt (T ∘ archTime) (c * a) (1 / 2) :=
      HasDerivAt.comp (h₂ := T) (1 / 2 : ℝ) (hmid.symm ▸ hT0) ha
    rw [show (fun s => Q s * T (archTime s)) = Q * T ∘ archTime from rfl,
      (hq.hasDerivAt.mul hT').deriv, Function.comp_apply, hmid, (hT 0).2 rfl, mul_zero,
      zero_add]
    exact mul_pos (hQ _) (mul_pos hc ha0)

/-- **In space an arch is the moved loop**, in the lower left box of its vertex. -/
theorem stackBox_archCurve {p : P} (k : ℤ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    G.movedLoop L p 1 (chordMidTime k + archTime s) =
        K.stackBox G (Γ.vert (loopPoint L p k).1)
          (1 / 2, (K.archCurve G L (loopPoint L p k) s).2.1 / 2,
            (K.archCurve G L (loopPoint L p k) s).2.2 / 4) ∧
      G.movedFraming L p 1 (chordMidTime k + archTime s) =
        fderiv ℝ (G.vertexMap (Γ.vert (loopPoint L p k).1))
          (archPoint G L (loopPoint L p k) s) (0, 0, 1) := by
  obtain ⟨h₁, h₂, -⟩ := archPoint_ranges (G := G) (x := loopPoint L p k) hK s
  have habs := abs_archTime_le hs
  have hlt : lowTime < 2 := (crossTime_spec (Y := 25 / 32) ⟨by norm_num, by norm_num⟩).2.2
  obtain ⟨hi, hw⟩ := loop_split (θ := chordMidTime k + archTime s) (k := k) (by
    simp only [chordMidTime, add_sub_cancel_left]
    constructor <;> linarith [(abs_le.1 habs).1, (abs_le.1 habs).2])
  rw [chordMidTime, add_sub_cancel_left] at hw
  have hlow : legHeight (archTime s) ≤ 25 / 32 :=
    (legHeight_le_iff ⟨by norm_num, by norm_num⟩).2 habs
  have hlt' : archTime s < 2 := by linarith [(abs_le.1 habs).2]
  have hflat : G.chordMove L 1 (loopPoint L p k) (archTime s) =
      archPoint G L (loopPoint L p k) s :=
    ThickGraph.chordMove_one_of_low (G := G) _ (((G.chordRise_mem (L := L) (loopPoint L p k)
      (archTime s)).2.trans hlow).trans (by norm_num))
  constructor
  · rw [ThickGraph.movedLoop, archCurve_eq hK]
    simp only [chordMidTime] at hi ⊢
    simp only [hi, hw, hlt', if_true, hflat, stackBox, Function.comp_apply]
    rw [show (2 * K.rowAt (archPoint G L (loopPoint L p k) s).1) / 2 =
        K.rowAt (archPoint G L (loopPoint L p k) s).1 by ring,
      show (4 * K.heightAt (archPoint G L (loopPoint L p k) s).2.1) / 4 =
        K.heightAt (archPoint G L (loopPoint L p k) s).2.1 by ring]
    simp only [coords, K.across_rowAt h₁, K.upright_heightAt h₂, depthPlace_half]
    rfl
  · rw [ThickGraph.movedFraming]
    simp only [chordMidTime] at hi ⊢
    simp only [hi, hw, hlt', if_true, hflat, (ThickGraph.turn_one _ _).1]

end StackProfile

end LatticeConjectures.Skein
