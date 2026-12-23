/-
Coordinates of a pane: levels, places and angles along one component.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.SheetSurface
import Canon.Lemmas.FurtherNotions.Models.CableDots.Relations.Sheets

/-!
# Panes

A pane is the product of the strip of a picture of depth `2` with a component, in the coordinates
`(w, x)` of the slice: the angle is that of `w`, the radius of the shell is `2 - ‖w‖`, so the
levels `[0, 2]` are the norms `[1, 7/4]`, and `x` is the place.  The level is continued to the
plane so that the levels between `0` and `2` come from these norms only.

## Main definitions and results

* `FoamCat.KirbyColour.paneLevel`, `paneCos`, `paneArg`: level and angle on the plane.
* `FoamCat.KirbyColour.paneMap`: the coordinates, with `paneMap_paneBase` in the coordinates of
  the shell.
* `FoamCat.KirbyColour.paneWindow`: nonnegative between the levels `0` and `2`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace FoamCat.KirbyColour

open Lasagna.LevelSheet (Slice lift)

/-- The norm, kept away from zero. -/
def paneNorm (w : ℂ) : ℝ :=
  Real.sqrt (‖w‖ ^ 2 + (1 - Real.smoothTransition (4 * ‖w‖ ^ 2 - 2)))

/-- The weight of the plane inside the pane. -/
def paneInner (w : ℂ) : ℝ := 1 - Real.smoothTransition (20 * ‖w‖ ^ 2 - 18)

/-- The weight of the plane outside the pane. -/
def paneOuter (w : ℂ) : ℝ := Real.smoothTransition (4 * ‖w‖ ^ 2 - 14)

/-- The radius of the shell, kept positive. -/
def paneRadius (w : ℂ) : ℝ := (1 - paneOuter w) * (2 - paneNorm w) + paneOuter w

/-- **The level** of a point of the plane: large inside the pane and negative outside it. -/
def paneLevel (w : ℂ) : ℝ :=
  (1 - paneInner w - paneOuter w) * (2 + Real.log (paneRadius w) / Real.log 2) +
    4 * paneInner w - 40 * paneOuter w

/-- **The cosine of the angle.** -/
def paneCos (w : ℂ) : ℝ := w.re / paneNorm w

/-- Nonnegative between the levels `0` and `2`. -/
def paneWindow (q : Slice) : ℝ := (‖q.1‖ ^ 2 - 1) * (49 / 16 - ‖q.1‖ ^ 2)

theorem contDiff_norm_sq' : ContDiff ℝ ∞ fun w : ℂ => ‖w‖ ^ 2 := contDiff_norm_sq ℝ

theorem contDiff_step (a b : ℝ) :
    ContDiff ℝ ∞ fun w : ℂ => Real.smoothTransition (a * ‖w‖ ^ 2 - b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_norm_sq').sub contDiff_const)

theorem paneNorm_sq_pos (w : ℂ) :
    0 < ‖w‖ ^ 2 + (1 - Real.smoothTransition (4 * ‖w‖ ^ 2 - 2)) := by
  rcases le_or_gt (‖w‖ ^ 2) (1 / 2) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    positivity
  · linarith [Real.smoothTransition.le_one (4 * ‖w‖ ^ 2 - 2)]

theorem paneNorm_pos (w : ℂ) : 0 < paneNorm w := Real.sqrt_pos.2 (paneNorm_sq_pos w)

theorem paneNorm_eq {w : ℂ} (hw : 7 / 8 ≤ ‖w‖) : paneNorm w = ‖w‖ := by
  rw [paneNorm, Real.smoothTransition.one_of_one_le (by nlinarith), sub_self, add_zero,
    Real.sqrt_sq (norm_nonneg w)]

theorem paneRadius_pos (w : ℂ) : 0 < paneRadius w := by
  have h0 := Real.smoothTransition.nonneg (4 * ‖w‖ ^ 2 - 14)
  have h1 := Real.smoothTransition.le_one (4 * ‖w‖ ^ 2 - 14)
  unfold paneRadius paneOuter
  rcases le_or_gt (15 / 4) (‖w‖ ^ 2) with h | h
  · rw [Real.smoothTransition.one_of_one_le (x := 4 * ‖w‖ ^ 2 - 14) (by linarith)]
    norm_num
  · have h2 : paneNorm w < 2 := by
      rw [paneNorm, Real.sqrt_lt' (by norm_num)]
      rcases le_or_gt (3 / 4) (‖w‖ ^ 2) with h' | h'
      · rw [Real.smoothTransition.one_of_one_le (by linarith)]; linarith
      · linarith [Real.smoothTransition.nonneg (4 * ‖w‖ ^ 2 - 2)]
    rcases h0.lt_or_eq with h' | h'
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) h'
    · rw [← h', sub_zero, one_mul, add_zero]; linarith

theorem contDiff_paneNorm : ContDiff ℝ ∞ paneNorm :=
  (contDiff_norm_sq'.add (contDiff_const.sub (contDiff_step 4 2))).sqrt
    fun w => (paneNorm_sq_pos w).ne'

theorem contDiff_paneLevel : ContDiff ℝ ∞ paneLevel := by
  have hi : ContDiff ℝ ∞ paneInner := contDiff_const.sub (contDiff_step 20 18)
  have ho : ContDiff ℝ ∞ paneOuter := contDiff_step 4 14
  have hr : ContDiff ℝ ∞ paneRadius :=
    ((contDiff_const.sub ho).mul (contDiff_const.sub contDiff_paneNorm)).add ho
  exact ((((contDiff_const.sub hi).sub ho).mul
    (contDiff_const.add ((hr.log fun w => (paneRadius_pos w).ne').div_const _))).add
      (contDiff_const.mul hi)).sub (contDiff_const.mul ho)

theorem contDiff_paneCos : ContDiff ℝ ∞ paneCos :=
  Complex.reCLM.contDiff.div contDiff_paneNorm fun w => (paneNorm_pos w).ne'

theorem contDiff_paneWindow : ContDiff ℝ ∞ paneWindow :=
  ((contDiff_norm_sq'.comp contDiff_fst).sub contDiff_const).mul
    (contDiff_const.sub (contDiff_norm_sq'.comp contDiff_fst))

theorem paneWindow_nonneg_iff {q : Slice} : 0 ≤ paneWindow q ↔ ‖q.1‖ ∈ Icc (1 : ℝ) (7 / 4) := by
  have h := norm_nonneg q.1
  refine ⟨fun h0 => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => mul_nonneg (by nlinarith) (by nlinarith)⟩
  · by_contra hc
    have h1 : ‖q.1‖ ^ 2 < 1 := by nlinarith [not_le.1 hc]
    exact absurd h0 (not_le.2 (mul_neg_of_neg_of_pos (by linarith) (by linarith)))
  · by_contra hc
    have h1 : 49 / 16 < ‖q.1‖ ^ 2 := by nlinarith [not_le.1 hc]
    exact absurd h0 (not_le.2 (mul_neg_of_pos_of_neg (by linarith) (by linarith)))

/-- The levels of the norms between `1` and `7/4`. -/
theorem paneLevel_eq {w : ℂ} (h1 : 39 / 40 ≤ ‖w‖) (h2 : ‖w‖ ≤ 37 / 20) :
    paneLevel w = 2 + Real.log (2 - ‖w‖) / Real.log 2 := by
  have hi : paneInner w = 0 := by
    rw [paneInner, Real.smoothTransition.one_of_one_le (by nlinarith), sub_self]
  have ho : paneOuter w = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith)
  rw [paneLevel, paneRadius, hi, ho, paneNorm_eq (by linarith)]
  simp

/-- The radius of the level is `2 - ‖w‖`. -/
theorem levelRadius_paneLevel {w : ℂ} (h1 : 39 / 40 ≤ ‖w‖) (h2 : ‖w‖ ≤ 37 / 20) :
    levelRadius 2 (paneLevel w) = 2 - ‖w‖ := by
  rw [paneLevel_eq h1 h2, levelRadius]
  rw [show (2 + Real.log (2 - ‖w‖) / Real.log 2 - 2) * Real.log 2 = Real.log (2 - ‖w‖) by
    have := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    field_simp; ring, Real.exp_log (by linarith)]

/-- **The levels between `0` and `2` come from the norms between `1` and `7/4` only.** -/
theorem norm_mem_of_paneLevel {w : ℂ} (h : paneLevel w ∈ Icc (0 : ℝ) 2) :
    ‖w‖ ∈ Icc (1 : ℝ) (7 / 4) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn := norm_nonneg w
  have hcomb : ∀ {s e c : ℝ}, s ∈ Icc (0 : ℝ) 1 → (2 < e → 2 < c → 2 < (1 - s) * e + c * s) ∧
      (e < 0 → c < 0 → (1 - s) * e + c * s < 0) := by
    intro s e c hs
    constructor <;> intro he hc <;> rcases hs.2.lt_or_eq with h1 | h1
    · nlinarith [mul_lt_mul_of_pos_left he (sub_pos.2 h1), mul_le_mul_of_nonneg_right hc.le hs.1]
    · subst h1; linarith
    · nlinarith [mul_lt_mul_of_pos_left he (sub_pos.2 h1), mul_le_mul_of_nonneg_right hc.le hs.1]
    · subst h1; linarith
  constructor <;> by_contra hc <;> rw [not_le] at hc
  · have ho : paneOuter w = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith)
    by_cases hs : ‖w‖ ^ 2 ≤ 9 / 10
    · have hi : paneInner w = 1 := by
        rw [paneInner, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
      rw [paneLevel, hi, ho] at h
      linarith [h.2]
    · have hw : 7 / 8 ≤ ‖w‖ := by nlinarith
      have he : 2 < 2 + Real.log (2 - ‖w‖) / Real.log 2 :=
        lt_add_of_pos_right _ (div_pos (Real.log_pos (by linarith)) hl)
      have hi : paneInner w ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
          sub_le_self _ (Real.smoothTransition.nonneg _)⟩
      have := (hcomb (c := 4) hi).1 he (by norm_num)
      rw [paneLevel, paneRadius, ho, paneNorm_eq hw] at h
      simp only [sub_zero, mul_zero, one_mul, add_zero] at h
      linarith [h.2]
  · have hi : paneInner w = 0 := by
      rw [paneInner, Real.smoothTransition.one_of_one_le (by nlinarith), sub_self]
    by_cases hs : 15 / 4 ≤ ‖w‖ ^ 2
    · have ho : paneOuter w = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      rw [paneLevel, hi, ho] at h
      linarith [h.1]
    · rw [paneLevel, hi] at h
      rcases le_or_gt (‖w‖ ^ 2) (7 / 2) with h' | h'
      · have ho : paneOuter w = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [paneRadius, ho, paneNorm_eq (by linarith)] at h
        simp only [sub_zero, one_mul, mul_zero, add_zero] at h
        have : Real.log (2 - ‖w‖) < Real.log (1 / 4) :=
          Real.log_lt_log (by nlinarith) (by linarith)
        rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at this
        have h5 : Real.log (2 - ‖w‖) / Real.log 2 < -2 := by
          rw [div_lt_iff₀ hl]; push_cast at this; linarith
        linarith [h.1]
      · have ho : paneOuter w ∈ Icc (0 : ℝ) 1 :=
          ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        have hw' : 187 / 100 < ‖w‖ := by nlinarith
        have hr : paneRadius w ≤ (2 - ‖w‖) + paneOuter w := by
          rw [paneRadius, paneNorm_eq (by linarith)]
          nlinarith [mul_nonneg ho.1 (show 0 ≤ 2 - ‖w‖ by nlinarith)]
        rcases le_or_gt (paneOuter w) (1 / 10) with hsm | hsm
        · have : Real.log (paneRadius w) < Real.log (1 / 4) :=
            Real.log_lt_log (paneRadius_pos w) (by linarith)
          rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at this
          have h5 : Real.log (paneRadius w) / Real.log 2 < -2 := by
            rw [div_lt_iff₀ hl]; push_cast at this; linarith
          nlinarith [h.1, mul_le_mul_of_nonneg_left h5.le (sub_nonneg.2 ho.2), ho.1]
        · have hr' : paneRadius w ≤ 1 := by
            rw [paneRadius, paneNorm_eq (by linarith)]
            nlinarith [mul_le_mul_of_nonneg_left (show 2 - ‖w‖ ≤ 1 by linarith) (sub_nonneg.2 ho.2)]
          have h6 : Real.log (paneRadius w) / Real.log 2 ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (paneRadius_pos w).le hr') hl.le
          nlinarith [h.1, mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 ho.2)]

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L) (i : Fin n)

/-- **The coordinates of the pane** over the `i`-th component. -/
def paneMap : ℂ × ℂ → EuclideanSpace ℝ (Fin 4) := Lasagna.TwistModel.sheetMap T.toSphere i (-1) id

/-- The point of the plane over the level `l` at the angle `t`. -/
def paneBase (l t : ℝ) : ℂ := ((2 - levelRadius 2 l : ℝ) : ℂ) * Complex.exp (t * Complex.I)

/-- The radius of the level `0`. -/
theorem levelRadius_two_zero : levelRadius 2 0 = 1 / 4 := by
  rw [levelRadius, show ((0 : ℝ) - 2) * Real.log 2 = -Real.log ((2 : ℝ) ^ 2) by
    rw [Real.log_pow]; push_cast; ring, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem levelRadius_mem {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 2) :
    levelRadius 2 l ∈ Icc (1 / 4 : ℝ) 1 := by
  exact ⟨levelRadius_two_zero ▸ (levelRadius_strictMono 2).monotone hl.1,
    levelRadius_self 2 ▸ (levelRadius_strictMono 2).monotone hl.2⟩

theorem norm_paneBase {l : ℝ} (hl : levelRadius 2 l ≤ 2) (t : ℝ) :
    ‖paneBase l t‖ = 2 - levelRadius 2 l := by
  rw [paneBase, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

theorem paneLevel_paneBase {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 2) (t : ℝ) :
    paneLevel (paneBase l t) = l := by
  obtain ⟨h1, h2⟩ := levelRadius_mem hl
  have hn := norm_paneBase (l := l) (by linarith) t
  rw [paneLevel_eq (by linarith) (by linarith), hn, sub_sub_cancel, levelRadius, Real.log_exp,
    mul_div_assoc, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', mul_one]
  ring

theorem paneCos_paneBase {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 2) (t : ℝ) :
    paneCos (paneBase l t) = Real.cos t := by
  obtain ⟨h1, h2⟩ := levelRadius_mem hl
  have hn := norm_paneBase (l := l) (by linarith) t
  rw [paneCos, paneNorm_eq (by linarith), hn, paneBase, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, mul_div_cancel_left₀ _ (by linarith)]

theorem exists_paneBase_eq {w : ℂ} (hw : ‖w‖ ∈ Icc (1 : ℝ) (7 / 4)) :
    ∃ l ∈ Icc (0 : ℝ) 2, ∃ t, paneBase l t = w := by
  obtain ⟨h1, h2⟩ := hw
  have hr := levelRadius_paneLevel (w := w) (by linarith) (by linarith)
  refine ⟨paneLevel w, ?_, Complex.arg w, ?_⟩
  · have h0 := levelRadius_mem (left_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 2))
    refine ⟨(levelRadius_strictMono 2).le_iff_le.1 ?_, (levelRadius_strictMono 2).le_iff_le.1 ?_⟩
    · rw [hr, levelRadius_two_zero]; linarith
    · rw [hr, levelRadius_self]; linarith
  · rw [paneBase, hr, sub_sub_cancel, Complex.norm_mul_exp_arg_mul_I]

/-- **The pane in the coordinates of the shell.** -/
theorem paneMap_paneBase {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 2) (t : ℝ) (z : ℂ) :
    paneMap T i (paneBase l t, z) =
      Lasagna.shellMap T.toSphere i (levelRadius 2 l, t, z) := by
  obtain ⟨h1, h2⟩ := levelRadius_mem hl
  have hn := norm_paneBase (l := l) (by linarith) t
  have hw : (Lasagna.TwistModel.spin (-1) (paneBase l t)) = paneBase l t := by
    rw [Lasagna.TwistModel.spin_apply]; apply Complex.ext <;> simp
  rw [paneMap, Lasagna.TwistModel.sheetMap, hw, id_eq, Lasagna.radialTube, hn, sub_sub_cancel,
    Lasagna.shellMap, Lasagna.BraidShell.chart]
  congr 2
  have hpos : (0 : ℝ) < 2 - levelRadius 2 l := by linarith
  rw [paneBase, Complex.arg_real_mul _ hpos, Complex.arg_exp_mul_I]
  exact T.toSphere.apply_eq_iff.2 ⟨rfl, rfl, -toIocDiv Real.two_pi_pos (-Real.pi) t, by
    rw [toIocMod, zsmul_eq_mul]; push_cast; ring⟩

end FoamCat.KirbyColour

end
