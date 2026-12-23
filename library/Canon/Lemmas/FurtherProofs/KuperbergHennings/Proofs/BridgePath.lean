/-
Loops in the page which run up along a vertical line and back from below along its image.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.UnderArc

/-!
# The loops of the one-bridge position

While the page of the open book of a pure braid turns once, every slot can leave its place: it runs
up along the vertical line above it, down again far below the box of the braid, waits there until
the braid has been performed, and comes back along the image under the monodromy of a parallel line.
During the turn the slots stay at different points, so these loops of configurations belong to the
same closed braid.

## Main definitions

* `FurtherProofs.KuperbergHennings.reach n k`: how far the slot `k` moves up and down.
* `FurtherProofs.KuperbergHennings.offset d k`: the loop of the slot `k` before the monodromy.
* `FurtherProofs.KuperbergHennings.slotPath w κ d s k`: the loops, for `s` from `0` to `1`.

## Main results

* `slotPath_of_sin_nonneg`, `slotPath_of_cos_nonpos`, `slotPath_of_sin_nonpos`: the parts of the
  loops.
* `contDiff_slotPath`: the loops are smooth.
-/

open scoped ContDiff Topology
open Complex (I)
open Filter Set DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev.BookValue
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-! ### Periodic extensions -/

/-- The representative of an angle in the first turn. -/
def firstTurn (u : ℝ) : ℝ :=
  u - ⌊u / (2 * Real.pi)⌋ * (2 * Real.pi)

theorem firstTurn_mem (u : ℝ) : firstTurn u ∈ Ico 0 (2 * Real.pi) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 := (le_div_iff₀ hpi).1 (Int.floor_le (u / (2 * Real.pi)))
  have h2 := (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one (u / (2 * Real.pi)))
  constructor <;> simp only [firstTurn] <;> linarith

theorem firstTurn_add_two_pi (u : ℝ) : firstTurn (u + 2 * Real.pi) = firstTurn u := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  simp only [firstTurn, add_div, div_self hpi, Int.floor_add_one]
  push_cast
  ring

theorem firstTurn_eq_iff {u θ : ℝ} (m : ℤ) (h : θ ∈ Ico 0 (2 * Real.pi))
    (e : u = θ + m * (2 * Real.pi)) : firstTurn u = θ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : ⌊u / (2 * Real.pi)⌋ = m := by
    rw [Int.floor_eq_iff, le_div_iff₀ hpi, div_lt_iff₀ hpi, e]
    constructor <;> linarith [h.1, h.2]
  rw [firstTurn, h1, e]
  ring

theorem sin_firstTurn (u : ℝ) : Real.sin (firstTurn u) = Real.sin u :=
  Real.sin_sub_int_mul_two_pi u _

theorem cos_firstTurn (u : ℝ) : Real.cos (firstTurn u) = Real.cos u :=
  Real.cos_sub_int_mul_two_pi u _

/-- A smooth function which fits together with itself near the end of the first turn has a smooth
periodic extension. -/
theorem contDiff_comp_firstTurn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E × ℝ → F} (hG : ContDiff ℝ ∞ G) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi)
    (h : ∀ e θ, -δ < θ → θ < 0 → G (e, θ + 2 * Real.pi) = G (e, θ)) :
    ContDiff ℝ ∞ fun x : E × ℝ => G (x.1, firstTurn x.2) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  set m := ⌊x₀.2 / (2 * Real.pi)⌋ with hm
  have hsm : ContDiff ℝ ∞ fun x : E × ℝ => G (x.1, x.2 - m * (2 * Real.pi)) :=
    hG.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  refine hsm.contDiffAt.congr_of_eventuallyEq ?_
  have h0 := firstTurn_mem x₀.2
  rw [firstTurn, ← hm] at h0
  have hc : ContinuousAt (fun x : E × ℝ => x.2 - m * (2 * Real.pi)) x₀ := by fun_prop
  filter_upwards [hc.eventually_const_lt (show -δ < x₀.2 - m * (2 * Real.pi) by linarith [h0.1]),
    hc.eventually_lt_const h0.2] with x hx₁ hx₂
  rcases le_or_gt 0 (x.2 - m * (2 * Real.pi)) with h1 | h1
  · rw [firstTurn_eq_iff m ⟨h1, hx₂⟩ (by ring)]
  · rw [firstTurn_eq_iff (m - 1) (θ := x.2 - m * (2 * Real.pi) + 2 * Real.pi)
      ⟨by linarith, by linarith⟩ (by push_cast; ring), h _ _ hx₁ h1]

/-! ### The loops before the monodromy -/

/-- How far the slot `k` of `n` slots moves up and down: the slots nearer to the axis move less. -/
def reach (n : ℕ) (k : Fin n) : ℝ :=
  8 ^ (n - k.val)

/-- The height of the sine below which a loop changes from one line to the other. -/
def margin (n : ℕ) : ℝ :=
  (60 * 8 ^ n)⁻¹

/-- The side of a loop: `0` above and `1` below. -/
def side (n : ℕ) (u : ℝ) : ℝ :=
  smoothTransition ((1 - Real.sin u / margin n) / 2)

variable {n : ℕ}

theorem margin_pos : 0 < margin n := by
  rw [margin]
  positivity

theorem reach_pos (k : Fin n) : 0 < reach n k := by
  rw [reach]
  positivity

theorem eight_le_reach (k : Fin n) : 8 ≤ reach n k :=
  le_self_pow₀ (by norm_num) (by omega)

theorem reach_mul_margin_le (k : Fin n) : reach n k * margin n ≤ 1 / 60 := by
  have h1 : reach n k ≤ 8 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  rw [margin, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith

theorem margin_le : margin n ≤ 1 / 60 := by
  rw [margin, inv_le_comm₀ (by positivity) (by norm_num)]
  have h : (1 : ℝ) ≤ 8 ^ n := one_le_pow₀ (by norm_num)
  linarith

theorem side_mem (u : ℝ) : side n u ∈ Icc 0 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem side_of_le {u : ℝ} (h : margin n ≤ Real.sin u) : side n u = 0 :=
  smoothTransition.zero_of_nonpos (by linarith [(one_le_div (margin_pos (n := n))).2 h])

theorem side_of_ge {u : ℝ} (h : Real.sin u ≤ -margin n) : side n u = 1 := by
  refine smoothTransition.one_of_one_le ?_
  have : Real.sin u / margin n ≤ -1 := (div_le_iff₀ margin_pos).2 (by linarith)
  linarith

theorem contDiff_side : ContDiff ℝ ∞ (side n) :=
  smoothTransition.contDiff.comp ((contDiff_const.sub (Real.contDiff_sin.div_const _)).div_const _)

/-- **The loop of the slot `k` before the monodromy**: up and down along the vertical line through
the slot and along the line at the distance `d`. -/
def offset (d : ℝ) (k : Fin n) (u : ℝ) : ℂ :=
  ((d * side n u : ℝ) : ℂ) + (reach n k * Real.sin u : ℝ) * I

theorem offset_re (d : ℝ) (k : Fin n) (u : ℝ) : (offset d k u).re = d * side n u := by
  simp [offset]

theorem offset_im (d : ℝ) (k : Fin n) (u : ℝ) : (offset d k u).im = reach n k * Real.sin u := by
  rw [offset, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
    zero_add]

theorem contDiff_offset (d : ℝ) (k : Fin n) : ContDiff ℝ ∞ (offset d k) :=
  contDiff_column (contDiff_const.mul contDiff_side) (contDiff_const.mul Real.contDiff_sin)

theorem offset_congr (d : ℝ) (k : Fin n) {u v : ℝ} (h : Real.sin u = Real.sin v) :
    offset d k u = offset d k v := by
  simp only [offset, side, h]

/-- Near its start a loop does not rise much. -/
theorem abs_offset_im_le (d : ℝ) (k : Fin n) {u : ℝ} (hs : |Real.sin u| ≤ 2 * margin n) :
    |(offset d k u).im| ≤ 1 / 30 := by
  have h1 := mul_le_mul_of_nonneg_left hs (reach_pos k).le
  rw [offset_im, abs_mul, abs_of_pos (reach_pos k)]
  linarith [reach_mul_margin_le k]

/-- Near the start of a loop the slot is near its place. -/
theorem norm_offset_le {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) (k : Fin n) {u : ℝ}
    (hs : |Real.sin u| ≤ 2 * margin n) : ‖offset d k u‖ ≤ 1 / 15 := by
  have h1 := abs_offset_im_le d k hs
  have h2 := mul_le_mul_of_nonneg_left (side_mem (n := n) u).2 hd
  have h3 := mul_nonneg hd (side_mem (n := n) u).1
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [offset_re, abs_of_nonneg h3]
  linarith

/-- Far from its start a loop is outside the box of the braid. -/
theorem one_le_abs_offset_im (d : ℝ) (k : Fin n) {u : ℝ} (hs : 1 / 8 ≤ |Real.sin u|) :
    1 ≤ |(offset d k u).im| := by
  rw [offset_im, abs_mul, abs_of_pos (reach_pos k)]
  nlinarith [eight_le_reach k]

/-! ### The loops -/

variable (w : List (Fin (n - 1) × Bool)) (κ : Fin n → ℤ) (d : ℝ)

/-- The part of the braid which has been performed: the braid is performed while all slots are below
its box. -/
def progress (u : ℝ) : ℝ :=
  smoothTransition (u - 3 * Real.pi / 2 + 1 / 2)

/-- The loops during the first turn. -/
def slotArc (k : Fin n) (x : ℝ × ℝ) : ℂ :=
  pageFlow w κ (progress x.2) (k.val + smoothTransition x.1 * offset d k x.2)

/-- **The loops of the slots.**  For `s = 0` the slots follow the strands of the braid; for `s = 1`
they run up and down along the vertical lines before the braid is performed and come back after it.
-/
def slotPath (s : ℝ) (k : Fin n) (u : ℝ) : ℂ :=
  slotArc w κ d k (s, firstTurn u)

variable {w κ d}

theorem contDiff_slotArc (k : Fin n) : ContDiff ℝ ∞ (slotArc w κ d k) :=
  contDiff_pageFlow (smoothTransition.contDiff.comp
      ((contDiff_snd.sub contDiff_const).add contDiff_const))
    (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp
      (smoothTransition.contDiff.comp contDiff_fst)).mul ((contDiff_offset d k).comp contDiff_snd)))

theorem pageFlow_one_of_near (hw : Braid.strandPerm w = 1) (k : Fin n) {o : ℂ}
    (ho : ‖o‖ ≤ 1 / 15) : pageFlow w κ 1 (k.val + o) = k.val + o := by
  rw [pageFlow_one]
  exact framedMonodromy_of_near κ hw (k := k) (by simpa using ho)

/-- The loops are smooth. -/
theorem contDiff_slotPath (hw : Braid.strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30)
    (k : Fin n) : ContDiff ℝ ∞ fun x : ℝ × ℝ => slotPath w κ d x.1 k x.2 := by
  have hε := margin_pos (n := n)
  have hε' := margin_le (n := n)
  have hpi := Real.pi_gt_three
  refine contDiff_comp_firstTurn (contDiff_slotArc k) hε (by linarith) fun s θ h1 h2 => ?_
  have h3 : |Real.sin θ| ≤ 2 * margin n := by
    refine (Real.abs_sin_le_abs).trans ?_
    rw [abs_of_neg h2]
    linarith
  have h5 : ‖(smoothTransition s : ℂ) * offset d k θ‖ ≤ 1 / 15 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (smoothTransition.nonneg s)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one s)).trans
      (norm_offset_le hd hd' k h3)
  simp only [slotArc, progress]
  rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.zero_of_nonpos
    (x := θ - 3 * Real.pi / 2 + 1 / 2) (by linarith), offset_congr d k (Real.sin_add_two_pi θ),
    pageFlow_one_of_near hw k h5, pageFlow_zero]

theorem slotPath_add_two_pi (s : ℝ) (k : Fin n) (u : ℝ) :
    slotPath w κ d s k (u + 2 * Real.pi) = slotPath w κ d s k u := by
  rw [slotPath, firstTurn_add_two_pi, slotPath]

theorem slotPath_one_eq (k : Fin n) (u : ℝ) : slotPath w κ d 1 k u =
    pageFlow w κ (progress (firstTurn u)) (k.val + offset d k u) := by
  rw [slotPath, slotArc, smoothTransition.one_of_one_le (x := (1, firstTurn u).1) le_rfl,
    Complex.ofReal_one, one_mul, offset_congr d k (sin_firstTurn u)]

/-- While the braid is performed, the loops are below its box. -/
theorem pageFlow_offset_of_near (t : ℝ) (k : Fin n) {u : ℝ}
    (h : |firstTurn u - 3 * Real.pi / 2| ≤ 1 / 2) :
    pageFlow w κ t (k.val + offset d k u) = k.val + offset d k u := by
  refine pageFlow_of_one_le ?_
  rw [Complex.add_im, Complex.natCast_im, zero_add]
  refine one_le_abs_offset_im d k ?_
  have h1 := Real.one_sub_sq_div_two_le_cos (x := firstTurn u - 3 * Real.pi / 2)
  have h2 : (firstTurn u - 3 * Real.pi / 2) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (abs_le.1 h).1
    (abs_le.1 h).2
  have h3 : Real.cos (firstTurn u - 3 * Real.pi / 2) = -Real.sin u := by
    rw [show firstTurn u - 3 * Real.pi / 2 = firstTurn u + Real.pi / 2 - 2 * Real.pi by ring,
      Real.cos_sub_two_pi, Real.cos_add_pi_div_two, sin_firstTurn]
  rw [h3] at h1
  exact le_trans (by linarith) (neg_le_abs _)

/-- Before the braid is performed the loops are on the vertical lines. -/
theorem slotPath_of_firstTurn_le (k : Fin n) {u : ℝ} (h : firstTurn u ≤ 3 * Real.pi / 2 + 1 / 2) :
    slotPath w κ d 1 k u = k.val + offset d k u := by
  rw [slotPath_one_eq]
  rcases le_total (firstTurn u) (3 * Real.pi / 2 - 1 / 2) with h1 | h1
  · rw [progress, smoothTransition.zero_of_nonpos (by linarith), pageFlow_zero]
  · exact pageFlow_offset_of_near _ k (abs_le.2 ⟨by linarith, by linarith⟩)

/-- On the upper side a loop is not changed by the braid. -/
theorem slotPath_of_sin_nonneg (k : Fin n) {u : ℝ} (h : 0 ≤ Real.sin u) :
    slotPath w κ d 1 k u = k.val + offset d k u := by
  have h0 := firstTurn_mem u
  refine slotPath_of_firstTurn_le k ?_
  by_contra hcon
  have := Real.sin_neg_of_neg_of_neg_pi_lt (x := firstTurn u - 2 * Real.pi)
    (by linarith [h0.2]) (by linarith [not_le.1 hcon, Real.pi_pos])
  rw [Real.sin_sub_two_pi, sin_firstTurn] at this
  linarith

/-- On the far side of the axis a loop is not changed by the braid. -/
theorem slotPath_of_cos_nonpos (k : Fin n) {u : ℝ} (h : Real.cos u ≤ 0) :
    slotPath w κ d 1 k u = k.val + offset d k u := by
  have h0 := firstTurn_mem u
  refine slotPath_of_firstTurn_le k ?_
  by_contra hcon
  have := Real.cos_pos_of_mem_Ioo (x := firstTurn u - 2 * Real.pi)
    ⟨by linarith [not_le.1 hcon], by linarith [h0.2, Real.pi_pos]⟩
  rw [Real.cos_sub_two_pi, cos_firstTurn] at this
  linarith

/-- The way back is the image of a loop under the monodromy. -/
theorem slotPath_of_sin_nonpos (hw : Braid.strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30)
    (k : Fin n) {u : ℝ} (h : Real.sin u ≤ 0) (hc : 0 ≤ Real.cos u) :
    slotPath w κ d 1 k u = pageFlow w κ 1 (k.val + offset d k u) := by
  have h0 := firstTurn_mem u
  have hpi := Real.pi_gt_three
  rcases eq_or_lt_of_le h0.1 with h1 | h1
  · have hs : Real.sin u = 0 := by rw [← sin_firstTurn, ← h1, Real.sin_zero]
    rw [slotPath_of_sin_nonneg k hs.ge, pageFlow_one_of_near hw k (norm_offset_le hd hd' k
      (by rw [hs, abs_zero]; linarith [margin_pos (n := n)]))]
  · have h2 : 3 * Real.pi / 2 ≤ firstTurn u := by
      by_contra hcon
      rcases lt_or_ge (firstTurn u) Real.pi with h2 | h2
      · have := Real.sin_pos_of_pos_of_lt_pi h1 h2
        rw [sin_firstTurn] at this
        linarith
      · have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := firstTurn u) (by linarith)
          (by linarith [not_le.1 hcon])
        rw [cos_firstTurn] at this
        linarith
    rcases le_total (3 * Real.pi / 2 + 1 / 2) (firstTurn u) with h3 | h3
    · rw [slotPath_one_eq, progress, smoothTransition.one_of_one_le (by linarith)]
    · rw [slotPath_of_firstTurn_le k h3, pageFlow_offset_of_near 1 k
        (abs_le.2 ⟨by linarith, by linarith⟩)]

end FurtherProofs.KuperbergHennings

end
