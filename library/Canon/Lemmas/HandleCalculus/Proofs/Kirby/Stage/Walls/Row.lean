/-
The fan of segments from a left hole to the rim.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Regions
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Walls.Fan
import Canon.Other.Proofs.Lemmas.Analysis.SimpleZeroRatio
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The fan of a row

From the centre of a left hole the segments to the rim are a fan in the level over that hole alone
for every angle, and in the level of the column for the angles near zero, where they stay in the
closed strip of the row.

## Main definitions

* `HandleCalculus.Calculus.bumpFactor`: the factor of a hole.
* `HandleCalculus.Calculus.rowFan`: the fan.
* `HandleCalculus.Calculus.rowBand`: the closed strip of the row.

## Main results

* `HandleCalculus.Calculus.rowFan_isValid`: the fan in the column level.
* `HandleCalculus.Calculus.rowFan_isValid_single`: the fan in the level over one hole.
* `HandleCalculus.Calculus.mem_rowBand`: the segments near the middle stay in the strip.
-/

noncomputable section

open Set Metric Function Filter Module
open scoped Manifold ContDiff Topology
open Kirby (secondCoord firstCoord)
open HandleCalculus.HollowCut (bump cutFun IsCutData)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- One less the bump, at the square of the distance, is a positive multiple of the distance from
the edge of the hole. -/
theorem exists_bumpFactor (k : ℕ) : ∃ u : ℝ → ℝ, ∀ x, 0 < x → ContDiffAt ℝ ∞ u x ∧ 0 < u x ∧
    1 - bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (x ^ 2) = (x - holeRadius k / 2) * u x := by
  have hr := (holeRadius_mem k).1
  set μ := holeRadius k ^ 2 / 4 with hμ
  set ν := holeRadius k ^ 2
  have hlt : μ < ν := by simp only [μ, ν]; nlinarith
  have hp := isHoleProfile_bump (μ := μ) (ν := ν) (by positivity) hlt
  set f : ℝ → ℝ := fun x => 1 - bump μ ν (x ^ 2)
  set g : ℝ → ℝ := fun x => x - holeRadius k / 2
  have hs : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hf : ContDiff ℝ ∞ f := contDiff_const.sub (HollowCut.contDiff_bump.comp (contDiff_id.pow 2))
  have hsq : (holeRadius k / 2) ^ 2 = μ := by rw [hμ]; ring
  obtain ⟨u, hu, hpos, he⟩ := Canon.exists_pos_ratio hs hf.contDiffOn
    (k := g) ((contDiff_id.sub contDiff_const).contDiffOn)
    (fun x (hx : 0 < x) (hne : x - holeRadius k / 2 ≠ 0) => by
      rcases lt_or_gt_of_ne hne with h | h
      · refine div_pos_of_neg_of_neg (sub_neg.2 (HollowCut.one_lt_bump hlt ?_)) h
        rw [← hsq]
        exact pow_lt_pow_left₀ (by linarith) hx.le two_ne_zero
      · refine div_pos (sub_pos.2 (hp.lt_one _ ?_)) h
        rw [← hsq]
        exact pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)
    fun x _ hx => by
      obtain rfl : x = holeRadius k / 2 := by
        have : x - holeRadius k / 2 = 0 := hx
        linarith
      have hg : deriv g (holeRadius k / 2) = 1 :=
        ((hasDerivAt_id _).sub_const _).deriv
      have hd : HasDerivAt f (-(-((ν - μ)⁻¹ ^ 2 * bump μ ν μ) * (2 * (holeRadius k / 2))))
          (holeRadius k / 2) := by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * (holeRadius k / 2)) (holeRadius k / 2) := by
          simpa using hasDerivAt_pow 2 (holeRadius k / 2)
        have h2 : HasDerivAt (bump μ ν) (-((ν - μ)⁻¹ ^ 2 * bump μ ν μ)) μ :=
          HollowCut.hasDerivAt_bump
        exact ((h2.comp_of_eq (holeRadius k / 2) h1 hsq.symm).const_sub 1).congr_deriv (by ring)
      refine ⟨by simp [f, hsq, HollowCut.bump_self hlt], ?_⟩
      rw [hg, div_one, hd.deriv, HollowCut.bump_self hlt]
      have : 0 < (ν - μ)⁻¹ ^ 2 := pow_pos (inv_pos.2 (sub_pos.2 hlt)) 2
      nlinarith
  exact ⟨u, fun x hx => ⟨hu.contDiffAt (hs.mem_nhds hx), hpos x hx,
    by rw [mul_comm]; exact (he x hx).symm⟩⟩

/-- The factor of a hole. -/
def bumpFactor (k : ℕ) : ℝ → ℝ := (exists_bumpFactor k).choose

/-- The properties of the factor of a hole. -/
theorem bumpFactor_spec {k : ℕ} {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (bumpFactor k) x ∧ 0 < bumpFactor k x ∧
      1 - bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (x ^ 2) =
        (x - holeRadius k / 2) * bumpFactor k x :=
  (exists_bumpFactor k).choose_spec x hx

variable {k n : ℕ} {c : Fin n → ℂ} (l : Fin k)

/-- The inner product of the centre with the direction. -/
def rowSlope (θ : ℝ) : ℝ := Real.cos θ / 8 - rowHeight k l * Real.sin θ

/-- The root in the distance of the rim. -/
def rowRoot (θ : ℝ) : ℝ := √(rowSlope l θ ^ 2 + (15 / 64 - rowHeight k l ^ 2))

/-- The segments from the left hole of a row to the rim, by the angle from the one along the
row. -/
def rowFan : Fan where
  centre := rowCentre k l
  dir := -1
  near _ := holeRadius k / 2
  far θ := -rowSlope l θ + rowRoot l θ
  factor z := bumpFactor k z.1 * (z.1 + rowSlope l z.2 + rowRoot l z.2)

/-- The bounds of the row. -/
theorem rowHeight_bounds : |rowHeight k l| < 1 / 8 ∧ rowHeight k l ^ 2 < 1 / 64 := by
  have h1 := abs_rowHeight_le l
  have h2 := (rowGap_mem k).1
  refine ⟨by linarith, ?_⟩
  rw [← sq_abs]
  nlinarith [abs_nonneg (rowHeight k l)]

/-- The bounds of slope and root. -/
theorem rowSlope_bounds (θ : ℝ) :
    |rowSlope l θ| ≤ 1 / 4 ∧ |rowSlope l θ| + holeRadius k < rowRoot l θ ∧
      rowRoot l θ ≤ 3 / 5 ∧ rowRoot l θ ^ 2 = rowSlope l θ ^ 2 + (15 / 64 - rowHeight k l ^ 2) := by
  obtain ⟨hh, hh2⟩ := rowHeight_bounds l
  obtain ⟨hr0, hr1⟩ := holeRadius_mem k
  have h1 : |rowSlope l θ| ≤ 1 / 4 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_mul]
    have := mul_le_mul hh.le (Real.abs_sin_le_one θ) (abs_nonneg _) (by norm_num)
    have := Real.abs_cos_le_one θ
    norm_num
    linarith
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h2
  have h3 : 0 ≤ rowSlope l θ ^ 2 + (15 / 64 - rowHeight k l ^ 2) := by nlinarith
  refine ⟨h1, Real.lt_sqrt_of_sq_lt ?_, (Real.sqrt_le_left (by norm_num)).2 (by nlinarith),
    Real.sq_sqrt h3⟩
  nlinarith [sq_abs (rowSlope l θ), abs_nonneg (rowSlope l θ)]

/-- The distance of the rim is between the radius of a hole and one. -/
theorem rowFar_mem (θ : ℝ) :
    holeRadius k / 2 < (rowFan l).far θ ∧ (rowFan l).far θ < 1 := by
  obtain ⟨h1, h2, h3, -⟩ := rowSlope_bounds l θ
  have := (holeRadius_mem k).1
  simp only [rowFan]
  constructor <;> linarith [abs_le.1 h1, le_abs_self (rowSlope l θ)]

/-- The coordinates of a point of a segment. -/
theorem rowFan_coords (s θ : ℝ) :
    ((rowFan l).centre + s • (rowFan l).ray θ).re = -(1 / 8) - s * Real.cos θ ∧
      ((rowFan l).centre + s • (rowFan l).ray θ).im = rowHeight k l - s * Real.sin θ := by
  simp [rowFan, Fan.ray, rowCentre, Complex.exp_re, Complex.exp_im]
  constructor <;> ring

/-- Their squared norm. -/
theorem rowFan_norm_sq (s θ : ℝ) : (1 / 2) ^ 2 - ‖(rowFan l).centre + s • (rowFan l).ray θ‖ ^ 2 =
    ((rowFan l).far θ - s) * (s + rowSlope l θ + rowRoot l θ) := by
  obtain ⟨hre, him⟩ := rowFan_coords l s θ
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have h1 := (rowSlope_bounds l θ).2.2.2
  have h2 : rowSlope l θ = Real.cos θ / 8 - rowHeight k l * Real.sin θ := rfl
  simp only [rowFan]
  linear_combination (2 * s) * h2 - h1 - s ^ 2 * Real.sin_sq_add_cos_sq θ

/-- **The fan is valid** where the other holes vanish on it. -/
theorem rowFan_isValid_of {Θ : Set ℝ} (hΘ : IsOpen Θ)
    (hone : ∀ θ ∈ Θ, ∀ s, holeRadius k / 2 ≤ s → s ≤ (rowFan l).far θ →
      1 - ∑ i, bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2)
          (‖(rowFan l).centre + s • (rowFan l).ray θ - c i‖ ^ 2) =
        1 - bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (s ^ 2)) :
    (rowFan l).IsValid k c Θ := by
  have hr := (holeRadius_mem k).1
  have hslope : ContDiff ℝ ∞ (rowSlope l) :=
    (Real.contDiff_cos.div_const 8).sub (contDiff_const.mul Real.contDiff_sin)
  have hroot : ∀ θ, ContDiffAt ℝ ∞ (rowRoot l) θ := fun θ =>
    ((hslope.contDiffAt.pow 2).add contDiffAt_const).sqrt (by
      have := (rowSlope_bounds l θ).2.2.2
      have h2 := (rowSlope_bounds l θ).2.1
      have : 0 < rowRoot l θ := by linarith [abs_nonneg (rowSlope l θ)]
      nlinarith)
  refine ⟨by simp [rowFan], hΘ, fun θ _ => by simp [rowFan, hr], fun θ _ => (rowFar_mem l θ).1,
    fun θ _ => contDiffAt_const, fun θ _ => hslope.neg.contDiffAt.add (hroot θ),
    fun θ hθ s hs => ?_⟩
  have hs0 : 0 < s := by
    have : holeRadius k / 2 ≤ s := hs.1
    linarith
  obtain ⟨hu, hupos, hue⟩ := bumpFactor_spec (k := k) hs0
  obtain ⟨-, h2, -, -⟩ := rowSlope_bounds l θ
  refine ⟨?_, mul_pos hupos (by linarith [neg_abs_le (rowSlope l θ)]), ?_⟩
  · exact (ContDiffAt.comp (g := bumpFactor k) (f := fun z : ℝ × ℝ => z.1) (s, θ) hu
      contDiffAt_fst).mul ((contDiffAt_fst.add (hslope.contDiffAt.comp (s, θ) contDiffAt_snd)).add
        (ContDiffAt.comp (g := rowRoot l) (f := fun z : ℝ × ℝ => z.2) (s, θ) (hroot θ)
          contDiffAt_snd))
  · rw [planarCut, hone θ hθ s hs.1 hs.2, hue, rowFan_norm_sq]
    simp only [rowFan]
    ring

/-- The closed strip of a row. -/
def rowBand : Set ℂ := {w | w.re ≤ -(5 / 64) ∧ |w.im - rowHeight k l| ≤ rowGap k / 4}

/-- Angles of the collar of a row. -/
def rowAngles (k : ℕ) : Set ℝ := Ioo (-(rowGap k / 4)) (rowGap k / 4)

/-- The segments near the middle stay in the strip, and are above the row exactly for negative
angles. -/
theorem mem_rowBand {θ s : ℝ} (hθ : θ ∈ rowAngles k)
    (hs : s ∈ Icc (holeRadius k / 2) ((rowFan l).far θ)) :
    (rowFan l).centre + s • (rowFan l).ray θ ∈ rowBand l ∧
      (rowHeight k l < ((rowFan l).centre + s • (rowFan l).ray θ).im ↔ θ < 0) := by
  obtain ⟨hre, him⟩ := rowFan_coords l s θ
  obtain ⟨h0, h1⟩ := rowGap_mem k
  have hr := (holeRadius_mem k).1
  have hs0 : 0 < s := by linarith [hs.1]
  have hs1 : s ≤ 1 := hs.2.trans (rowFar_mem l θ).2.le
  obtain ⟨hθ1, hθ2⟩ := hθ
  have hpi := Real.pi_gt_three
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hre]
    nlinarith
  · rw [him, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hs0]
    calc s * |Real.sin θ| ≤ 1 * |θ| :=
          mul_le_mul hs1 Real.abs_sin_le_abs (abs_nonneg _) zero_le_one
      _ ≤ rowGap k / 4 := by rw [one_mul, abs_le]; constructor <;> linarith
  · rw [him]
    constructor
    · intro h
      by_contra hc
      have := Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.1 hc) (by linarith)
      nlinarith
    · intro h
      have := Real.sin_neg_of_neg_of_neg_pi_lt h (by linarith)
      nlinarith

/-- Points of the strip of a row are off the holes of the other rows. -/
theorem lt_norm_sub_of_mem_rowBand {w : ℂ} (hw : w ∈ rowBand l) {l' : Fin k} (h : l' ≠ l) :
    holeRadius k < ‖w - rowCentre k l'‖ := by
  have h1 := rowGap_le_abs_sub h
  have h2 := Complex.abs_im_le_norm (w - rowCentre k l')
  have h3 : (w - rowCentre k l').im = w.im - rowHeight k l' := rfl
  have h4 := abs_sub_abs_le_abs_sub (rowHeight k l' - rowHeight k l) (w.im - rowHeight k l)
  rw [sub_sub_sub_cancel_right, abs_sub_comm (rowHeight k l') w.im] at h4
  rw [h3] at h2
  have h8 : holeRadius k = rowGap k / 8 := rfl
  linarith [hw.2, (rowGap_mem k).1]

/-- **The fan in the column level.** -/
theorem rowFan_isValid : (rowFan l).IsValid k (rowCentre k) (rowAngles k) := by
  refine rowFan_isValid_of l isOpen_Ioo fun θ hθ s hs1 hs2 => ?_
  have hw := (mem_rowBand l hθ ⟨hs1, hs2⟩).1
  rw [Finset.sum_eq_single l (fun l' _ hl' => HollowCut.bump_eq_zero
    (pow_le_pow_left₀ (holeRadius_mem k).1.le (lt_norm_sub_of_mem_rowBand l hw hl').le 2))
    (by simp)]
  have hd : ‖(rowFan l).centre + s • (rowFan l).ray θ - rowCentre k l‖ = s := by
    rw [show (rowFan l).centre = rowCentre k l from rfl, add_sub_cancel_left, norm_smul,
      Fan.norm_ray _ (by simp [rowFan]), mul_one,
      Real.norm_of_nonneg (by linarith [(holeRadius_mem k).1])]
  rw [hd]

/-- **The fan in the level over its hole alone**, for every angle. -/
theorem rowFan_isValid_single :
    (rowFan l).IsValid k (fun _ : Fin 1 => rowCentre k l) univ := by
  refine rowFan_isValid_of l isOpen_univ fun θ _ s hs1 _ => ?_
  rw [Fin.sum_univ_one, show (rowFan l).centre = rowCentre k l from rfl, add_sub_cancel_left,
    norm_smul, Fan.norm_ray _ (by simp [rowFan]), mul_one,
    Real.norm_of_nonneg (by linarith [(holeRadius_mem k).1])]

/-- A point of a level over the holes that lies on the line of a segment is on the segment. -/
theorem mem_Icc_of_level (h : IsCutData c (holeRadius k / 4) (holeRadius k ^ 2 / 4)
    (holeRadius k ^ 2) (1 / 2)) {i : Fin n} (hi : c i = rowCentre k l) {p : E4}
    (hp : columnCut k c p = 0) {θ s : ℝ} (hs : 0 ≤ s)
    (hw : secondCoord p = (rowFan l).centre + s • (rowFan l).ray θ) :
    s ∈ Icc ((rowFan l).near θ) ((rowFan l).far θ) := by
  have hr := (holeRadius_mem k).1
  constructor
  · refine not_lt.1 fun hlt => (h.pos_of_lt (p := p) (i := i) ?_).ne' hp
    rw [hw, hi, show (rowFan l).centre = rowCentre k l from rfl, add_sub_cancel_left, norm_smul,
      Fan.norm_ray _ (by simp [rowFan]), mul_one, Real.norm_of_nonneg hs]
    have : (rowFan l).near θ = holeRadius k / 2 := rfl
    nlinarith
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨-, h2, -, -⟩ := rowSlope_bounds l θ
    have hbig : (1 / 2) ^ 2 < ‖secondCoord p‖ ^ 2 := by
      rw [hw, ← sub_neg, rowFan_norm_sq]
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith [neg_abs_le (rowSlope l θ)])
    have hout : ∀ j, holeRadius k ^ 2 ≤ ‖secondCoord p - c j‖ ^ 2 := fun j =>
      not_lt.1 fun hj => absurd hbig (not_lt.2
        (pow_le_pow_left₀ (norm_nonneg _) (h.norm_secondCoord_lt hj.le).le 2))
    rw [columnCut, IsCutData.cutFun_eq_of_forall hout, Kirby.DottedCircle.norm_sq_eq] at hp
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]

end HandleCalculus.Calculus

end
