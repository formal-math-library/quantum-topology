/-
The sphere over the segment between the left holes of two neighbouring rows.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Walls.Collar
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Walls.Row
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Complement
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Split

/-!
# The link sphere

The segments from the hole of a row towards that of the next form a fan in the column level.  The
middle one spins to the sphere over the segment between the holes; with the walls of the two rows
it bounds the points over the rectangle left of it, and it does not separate together with all
walls but that of the first row.

## Main definitions

* `HandleCalculus.Calculus.linkFan`: the fan.

## Main results

* `HandleCalculus.Calculus.exists_linkWall_chart`
-/

noncomputable section

open Set Metric Function Filter Module
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)
open Kirby.Straightening (join)
open HandleCalculus.HollowCut (bump cutFun IsCutData)

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {k : ℕ}

/-- The root in the distance of the hole of the next row. -/
def linkRoot (k : ℕ) (θ : ℝ) : ℝ :=
  √((holeRadius k / 2) ^ 2 - (rowGap k * Real.sin θ) ^ 2)

/-- The segments from the left hole of a row to that of the next, by the angle from the vertical
one. -/
def linkFan (i : Fin k) : Fan where
  centre := rowCentre k i
  dir := Complex.I
  near _ := holeRadius k / 2
  far θ := rowGap k * Real.cos θ - linkRoot k θ
  factor z :=
    let w : ℂ := rowCentre k i + z.1 • (Complex.I * Complex.exp (z.2 * Complex.I))
    let d := ‖w - (rowCentre k i + rowGap k * Complex.I)‖
    ((1 / 2) ^ 2 - ‖w‖ ^ 2) * bumpFactor k z.1 * bumpFactor k d *
      ((rowGap k * Real.cos z.2 + linkRoot k z.2 - z.1) / (d + holeRadius k / 2))

/-- The angles of the segments between two holes. -/
def linkAngles : Set ℝ := Ioo (-(1 / 64)) (1 / 64)

/-- The bounds of the root. -/
theorem linkRoot_bounds {θ : ℝ} (hθ : θ ∈ linkAngles) :
    0 < linkRoot k θ ∧ linkRoot k θ ≤ holeRadius k / 2 ∧
      linkRoot k θ ^ 2 = (holeRadius k / 2) ^ 2 - (rowGap k * Real.sin θ) ^ 2 ∧
      7 / 8 * rowGap k ≤ rowGap k * Real.cos θ - linkRoot k θ := by
  obtain ⟨hg, -⟩ := rowGap_mem k
  have h8 : holeRadius k = rowGap k / 8 := rfl
  have hs : |Real.sin θ| ≤ 1 / 64 :=
    Real.abs_sin_le_abs.trans (abs_le.2 ⟨hθ.1.le, hθ.2.le⟩)
  have hsin := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hsin
  have hpos : 0 < (holeRadius k / 2) ^ 2 - (rowGap k * Real.sin θ) ^ 2 := by
    rw [h8, mul_pow]
    nlinarith [pow_pos hg 2]
  have h2 : linkRoot k θ ≤ holeRadius k / 2 :=
    (Real.sqrt_le_left (by linarith)).2 (by nlinarith [sq_nonneg (rowGap k * Real.sin θ)])
  refine ⟨Real.sqrt_pos.2 hpos, h2, Real.sq_sqrt hpos.le, ?_⟩
  have hc := Real.one_sub_sq_div_two_le_cos (x := θ)
  have hθ2 := pow_le_pow_left₀ (abs_nonneg θ) (abs_le.2 ⟨hθ.1.le, hθ.2.le⟩) 2
  rw [sq_abs] at hθ2
  nlinarith

/-- The coordinates of a point of a segment between two holes. -/
theorem linkFan_coords (i : Fin k) (s θ : ℝ) :
    ((linkFan i).centre + s • (linkFan i).ray θ).re = -(1 / 8) - s * Real.sin θ ∧
      ((linkFan i).centre + s • (linkFan i).ray θ).im = rowHeight k i + s * Real.cos θ := by
  simp [linkFan, Fan.ray, rowCentre, Complex.exp_re, Complex.exp_im]
  ring

/-- The height of the next row. -/
theorem rowHeight_succ {i i' : Fin k} (hi : (i' : ℕ) = i + 1) :
    rowHeight k i' = rowHeight k i + rowGap k := by
  simp only [rowHeight, hi]
  push_cast
  ring

/-- A row other than two neighbouring ones is below the first or above the second. -/
theorem rowHeight_le_or {i i' l : Fin k} (hi : (i' : ℕ) = i + 1) (h : l ≠ i) (h' : l ≠ i') :
    rowHeight k l ≤ rowHeight k i - rowGap k ∨ rowHeight k i' + rowGap k ≤ rowHeight k l := by
  have hg := (rowGap_mem k).1
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hl | hl
  · left
    have : (l : ℝ) + 1 ≤ i := by exact_mod_cast hl
    simp only [rowHeight]
    nlinarith
  · right
    have hl2 : (i' : ℕ) + 1 ≤ l := by
      have := Fin.val_ne_of_ne h'
      omega
    have : (i' : ℝ) + 1 ≤ l := by exact_mod_cast hl2
    simp only [rowHeight]
    nlinarith

variable {i i' : Fin k}

/-- The points of the segments between two holes lie between the rows, in the strip. -/
theorem linkFan_mem (hi : (i' : ℕ) = i + 1) {θ s : ℝ} (hθ : θ ∈ linkAngles)
    (hs : s ∈ Icc ((linkFan i).near θ) ((linkFan i).far θ)) :
    0 < s ∧ s < rowGap k ∧
      rowHeight k i < ((linkFan i).centre + s • (linkFan i).ray θ).im ∧
      ((linkFan i).centre + s • (linkFan i).ray θ).im < rowHeight k i' := by
  obtain ⟨hR, hR', -, hfar⟩ := linkRoot_bounds (k := k) hθ
  have hg := (rowGap_mem k).1
  have hr := (holeRadius_mem k).1
  have h0 : 0 < s := lt_of_lt_of_le (by linarith : 0 < holeRadius k / 2) hs.1
  have h1 : s < rowGap k := lt_of_le_of_lt hs.2 (by
    show rowGap k * Real.cos θ - linkRoot k θ < rowGap k
    nlinarith [Real.cos_le_one θ])
  have hcos : 0 < Real.cos θ := by nlinarith
  rw [(linkFan_coords i s θ).2, rowHeight_succ hi]
  exact ⟨h0, h1, by nlinarith, by nlinarith [Real.cos_le_one θ]⟩

/-- The squared distance from the next hole. -/
theorem linkFan_dist_sq (hi : (i' : ℕ) = i + 1) {θ : ℝ} (hθ : θ ∈ linkAngles) (s : ℝ) :
    ‖(linkFan i).centre + s • (linkFan i).ray θ - rowCentre k i'‖ ^ 2 - (holeRadius k / 2) ^ 2 =
      ((linkFan i).far θ - s) * (rowGap k * Real.cos θ + linkRoot k θ - s) := by
  obtain ⟨hre, him⟩ := linkFan_coords i s θ
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, him,
    show (rowCentre k i').re = -(1 / 8) from rfl, show (rowCentre k i').im = rowHeight k i' from rfl,
    rowHeight_succ hi]
  have h1 := (linkRoot_bounds (k := k) hθ).2.2.1
  simp only [linkFan]
  linear_combination h1 + (s ^ 2 - rowGap k ^ 2) * Real.sin_sq_add_cos_sq θ

/-- **The fan between two holes** is valid in the column level. -/
theorem linkFan_isValid (hi : (i' : ℕ) = i + 1) :
    (linkFan i).IsValid k (rowCentre k) linkAngles := by
  obtain ⟨hr, hr'⟩ := holeRadius_mem k
  obtain ⟨hg, hg'⟩ := rowGap_mem k
  have h8 : holeRadius k = rowGap k / 8 := rfl
  have hroot : ∀ θ ∈ linkAngles, ContDiffAt ℝ ∞ (linkRoot k) θ := fun θ hθ =>
    (contDiffAt_const.sub ((contDiffAt_const.mul Real.contDiff_sin.contDiffAt).pow 2)).sqrt
      (by
        obtain ⟨h1, -, h3, -⟩ := linkRoot_bounds (k := k) hθ
        show (holeRadius k / 2) ^ 2 - (rowGap k * Real.sin θ) ^ 2 ≠ 0
        rw [← h3]
        positivity)
  refine ⟨by simp [linkFan], isOpen_Ioo, fun θ _ => by simp [linkFan, hr],
    fun θ hθ => ?_, fun θ _ => contDiffAt_const,
    fun θ hθ => (contDiffAt_const.mul Real.contDiff_cos.contDiffAt).sub (hroot θ hθ),
    fun θ hθ s hs => ?_⟩
  · have := (linkRoot_bounds (k := k) hθ).2.2.2
    simp only [linkFan]
    linarith
  obtain ⟨hs0, hs1, him0, him1⟩ := linkFan_mem hi hθ hs
  obtain ⟨hR, -, -, -⟩ := linkRoot_bounds (k := k) hθ
  have hre := (linkFan_coords i s θ).1
  have hnext : rowCentre k i + rowGap k * Complex.I = rowCentre k i' := by
    apply Complex.ext <;> simp [rowCentre, rowHeight_succ hi]
  set w := (linkFan i).centre + s • (linkFan i).ray θ with hw
  have hwi : ‖w - rowCentre k i‖ = s := by
    rw [hw, show (linkFan i).centre = rowCentre k i from rfl, add_sub_cancel_left, norm_smul,
      Fan.norm_ray _ (by simp [linkFan]), mul_one, Real.norm_of_nonneg hs0.le]
  set d := ‖w - rowCentre k i'‖ with hd
  have hdd := linkFan_dist_sq hi hθ s
  have hfac : 0 < rowGap k * Real.cos θ + linkRoot k θ - s := by
    have : s ≤ rowGap k * Real.cos θ - linkRoot k θ := hs.2
    linarith
  have hd2 : holeRadius k / 2 ≤ d := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [mul_nonneg (show 0 ≤ (linkFan i).far θ - s by linarith [hs.2]) hfac.le]
  have hd0 : 0 < d := lt_of_lt_of_le (by linarith) hd2
  have hball : 0 < (1 / 2) ^ 2 - ‖w‖ ^ 2 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im w
    obtain ⟨hh, -⟩ := rowHeight_bounds i
    obtain ⟨hh', -⟩ := rowHeight_bounds i'
    have h2 : |w.im| < 1 / 8 := by
      rw [abs_lt] at hh hh' ⊢
      constructor <;> linarith
    have h3 : |w.re| ≤ 1 / 8 + rowGap k / 64 := by
      rw [hre]
      refine (abs_sub _ _).trans (add_le_add (by norm_num) ?_)
      rw [abs_mul, abs_of_pos hs0]
      calc s * |Real.sin θ| ≤ rowGap k * (1 / 64) :=
            mul_le_mul hs1.le (Real.abs_sin_le_abs.trans (abs_le.2 ⟨hθ.1.le, hθ.2.le⟩))
              (abs_nonneg _) hg.le
        _ = rowGap k / 64 := by ring
    nlinarith [norm_nonneg w]
  obtain ⟨hu1, hu1pos, hu1e⟩ := bumpFactor_spec (k := k) hs0
  obtain ⟨hu2, hu2pos, hu2e⟩ := bumpFactor_spec (k := k) hd0
  have hfdef : (linkFan i).factor (s, θ) = ((1 / 2) ^ 2 - ‖w‖ ^ 2) * bumpFactor k s *
      bumpFactor k d * ((rowGap k * Real.cos θ + linkRoot k θ - s) / (d + holeRadius k / 2)) := by
    rw [hd, ← hnext]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · set W : ℝ × ℝ → ℂ := fun z =>
      rowCentre k i + z.1 • (Complex.I * Complex.exp (z.2 * Complex.I))
    have hW : ContDiff ℝ ∞ W := contDiff_const.add (contDiff_fst.smul (contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp))
    have hdW : ContDiffAt ℝ ∞
        (fun z => ‖W z - (rowCentre k i + rowGap k * Complex.I)‖) (s, θ) :=
      (hW.contDiffAt.sub contDiffAt_const).norm ℝ (by
        rw [hnext]
        exact norm_pos_iff.1 hd0)
    have hu2' : ContDiffAt ℝ ∞ (bumpFactor k)
        ‖W (s, θ) - (rowCentre k i + rowGap k * Complex.I)‖ := by
      rw [hnext]
      exact hu2
    refine (((contDiffAt_const.sub (hW.contDiffAt.norm_sq ℝ)).mul
      (ContDiffAt.comp (g := bumpFactor k) (f := fun z : ℝ × ℝ => z.1) (s, θ) hu1
        contDiffAt_fst)).mul (ContDiffAt.comp (g := bumpFactor k) (s, θ) hu2' hdW)).mul
      (((((contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd)).contDiffAt).add
        (ContDiffAt.comp (g := linkRoot k) (f := fun z : ℝ × ℝ => z.2) (s, θ) (hroot θ hθ)
          contDiffAt_snd)).sub contDiffAt_fst).div (hdW.add contDiffAt_const) ?_)
    show ‖W (s, θ) - (rowCentre k i + rowGap k * Complex.I)‖ + holeRadius k / 2 ≠ 0
    rw [hnext]
    show d + holeRadius k / 2 ≠ 0
    linarith
  · rw [hfdef]
    exact mul_pos (mul_pos (mul_pos hball hu1pos) hu2pos) (div_pos hfac (by linarith))
  · have hother : ∀ l, l ≠ i → l ≠ i' →
        bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (‖w - rowCentre k l‖ ^ 2) = 0 := fun l hl hl' => by
      refine HollowCut.bump_eq_zero (pow_le_pow_left₀ hr.le ?_ 2)
      refine le_trans ?_ (Complex.abs_im_le_norm (w - rowCentre k l))
      rw [Complex.sub_im, show (rowCentre k l).im = rowHeight k l from rfl, le_abs]
      rcases rowHeight_le_or hi hl hl' with h | h
      · left; linarith
      · right; linarith
    have hne : i ≠ i' := fun h => by subst h; omega
    have hsum : 1 - ∑ l, bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (‖w - rowCentre k l‖ ^ 2) =
        (1 - bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (s ^ 2)) *
          (1 - bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (d ^ 2)) := by
      rw [Finset.sum_eq_add i i' hne (fun l _ hl => hother l hl.1 hl.2) (by simp) (by simp), hwi]
      have hprod : bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (s ^ 2) *
          bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (d ^ 2) = 0 := by
        rcases le_or_gt (holeRadius k) s with h | h
        · rw [HollowCut.bump_eq_zero (pow_le_pow_left₀ hr.le h 2), zero_mul]
        · refine mul_eq_zero_of_right _ (HollowCut.bump_eq_zero (pow_le_pow_left₀ hr.le ?_ 2))
          have h1 : |w.im - rowHeight k i'| ≤ d := by
            rw [hd]
            exact Complex.abs_im_le_norm (w - rowCentre k i')
          have h2 := Complex.abs_im_le_norm (w - rowCentre k i)
          rw [hwi, Complex.sub_im, show (rowCentre k i).im = rowHeight k i from rfl] at h2
          rw [rowHeight_succ hi, abs_sub_comm] at h1
          linarith [le_abs_self (rowHeight k i + rowGap k - w.im),
            le_abs_self (w.im - rowHeight k i)]
      linear_combination (-1 : ℝ) * hprod
    have hdne : d + holeRadius k / 2 ≠ 0 := by linarith
    rw [planarCut, hsum, hu1e, hu2e, hfdef]
    have hdf : d - holeRadius k / 2 = ((linkFan i).far θ - s) *
        ((rowGap k * Real.cos θ + linkRoot k θ - s) / (d + holeRadius k / 2)) := by
      rw [← mul_div_assoc, eq_div_iff hdne]
      linear_combination hdd
    rw [show (linkFan i).near θ = holeRadius k / 2 from rfl, hdf]
    ring

variable {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4}

/-- The sphere of the fan between two holes at the angle zero is the link wall. -/
theorem linkFan_core (hi : (i' : ℕ) = i + 1)
    (h : IsCutData (rowCentre k) (holeRadius k / 4) (holeRadius k ^ 2 / 4) (holeRadius k ^ 2)
      (1 / 2))
    (hj : IsLevelCopy (columnNode k (rowCentre k)) (Manifold.Orientation.euclidean 4) Y j)
    (y : Y.carrier) :
    (∃ v : S2, j y = (linkFan i).point ((v : E3), 0)) ↔ y ∈ linkWall k j i i' := by
  have hF := linkFan_isValid hi
  have h0 : (0 : ℝ) ∈ linkAngles := ⟨by norm_num, by norm_num⟩
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨-, -, hlo, hhi⟩ := linkFan_mem hi h0 (Fan.dist_mem hF v h0)
    have hre := (linkFan_coords i ((linkFan i).dist ((v : E3), 0)) 0).1
    simp only [linkWall, mem_ofPred_eq, hv, Fan.point, Kirby.Straightening.secondCoord_join]
    exact ⟨by rw [hre]; simp, hlo.le, hhi.le⟩
  · rintro ⟨hre, hlo, hhi⟩
    have hp : columnCut k (rowCentre k) (j y) = 0 := hj.2.2.1.subset (mem_range_self y)
    set s := (secondCoord (j y)).im - rowHeight k i with hs
    have hw : secondCoord (j y) = (linkFan i).centre + s • (linkFan i).ray 0 := by
      apply Complex.ext
      · rw [(linkFan_coords i s 0).1, hre]; simp
      · rw [(linkFan_coords i s 0).2, hs]; simp
    have hr := (holeRadius_mem k).1
    have hfar : (linkFan i).far 0 = rowGap k - holeRadius k / 2 := by
      simp [linkFan, linkRoot, Real.sqrt_sq (by linarith : (0 : ℝ) ≤ holeRadius k / 2)]
    have hin : ∀ l, (holeRadius k / 2) ^ 2 ≤ ‖secondCoord (j y) - rowCentre k l‖ ^ 2 := fun l =>
      not_lt.1 fun hlt => (h.pos_of_lt (p := j y) (i := l) (by linarith)).ne' hp
    have hsI : s ∈ Icc ((linkFan i).near 0) ((linkFan i).far 0) := by
      have hd : ∀ l, |(secondCoord (j y)).im - rowHeight k l| =
          ‖secondCoord (j y) - rowCentre k l‖ := fun l => by
        have hre0 : (secondCoord (j y) - rowCentre k l).re = 0 := by
          rw [Complex.sub_re, hre]
          exact sub_self _
        rw [← abs_of_nonneg (norm_nonneg (secondCoord (j y) - rowCentre k l)),
          ← (sq_eq_sq_iff_abs_eq_abs _ _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          hre0, Complex.sub_im, show (rowCentre k l).im = rowHeight k l from rfl]
        ring
      have h1 := le_of_sq_le_sq (hin i) (norm_nonneg _)
      have h2 := le_of_sq_le_sq (hin i') (norm_nonneg _)
      rw [← hd, abs_of_nonneg (by linarith)] at h1
      rw [← hd, abs_of_nonpos (by linarith)] at h2
      rw [rowHeight_succ hi] at h2
      refine ⟨h1, ?_⟩
      rw [hfar]
      simp only [hs]
      linarith
    obtain ⟨v, hv⟩ := Fan.exists_point_eq hF hp h0 hsI hw
    exact ⟨v, hv.symm⟩

variable {A : E4 ≃ₗᵢ[ℝ] E4} {ψ : SphereThree → Y.carrier} {σ : Fin k → ℝ × ℂ → Y.carrier}
  {α β m : ℝ → ℝ}

/-- The point of phase zero over the angle `φ` of the small circle about a hole. -/
def loopPoint (k : ℕ) (i : Fin k) (φ : ℝ) : E4 :=
  let w : ℂ := rowCentre k i + (2 * holeRadius k) • Complex.exp (φ * Complex.I)
  join (√((1 / 2) ^ 2 - ‖w‖ ^ 2) : ℝ) w

/-- The small circle about a hole lies in the level, away from the other rows. -/
theorem loopPoint_spec (i : Fin k) (φ : ℝ) :
    columnCut k (rowCentre k) (loopPoint k i φ) = 0 ∧
      (secondCoord (loopPoint k i φ)).re = -(1 / 8) + 2 * holeRadius k * Real.cos φ ∧
      (secondCoord (loopPoint k i φ)).im = rowHeight k i + 2 * holeRadius k * Real.sin φ := by
  obtain ⟨hr, hr'⟩ := holeRadius_mem k
  have h8 : holeRadius k = rowGap k / 8 := rfl
  set w := rowCentre k i + (2 * holeRadius k) • Complex.exp (φ * Complex.I) with hw
  have hsec : secondCoord (loopPoint k i φ) = w := Kirby.Straightening.secondCoord_join _ _
  have hd : ‖w - rowCentre k i‖ = 2 * holeRadius k := by
    rw [hw, add_sub_cancel_left, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (by linarith)]
  have hfar : ∀ l, holeRadius k ≤ ‖w - rowCentre k l‖ := fun l => by
    rcases eq_or_ne l i with rfl | hl
    · linarith
    · have h1 := norm_sub_le_norm_sub_add_norm_sub (rowCentre k l) w (rowCentre k i)
      rw [norm_sub_rev (rowCentre k l) w, hd] at h1
      have h2 := (rowGap_le_abs_sub hl).trans
        (Complex.abs_im_le_norm (rowCentre k l - rowCentre k i))
      linarith
  have hin : 0 ≤ (1 / 2) ^ 2 - ‖w‖ ^ 2 := by
    have h1 := norm_le_norm_add_norm_sub' w (rowCentre k i)
    have h2 := Complex.norm_le_abs_re_add_abs_im (rowCentre k i)
    have h3 : |(rowCentre k i).re| = 1 / 8 := by norm_num [rowCentre]
    have h4 : |(rowCentre k i).im| < 1 / 8 := (rowHeight_bounds i).1
    rw [hd] at h1
    nlinarith [norm_nonneg w]
  refine ⟨?_, ?_, ?_⟩
  · rw [columnCut_eq, hsec, planarCut, Finset.sum_eq_zero fun l _ => HollowCut.bump_eq_zero
      (pow_le_pow_left₀ hr.le (hfar l) 2), loopPoint, Kirby.Straightening.firstCoord_join]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hin]
    simp
  · rw [hsec, hw]
    simp [rowCentre, Complex.exp_re]
  · rw [hsec, hw]
    simp [rowCentre, Complex.exp_im]

/-- A face of a wall looks into a set which holds the points off the spheres with second
coordinate near a point of the wall and on the side of the face. -/
private theorem faceIn_of_eventually {W : Fin k → S2 × ℝ → Y.carrier} {U : Set Y.carrier}
    {q : Fin k × Bool} {s : Fin k → Bool}
    (hW : IsSphereFamily W) (hj : Continuous j) (hcore : ∀ l, core (W l) = leftWall k j l)
    (hs : ∀ l v t, (rowHeight k l < (secondCoord (j (W l (v, t)))).im ↔ 0 < faceSign (s l) * t))
    (hX : IsClosed (linkWall k j i i'))
    (hd : Disjoint (linkWall k j i i') (core (W q.1)))
    (h : ∀ w₀ : ℂ, w₀.im = rowHeight k q.1 → w₀.re ≤ -(1 / 8) →
      (w₀.re = -(1 / 8) → w₀.im ∉ Icc (rowHeight k i) (rowHeight k i')) →
      ∀ᶠ w in 𝓝 w₀, ∀ y, secondCoord (j y) = w →
        y ∈ (linkWall k j i i' ∪ ⋃ l, core (W l))ᶜ →
        (rowHeight k q.1 < w.im ↔ q.2 = s q.1) → y ∈ U) :
    FaceIn W q U := by
  intro v
  set x₀ := W q.1 (v, 0)
  have hx₀ : x₀ ∈ leftWall k j q.1 := hcore q.1 ▸ mem_core _ v
  have hf : Continuous fun t : ℝ => W q.1 (v, faceSign q.2 * t) :=
    (hW.isSphereChart q.1).isOpenEmbedding.continuous.comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))
  have htend : Tendsto (fun t : ℝ => W q.1 (v, faceSign q.2 * t)) (𝓝[>] 0) (𝓝 x₀) :=
    (hf.tendsto' 0 x₀ (by simp [x₀])).mono_left nhdsWithin_le_nhds
  have hev := h (secondCoord (j x₀)) hx₀.1 hx₀.2 fun he hm =>
    disjoint_left.1 hd ⟨he, hm⟩ (mem_core _ v)
  filter_upwards [htend.eventually
      ((Kirby.Straightening.continuous_secondCoord'.comp hj).continuousAt.eventually hev),
    htend.eventually (hX.isOpen_compl.mem_nhds fun hm =>
      disjoint_left.1 hd hm (mem_core _ v)), self_mem_nhdsWithin] with t ht htX ht0
  have ht0' : 0 < t := ht0
  refine ht _ rfl ?_ ?_
  · rintro (hm | hm)
    · exact htX hm
    · exact hW.mem_compl q.1 v
        (mul_ne_zero (by cases q.2 <;> simp [faceSign]) ht0'.ne') hm
  · show rowHeight k q.1 < (secondCoord (j (W q.1 (v, faceSign q.2 * t)))).im ↔ _
    rw [hs q.1 v]
    rcases q with ⟨l, b⟩
    cases b <;> cases s l <;> simp [faceSign] <;> linarith

/-- **The link sphere**: collared, off the walls, with the rectangle left of it as one side, and
not separating together with the walls other than the first. -/
theorem exists_linkWall_chart (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m)
    {W : Fin k → S2 × ℝ → Y.carrier} (hW : IsSphereFamily W)
    (hcore : ∀ l, core (W l) = leftWall k j l) {s : Fin k → Bool}
    (hs : ∀ l v t, (rowHeight k l < (secondCoord (j (W l (v, t)))).im ↔ 0 < faceSign (s l) * t))
    {i i' : Fin k} (hi : (i' : ℕ) = i + 1) :
    ∃ cA, IsSphereChart cA ∧ core cA = linkWall k j i i' ∧
      (∀ l, Disjoint (core cA) (core (W l))) ∧
      IsPreconnected (core cA ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (W l))ᶜ ∧
      HasSide W (core cA) {(i, s i), (i', !s i')} := by
  obtain ⟨hg, hg'⟩ := rowGap_mem k
  obtain ⟨hr, hr'⟩ := holeRadius_mem k
  have h8 : holeRadius k = rowGap k / 8 := rfl
  have hne : i ≠ i' := fun h => by subst h; omega
  have hF := linkFan_isValid hi
  have hN : (columnNode k (rowCentre k)).IsRegular := isRegular_cut h.cutData
  set a : ℝ := 1 / 256
  have hΘ : ∀ t, a * Real.arctan t ∈ linkAngles := fun t => by
    have h1 := abs_le.1 (abs_mul_arctan_le a t)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < a)] at h1
    have := Real.pi_lt_four
    simp only [a] at h1 ⊢
    constructor <;> linarith
  obtain ⟨cA, hA, hAj, hAc⟩ := Fan.exists_collar hF hN h.isLevelCopy
    (a := a) (by norm_num) (by norm_num [a]) hΘ
  have hcA : core cA = linkWall k j i i' :=
    Set.ext fun y => (hAc y).trans (linkFan_core hi h.cutData h.isLevelCopy y)
  have hjc : Continuous j := h.isLevelCopy.1.continuous
  have hsc : Continuous fun y => secondCoord (j y) :=
    Kirby.Straightening.continuous_secondCoord'.comp hjc
  have hrange : ∀ l, Disjoint (range cA) (core (W l)) := fun l => by
    rw [hcore]
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨v, t⟩, rfl⟩ ⟨him, -⟩
    rw [hAj, Fan.point, Kirby.Straightening.secondCoord_join] at him
    obtain ⟨-, -, hlo, hhi⟩ := linkFan_mem hi (hΘ t) (Fan.dist_mem hF v (hΘ t))
    rcases eq_or_ne l i with rfl | hl
    · linarith
    rcases eq_or_ne l i' with rfl | hl'
    · linarith
    rcases rowHeight_le_or hi hl hl' with h | h <;> linarith
  have hd : ∀ l, Disjoint (core cA) (core (W l)) := fun l =>
    (hrange l).mono_left (by rintro _ ⟨v, rfl⟩; exact mem_range_self _)
  have hXc : IsClosed (linkWall k j i i') := hcA ▸ hA.isCompact_core.isClosed
  refine ⟨cA, hA, hcA, hd, ?_, ?_⟩
  · -- the two sides are joined round the hole of the first row
    set K := ⋃ l ∈ ({i}ᶜ : Set (Fin k)), core (W l)
    have hK : IsClosed K :=
      Set.Finite.isClosed_biUnion (toFinite _)
        fun l _ => (hW.isSphereChart l).isCompact_core.isClosed
    have hKc : IsPreconnected Kᶜ := by
      refine hW.isPreconnected_compl.subset_closure
        (compl_subset_compl.2 (iUnion₂_subset fun l _ => subset_iUnion (fun l => core (W l)) l))
        fun x _ => ?_
      by_cases hx : x ∈ ⋃ l, core (W l)
      · obtain ⟨l, v, rfl⟩ := mem_iUnion.1 hx
        have ht : Tendsto (fun t : ℝ => W l (v, t)) (𝓝[≠] 0) (𝓝 (W l (v, 0))) :=
          (((hW.isSphereChart l).isOpenEmbedding.continuous.comp
            (continuous_const.prodMk continuous_id)).tendsto' 0 _ rfl).mono_left nhdsWithin_le_nhds
        exact mem_closure_of_tendsto ht
          (eventually_of_mem self_mem_nhdsWithin fun t ht' => hW.mem_compl l v ht')
      · exact subset_closure hx
    rw [union_comm]
    by_contra hsep
    obtain ⟨P, Q, hP, hQ, hPQ, hu, -, -, hpos, hneg⟩ := exists_sides_compl hK hKc hA
      (disjoint_iUnion₂_right.2 fun l _ => hrange l) hsep
    set θ₁ := a * Real.arctan 1 with hθ₁
    have hθ₁' : θ₁ = Real.pi / 1024 := by rw [hθ₁, Real.arctan_one]; simp only [a]; ring
    have hmem : ∀ φ, loopPoint k i φ ∈ range j := fun φ =>
      h.isLevelCopy.2.2.1.symm ▸ (loopPoint_spec i φ).1
    have : Nonempty Y.carrier := ⟨(hmem 0).choose⟩
    set γ := fun φ => invFun j (loopPoint k i φ)
    have hjγ : ∀ φ, j (γ φ) = loopPoint k i φ := fun φ => invFun_eq (hmem φ)
    have hγc : Continuous γ := by
      rw [h.isLevelCopy.2.1.continuous_iff]
      have : j ∘ γ = loopPoint k i := funext hjγ
      rw [this]
      have hwc : Continuous fun φ : ℝ =>
          rowCentre k i + (2 * holeRadius k) • Complex.exp (φ * Complex.I) := by fun_prop
      exact Kirby.Straightening.continuous_join.comp
        ((Complex.continuous_ofReal.comp (continuous_const.sub (hwc.norm.pow 2)).sqrt).prodMk hwc)
    have hend : ∀ t : ℝ, |t| = 1 → ∀ φ : ℝ,
        Complex.exp (φ * Complex.I) = Complex.I * Complex.exp ((a * Real.arctan t : ℝ) * Complex.I) →
        ∃ v, cA (v, t) = γ φ := fun t ht φ he => by
      have hθ := hΘ t
      have hw : secondCoord (loopPoint k i φ) =
          (linkFan i).centre + (2 * holeRadius k) • (linkFan i).ray (a * Real.arctan t) := by
        rw [loopPoint, Kirby.Straightening.secondCoord_join, he]
        rfl
      have hI : 2 * holeRadius k ∈
          Icc ((linkFan i).near (a * Real.arctan t)) ((linkFan i).far (a * Real.arctan t)) := by
        have := (linkRoot_bounds (k := k) hθ).2.2.2
        simp only [linkFan]
        constructor <;> linarith
      obtain ⟨v, hv⟩ := Fan.exists_point_eq hF (loopPoint_spec i φ).1 hθ hI hw
      exact ⟨v, h.isLevelCopy.2.1.injective (by rw [hAj, hv, hjγ])⟩
    obtain ⟨v₁, hv₁⟩ := hend 1 abs_one (Real.pi / 2 + θ₁) (by
      rw [hθ₁]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I])
    obtain ⟨v₂, hv₂⟩ := hend (-1) (by simp) (Real.pi / 2 + 2 * Real.pi - θ₁) (by
      rw [Real.arctan_neg, mul_neg, ← hθ₁]
      push_cast
      rw [show ((Real.pi : ℂ) / 2 + 2 * Real.pi - (θ₁ : ℂ)) * Complex.I =
          (Real.pi : ℂ) / 2 * Complex.I + (-(θ₁ : ℂ)) * Complex.I + 2 * Real.pi * Complex.I by ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_two_pi_mul_I,
        Complex.exp_pi_div_two_mul_I, mul_one])
    have hsub : γ '' Icc (Real.pi / 2 + θ₁) (Real.pi / 2 + 2 * Real.pi - θ₁) ⊆ P ∪ Q := by
      rw [hu, hcA]
      rintro _ ⟨φ, ⟨hφ1, hφ2⟩, rfl⟩
      obtain ⟨-, hre, him⟩ := loopPoint_spec i φ
      have hsin := Real.abs_sin_le_one φ
      rw [abs_le] at hsin
      rintro (hm | hm)
      · obtain ⟨l, hl, hm⟩ := mem_iUnion₂.1 hm
        rw [hcore] at hm
        have h1 : (secondCoord (j (γ φ))).im = rowHeight k l := hm.1
        rw [hjγ, him] at h1
        have h2 := rowGap_le_abs_sub (show l ≠ i from hl)
        rw [show rowHeight k l - rowHeight k i = 2 * holeRadius k * Real.sin φ by linarith,
          abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * holeRadius k)] at h2
        nlinarith [abs_le.2 hsin]
      · obtain ⟨hre', hlo, -⟩ := hm
        rw [hjγ, hre] at hre'
        rw [hjγ, him] at hlo
        have hc : Real.cos φ = 0 := by nlinarith
        have h1 : 0 ≤ Real.sin φ := by nlinarith
        have h2 : Real.sin φ = 1 := by nlinarith [Real.sin_sq_add_cos_sq φ]
        obtain ⟨z, hz⟩ := Real.sin_eq_one_iff.1 h2
        have hpi := Real.pi_pos
        have hz0 : 0 < (z : ℝ) := by nlinarith
        have hz1 : (z : ℝ) < 1 := by nlinarith
        have e0 : (0 : ℤ) < z := by exact_mod_cast hz0
        have e1 : z < (1 : ℤ) := by exact_mod_cast hz1
        omega
    have hle : Real.pi / 2 + θ₁ ≤ Real.pi / 2 + 2 * Real.pi - θ₁ := by
      rw [hθ₁']; linarith [Real.pi_pos]
    rcases (isPreconnected_Icc.image γ hγc.continuousOn).subset_or_subset hP hQ hPQ hsub with
      hin | hin
    · exact disjoint_left.1 hPQ (hin (mem_image_of_mem γ (right_mem_Icc.2 hle)))
        (hv₂ ▸ hneg v₂ (-1) (by norm_num))
    · exact disjoint_left.1 hPQ (hv₁ ▸ hpos v₁ 1 one_pos)
        (hin (mem_image_of_mem γ (left_mem_Icc.2 hle)))
  · -- the rectangle left of the link
    have hii : rowHeight k i < rowHeight k i' := by rw [rowHeight_succ hi]; linarith
    set C := (core cA ∪ ⋃ l, core (W l))ᶜ
    have hC : IsOpen C := (hA.isCompact_core.isClosed.union
      (isClosed_iUnion_of_finite fun l => (hW.isSphereChart l).isCompact_core.isClosed)).isOpen_compl
    set B : Set Y.carrier := {y | (secondCoord (j y)).re ≤ -(1 / 8) ∧
      (secondCoord (j y)).im ∈ Icc (rowHeight k i) (rowHeight k i')}
    have hB : IsClosed B :=
      (isClosed_le (Complex.continuous_re.comp hsc) continuous_const).inter
        (isClosed_Icc.preimage (Complex.continuous_im.comp hsc))
    set U : Set Y.carrier := {y | (secondCoord (j y)).re < -(1 / 8) ∧
      (secondCoord (j y)).im ∈ Ioo (rowHeight k i) (rowHeight k i')} ∩ C
    have hBU : ∀ y ∈ B, y ∈ C → y ∈ U := fun y hy hyC => by
      simp only [C, mem_compl_iff, mem_union, mem_iUnion, hcA, hcore, not_or, not_exists] at hyC
      refine ⟨⟨hy.1.lt_of_ne fun he => hyC.1 ⟨he, hy.2⟩, hy.2.1.lt_of_ne fun he =>
        hyC.2 i ⟨he.symm, hy.1⟩, hy.2.2.lt_of_ne fun he => hyC.2 i' ⟨he, hy.1⟩⟩, ?_⟩
      simp only [C, mem_compl_iff, mem_union, mem_iUnion, hcA, hcore, not_or, not_exists]
      exact hyC
    refine ⟨U, C \ B, ((isOpen_lt (Complex.continuous_re.comp hsc) continuous_const).inter
      (isOpen_Ioo.preimage (Complex.continuous_im.comp hsc))).inter hC, hC.sdiff hB,
      disjoint_left.2 fun y hy hy' => hy'.2 ⟨hy.1.1.le, hy.1.2.1.le, hy.1.2.2.le⟩, ?_, ?_, ?_⟩
    · refine Subset.antisymm (union_subset inter_subset_right sdiff_subset) fun y hy => ?_
      by_cases hyB : y ∈ B
      exacts [Or.inl (hBU y hyB hy), Or.inr ⟨hy, hyB⟩]
    · intro q hq
      refine faceIn_of_eventually hW hjc hcore hs hXc (hcA ▸ hd q.1) fun w₀ him hre hout => ?_
      have hmem : w₀.im ∈ Icc (rowHeight k i) (rowHeight k i') := by
        rcases hq with rfl | hq
        · rw [him]; exact left_mem_Icc.2 hii.le
        · obtain rfl : q = (i', !s i') := hq
          rw [him]; exact right_mem_Icc.2 hii.le
      have hre' : w₀.re < -(1 / 8) := hre.lt_of_ne fun he => hout he hmem
      rcases hq with rfl | hq
      · filter_upwards [Complex.continuous_re.continuousAt.eventually_lt_const hre',
          Complex.continuous_im.continuousAt.eventually_lt_const
            (show w₀.im < rowHeight k i' by rw [him]; exact hii)] with w hw1 hw2 y hy hyC hside
        subst hy
        refine ⟨⟨hw1, hside.2 rfl, hw2⟩, ?_⟩
        rw [mem_compl_iff, hcA]
        exact hyC
      · obtain rfl : q = (i', !s i') := hq
        filter_upwards [Complex.continuous_re.continuousAt.eventually_lt_const hre',
          Complex.continuous_im.continuousAt.eventually_const_lt
            (show rowHeight k i < w₀.im by rw [him]; exact hii)] with w hw1 hw2 y hy hyC hside
        subst hy
        have hlt : (secondCoord (j y)).im ≤ rowHeight k i' :=
          not_lt.1 fun hl => by simpa using hside.1 hl
        have hyC' : y ∈ C := by rw [mem_compl_iff, hcA]; exact hyC
        exact hBU y ⟨hw1.le, hw2.le, hlt⟩ hyC'
    · intro q hq
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hq
      refine faceIn_of_eventually hW hjc hcore hs hXc (hcA ▸ hd q.1) fun w₀ him hre hout => ?_
      rcases q with ⟨l, b⟩
      rcases eq_or_ne l i with rfl | hl
      · refine Eventually.of_forall fun w y hy hyC hside => ⟨by rwa [mem_compl_iff, hcA],
          fun hyB => ?_⟩
        subst hy
        have hle : (secondCoord (j y)).im ≤ rowHeight k l :=
          not_lt.1 fun hl' => hq.1 (Prod.ext rfl (hside.1 hl'))
        exact hyC (Or.inr (mem_iUnion.2 ⟨l, hcore l ▸ ⟨le_antisymm hle hyB.2.1, hyB.1⟩⟩))
      rcases eq_or_ne l i' with rfl | hl'
      · refine Eventually.of_forall fun w y hy hyC hside => ⟨by rwa [mem_compl_iff, hcA],
          fun hyB => ?_⟩
        subst hy
        have hb : b = s l := by
          by_contra hb
          exact hq.2 (by cases b <;> cases hsl : s l <;> simp_all)
        exact absurd hyB.2.2 (not_le.2 (hside.2 hb))
      have hout' : w₀.im ∉ Icc (rowHeight k i) (rowHeight k i') := fun hm => by
        rw [him] at hm
        rcases rowHeight_le_or hi hl hl' with h | h <;> linarith [hm.1, hm.2]
      filter_upwards [Complex.continuous_im.continuousAt.eventually
        (isClosed_Icc.isOpen_compl.mem_nhds hout')] with w hw y hy hyC _
      subst hy
      exact ⟨by rwa [mem_compl_iff, hcA], fun hyB => hw hyB.2⟩

end HandleCalculus.Calculus

end
