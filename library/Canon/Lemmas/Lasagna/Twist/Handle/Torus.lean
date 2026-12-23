/-
The standard handle as the inverted torus of revolution with a flat spot, in four coordinates.
-/
import Canon.FoamCategories.Kirby.AnnularCobordism
import Canon.Lemmas.FoamCategories.Kirby.FlatSpotTorus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The torus of the standard handle

In `ℝ⁴` the torus with a flat spot lies in `y₃ = 0`; the inversion at the spot `(2, 0, 1, 0)`
carries its part outside the ball of radius `1/10` to the standard handle in the unit ball.  At
the height `y₂` the torus has the squares `4 - w` and `4 + w` of its two radii, with the half
width `w = √(1 + 1 / log (2 / (1 - y₂²)))`.

## Main definitions and results

* `Lasagna.StandardHandle.invert`, `Lasagna.StandardHandle.uninvert`: the inversion.
* `Lasagna.StandardHandle.torusSet`, `Lasagna.StandardHandle.carrier`: torus and handle.
* `Lasagna.StandardHandle.carrier_eq_image`: it is the standard handle.
* `Lasagna.StandardHandle.bump_add_sq_eq_one_iff`: the half width.
-/

open scoped ContDiff
open Set Metric

noncomputable section

namespace Lasagna.StandardHandle

open FoamCat.FlatSpotTorus (bump)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The centre of the flat spot. -/
def spot : E4 := !₂[2, 0, 1, 0]

theorem spot_apply : spot 0 = 2 ∧ spot 1 = 0 ∧ spot 2 = 1 ∧ spot 3 = 0 := by simp [spot]

/-- The inversion at the spot. -/
def invert (y : E4) : E4 := (10 * ‖y - spot‖ ^ 2)⁻¹ • (y - spot)

/-- The inverse of the inversion. -/
def uninvert (z : E4) : E4 := spot + (10 * ‖z‖ ^ 2)⁻¹ • z

theorem norm_invert (y : E4) : ‖invert y‖ = (10 * ‖y - spot‖)⁻¹ := by
  rcases eq_or_ne y spot with rfl | h
  · simp [invert]
  · have : ‖y - spot‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
    rw [invert, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    field_simp

theorem invert_ne_zero {y : E4} (h : y ≠ spot) : invert y ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_invert]
  have : ‖y - spot‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
  positivity

theorem norm_uninvert_sub (z : E4) : ‖uninvert z - spot‖ = (10 * ‖z‖)⁻¹ := by
  rcases eq_or_ne z 0 with rfl | h
  · simp [uninvert]
  · have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h
    rw [uninvert, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    field_simp

theorem uninvert_ne_spot {z : E4} (h : z ≠ 0) : uninvert z ≠ spot := by
  rw [ne_eq, ← sub_eq_zero, ← norm_eq_zero, norm_uninvert_sub]
  have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h
  positivity

theorem uninvert_invert {y : E4} (h : y ≠ spot) : uninvert (invert y) = y := by
  have : ‖y - spot‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
  rw [uninvert, norm_invert, invert, smul_smul]
  rw [show (10 * ((10 * ‖y - spot‖)⁻¹) ^ 2)⁻¹ * (10 * ‖y - spot‖ ^ 2)⁻¹ = 1 by field_simp,
    one_smul, add_sub_cancel]

theorem invert_uninvert {z : E4} (h : z ≠ 0) : invert (uninvert z) = z := by
  have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h
  rw [invert, norm_uninvert_sub, uninvert, add_sub_cancel_left, smul_smul]
  rw [show (10 * ((10 * ‖z‖)⁻¹) ^ 2)⁻¹ * (10 * ‖z‖ ^ 2)⁻¹ = 1 by field_simp, one_smul]

theorem contDiffAt_invert {y : E4} (h : y ≠ spot) : ContDiffAt ℝ ∞ invert y := by
  have hn : ‖y - spot‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
  have hd : ContDiffAt ℝ ∞ (fun x : E4 => x - spot) y := contDiffAt_id.sub contDiffAt_const
  exact ((contDiffAt_const.mul (hd.norm_sq ℝ)).inv (by positivity)).smul hd

theorem contDiffAt_uninvert {z : E4} (h : z ≠ 0) : ContDiffAt ℝ ∞ uninvert z := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h
  exact contDiffAt_const.add (((contDiffAt_const.mul (contDiffAt_id.norm_sq ℝ)).inv
    (show (10 : ℝ) * ‖z‖ ^ 2 ≠ 0 by positivity)).smul contDiffAt_id)

/-- The square of the distance from the axis. -/
def radial (y : E4) : ℝ := y 0 ^ 2 + y 1 ^ 2

theorem radial_nonneg (y : E4) : 0 ≤ radial y := by unfold radial; positivity

/-- The equation of the torus. -/
def torusEq (y : E4) : ℝ := bump ((radial y - 4) ^ 2) + y 2 ^ 2 - 1

theorem contDiff_coord (i : Fin 4) : ContDiff ℝ ∞ fun y : E4 => y i :=
  (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).contDiff

theorem contDiff_radial : ContDiff ℝ ∞ radial :=
  ((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)

theorem contDiff_torusEq : ContDiff ℝ ∞ torusEq :=
  ((FoamCat.FlatSpotTorus.contDiff_bump.comp ((contDiff_radial.sub contDiff_const).pow 2)).add
    ((contDiff_coord 2).pow 2)).sub contDiff_const

theorem torusEq_eq (y : E4) :
    torusEq y = FoamCat.FlatSpotTorus.torusFun (y 0, y 1, y 2) := rfl

/-- The torus in four coordinates. -/
def torusSet : Set E4 := {y | y 3 = 0 ∧ torusEq y = 0}

/-- The standard handle in the unit ball. -/
def carrier : Set E4 := invert '' {y | y ∈ torusSet ∧ 1 / 10 ≤ ‖y - spot‖}

theorem norm_coords_three (x : EuclideanSpace ℝ (Fin 3)) :
    ‖(!₂[x 0, x 1, x 2, 0] : E4)‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_three]

/-- The carrier is the standard handle of the slice. -/
theorem carrier_eq_image :
    carrier = (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => (!₂[q.1 0, q.1 1, q.1 2, q.2] : E4)) ''
      FoamCat.KirbyColour.standardHandle := by
  set ι : EuclideanSpace ℝ (Fin 3) → E4 := fun x => !₂[x 0, x 1, x 2, 0] with hι
  have hsub : ∀ x : EuclideanSpace ℝ (Fin 3),
      ι x - spot = ι (x - FoamCat.KirbyColour.flatSpot) := fun x => by
    ext i; fin_cases i <;> simp [hι, spot, FoamCat.KirbyColour.flatSpot]
  have hinv : ∀ x, invert (ι x) = ι ((10 * ‖x - FoamCat.KirbyColour.flatSpot‖ ^ 2)⁻¹ •
      (x - FoamCat.KirbyColour.flatSpot)) := fun x => by
    rw [invert, hsub, norm_coords_three]
    ext i; fin_cases i <;> simp [hι]
  have himg : {y : E4 | y ∈ torusSet ∧ 1 / 10 ≤ ‖y - spot‖} =
      ι '' {x | x ∈ FoamCat.KirbyColour.flatTorus ∧
        1 / 10 ≤ ‖x - FoamCat.KirbyColour.flatSpot‖} := by
    have hmem : ∀ x, ι x ∈ torusSet ↔ x ∈ FoamCat.KirbyColour.flatTorus := fun x => by
      show (ι x) 3 = 0 ∧ torusEq (ι x) = 0 ↔ _ = _
      simp [hι, torusEq, radial, bump, sub_eq_zero]
    have hnorm : ∀ x, ‖ι x - spot‖ = ‖x - FoamCat.KirbyColour.flatSpot‖ := fun x => by
      rw [hsub, norm_coords_three]
    ext y
    constructor
    · rintro ⟨hy, hd⟩
      have e : ι !₂[y 0, y 1, y 2] = y := by
        ext i; fin_cases i <;> simp [hι, hy.1]
      rw [← e] at hy hd ⊢
      exact ⟨_, ⟨(hmem _).1 hy, hnorm _ ▸ hd⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hd⟩, rfl⟩
      exact ⟨(hmem x).2 hx, (hnorm x).symm ▸ hd⟩
  rw [carrier, himg, FoamCat.KirbyColour.standardHandle, image_image, image_image]
  exact image_congr fun x _ => hinv x

theorem ne_spot_of_far {y : E4} (h : 1 / 10 ≤ ‖y - spot‖) : y ≠ spot := fun e => by
  rw [e, sub_self, norm_zero] at h
  norm_num at h

theorem mem_carrier_iff {z : E4} :
    z ∈ carrier ↔ z ≠ 0 ∧ ‖z‖ ≤ 1 ∧ uninvert z ∈ torusSet := by
  constructor
  · rintro ⟨y, ⟨hy, hd⟩, rfl⟩
    have hne := ne_spot_of_far hd
    refine ⟨invert_ne_zero hne, ?_, by rwa [uninvert_invert hne]⟩
    rw [norm_invert]
    exact inv_le_one_of_one_le₀ (by linarith)
  · rintro ⟨h0, h1, h⟩
    refine ⟨_, ⟨h, ?_⟩, invert_uninvert h0⟩
    rw [norm_uninvert_sub, one_div]
    exact inv_anti₀ (by positivity) (by linarith)

theorem isCompact_torusSet : IsCompact torusSet := by
  have hcl : IsClosed torusSet :=
    (isClosed_eq (contDiff_coord 3).continuous continuous_const).inter
      (isClosed_eq contDiff_torusEq.continuous continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hcl
    (isBounded_iff_forall_norm_le.2 ⟨3, fun y hy => ?_⟩)
  obtain ⟨h1, h2⟩ :=
    FoamCat.FlatSpotTorus.bounds (y := (y 0, y 1, y 2)) ((torusEq_eq y ▸ hy.2).le)
  simp only at h1 h2
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, hy.1]
  nlinarith

theorem isCompact_carrier : IsCompact carrier := by
  refine IsCompact.image_of_continuousOn ?_ fun y hy =>
    (contDiffAt_invert (ne_spot_of_far hy.2)).continuousAt.continuousWithinAt
  exact isCompact_torusSet.inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)

/-! ### The half width -/

/-- The half width of the torus at the height `z`. -/
def halfWidth (z : ℝ) : ℝ := √(1 + 1 / Real.log (2 / (1 - z ^ 2)))

theorem one_le_halfWidth {z : ℝ} (h : |z| ≤ 1) : 1 ≤ halfWidth z := by
  refine Real.one_le_sqrt.2 (le_add_of_nonneg_right (div_nonneg zero_le_one ?_))
  rcases h.lt_or_eq with h' | h'
  · have : z ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one z).2 h'
    exact Real.log_nonneg ((one_le_div (by linarith)).2 (by nlinarith [sq_nonneg z]))
  · rw [show 1 - z ^ 2 = 0 by nlinarith [sq_abs z], div_zero, Real.log_zero]

theorem halfWidth_of_abs_eq_one {z : ℝ} (h : |z| = 1) : halfWidth z = 1 := by
  simp [halfWidth, show 1 - z ^ 2 = 0 by nlinarith [sq_abs z]]

theorem log_pos_of_abs_lt_one {z : ℝ} (h : |z| < 1) :
    Real.log 2 ≤ Real.log (2 / (1 - z ^ 2)) ∧ 0 < Real.log (2 / (1 - z ^ 2)) := by
  have hz : z ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one z).2 h
  have h2 : Real.log 2 ≤ Real.log (2 / (1 - z ^ 2)) :=
    Real.log_le_log two_pos ((le_div_iff₀ (by linarith)).2 (by nlinarith [sq_nonneg z]))
  exact ⟨h2, (Real.log_pos one_lt_two).trans_le h2⟩

theorem one_lt_halfWidth {z : ℝ} (h : |z| < 1) : 1 < halfWidth z := by
  have := (log_pos_of_abs_lt_one h).2
  rw [halfWidth, Real.lt_sqrt zero_le_one, one_pow]
  exact lt_add_of_pos_right 1 (by positivity)

theorem halfWidth_sq {z : ℝ} (h : |z| < 1) :
    halfWidth z ^ 2 = 1 + 1 / Real.log (2 / (1 - z ^ 2)) := by
  have := (log_pos_of_abs_lt_one h).2
  exact Real.sq_sqrt (by positivity)

/-- The half width solves the equation of the profile. -/
theorem bump_halfWidth {z : ℝ} (h : |z| ≤ 1) : bump (halfWidth z ^ 2) = 1 - z ^ 2 := by
  rcases h.lt_or_eq with h' | h'
  · have hz : z ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one z).2 h'
    have hL := (log_pos_of_abs_lt_one h').2
    rw [halfWidth_sq h', bump, add_sub_cancel_left, expNegInvGlue,
      if_neg (not_le.2 (by positivity)), one_div, inv_inv, Real.exp_neg,
      Real.exp_log (div_pos two_pos (by linarith))]
    field_simp
  · rw [halfWidth_of_abs_eq_one h', FoamCat.FlatSpotTorus.bump_of_le (by norm_num)]
    nlinarith [sq_abs z]

theorem halfWidth_le {z : ℝ} (h : |z| ≤ 1) : halfWidth z ≤ 8 / 5 := by
  rcases h.lt_or_eq with h' | h'
  · obtain ⟨h2, hL⟩ := log_pos_of_abs_lt_one h'
    refine (sq_le_sq₀ (zero_le_one.trans (one_le_halfWidth h)) (by norm_num)).1 ?_
    rw [halfWidth_sq h']
    have h3 : (2 / 3 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have : 1 / Real.log (2 / (1 - z ^ 2)) ≤ 3 / 2 :=
      (one_div_le_one_div_of_le (by norm_num) (h3.le.trans h2)).trans (by norm_num)
    linarith
  · rw [halfWidth_of_abs_eq_one h']
    norm_num

/-- A point of the meridian lies at the half width or on one of the flat segments. -/
theorem bump_add_sq_eq_one_iff {u z : ℝ} :
    bump (u ^ 2) + z ^ 2 = 1 ↔ |z| ≤ 1 ∧ (|u| = halfWidth z ∨ |z| = 1 ∧ |u| ≤ 1) := by
  constructor
  · intro h
    have hz : |z| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      linarith [FoamCat.FlatSpotTorus.bump_nonneg (u ^ 2)]
    refine ⟨hz, ?_⟩
    rcases hz.lt_or_eq with h' | h'
    · refine Or.inl ?_
      have hw := bump_halfWidth hz
      have hz2 : z ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one z).2 h'
      have hb : bump (u ^ 2) = bump (halfWidth z ^ 2) := by linarith
      rcases lt_trichotomy (u ^ 2) (halfWidth z ^ 2) with e | e | e
      · exact absurd hb (FoamCat.FlatSpotTorus.bump_lt_bump e (by linarith)).ne
      · rw [← Real.sqrt_sq_eq_abs, e, Real.sqrt_sq (zero_le_one.trans (one_le_halfWidth hz))]
      · exact absurd hb (FoamCat.FlatSpotTorus.bump_lt_bump e (by linarith)).ne'
    · refine Or.inr ⟨h', not_lt.1 fun hu => ?_⟩
      have hb : bump (u ^ 2) = 0 := by nlinarith [sq_abs z]
      have : 0 < bump (u ^ 2) := mul_pos two_pos
        (expNegInvGlue.pos_of_pos (by nlinarith [sq_abs u, abs_nonneg u]))
      linarith
  · rintro ⟨hz, h | ⟨h1, h2⟩⟩
    · rw [← sq_abs u, h, bump_halfWidth hz, sub_add_cancel]
    · rw [FoamCat.FlatSpotTorus.bump_of_le ((sq_le_one_iff_abs_le_one u).2 h2), zero_add,
        ← sq_abs z, h1, one_pow]

theorem mem_torusSet_iff {y : E4} :
    y ∈ torusSet ↔ y 3 = 0 ∧ |y 2| ≤ 1 ∧
      (|radial y - 4| = halfWidth (y 2) ∨ |y 2| = 1 ∧ |radial y - 4| ≤ 1) := by
  rw [show y ∈ torusSet ↔ y 3 = 0 ∧ torusEq y = 0 from Iff.rfl, torusEq, sub_eq_zero,
    bump_add_sq_eq_one_iff]

theorem radial_bounds {y : E4} (hy : y ∈ torusSet) :
    12 / 5 ≤ radial y ∧ radial y ≤ 28 / 5 := by
  obtain ⟨-, h2, h⟩ := mem_torusSet_iff.1 hy
  have hw := halfWidth_le h2
  have : |radial y - 4| ≤ 8 / 5 := by
    rcases h with h | ⟨-, h⟩ <;> linarith
  rw [abs_le] at this
  constructor <;> linarith [this.1, this.2]

/-- Near the rim the torus is the plane `y₂ = 1`. -/
theorem mem_torusSet_iff_of_near {y : E4} (h : ‖y - spot‖ ≤ 1 / 5) :
    y ∈ torusSet ↔ y 3 = 0 ∧ y 2 = 1 := by
  have h2 : ‖y - spot‖ ^ 2 ≤ 1 / 25 := by nlinarith [norm_nonneg (y - spot)]
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, spot] at h2
  have he : torusEq y = y 2 ^ 2 - 1 := by
    rw [torusEq_eq]
    exact FoamCat.FlatSpotTorus.torusFun_eq_of_near (by nlinarith [sq_nonneg (y 3)])
  show y 3 = 0 ∧ torusEq y = 0 ↔ _
  rw [he, sub_eq_zero, sq_eq_one_iff]
  refine and_congr_right fun _ => ⟨fun h' => h'.resolve_right fun e => ?_, Or.inl⟩
  rw [e] at h2
  nlinarith [sq_nonneg (y 0 - 2), sq_nonneg (y 1), sq_nonneg (y 3)]

/-- Near the rim the handle is the plane of the flat disc. -/
theorem mem_carrier_iff_of_half_le {z : E4} (hz : 1 / 2 ≤ ‖z‖) :
    z ∈ carrier ↔ ‖z‖ ≤ 1 ∧ z 2 = 0 ∧ z 3 = 0 := by
  have h0 : z ≠ 0 := fun e => by rw [e, norm_zero] at hz; norm_num at hz
  have hd : ‖uninvert z - spot‖ ≤ 1 / 5 := by
    rw [norm_uninvert_sub, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  rw [mem_carrier_iff, mem_torusSet_iff_of_near hd]
  have e : uninvert z 3 = (10 * ‖z‖ ^ 2)⁻¹ * z 3 ∧
      uninvert z 2 = 1 + (10 * ‖z‖ ^ 2)⁻¹ * z 2 := by simp [uninvert, spot]
  rw [e.1, e.2, mul_eq_zero, add_eq_left, mul_eq_zero]
  simp [h0, and_comm]

end Lasagna.StandardHandle

end
