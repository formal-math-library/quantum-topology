/-
The twist and the hole of the model crosscap.
-/
import Canon.Lemmas.GordonLitherland.Setup
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The twist and the hole of the model crosscap

The model crosscap is the half-plane `y₀ = 0`, `y₁ ≥ -2` with a star-shaped hole about the origin,
twisted by half a turn in the short neck between the hole and the edge.  This file has the two
functions of the angle that describe it and the parametrisation of the band round the hole.

## Main definitions

* `Knot.GordonLitherland.Crosscap.twist`: the angle by which the band has turned.
* `Knot.GordonLitherland.Crosscap.holeRadius`: the radius of the hole.
* `Knot.GordonLitherland.Crosscap.bandPt`: the points of the band.
-/

open Set Real
open scoped ContDiff Topology

noncomputable section

namespace Knot.GordonLitherland.Crosscap

/-- The point with height `z` over the point `(X, Y)` of the plane. -/
def vec (z X Y : ℝ) : E3 := !₂[z, X, Y]

/-- The height of a point of the model. -/
@[simp] theorem vec_zero (z X Y : ℝ) : vec z X Y 0 = z := rfl

/-- The first coordinate in the plane. -/
@[simp] theorem vec_one (z X Y : ℝ) : vec z X Y 1 = X := rfl

/-- The second coordinate in the plane. -/
@[simp] theorem vec_two (z X Y : ℝ) : vec z X Y 2 = Y := rfl

/-- Every point is given by its three coordinates. -/
theorem vec_eta (p : E3) : vec (p 0) (p 1) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

/-- A point with given coordinates is the vector of them. -/
theorem eq_vec_iff {p : E3} {z X Y : ℝ} : p = vec z X Y ↔ p 0 = z ∧ p 1 = X ∧ p 2 = Y :=
  ⟨fun h => h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨h0, h1, h2⟩ => by rw [← vec_eta p, h0, h1, h2]⟩

/-- A curve with smooth coordinates is smooth. -/
theorem contDiff_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z X Y : E → ℝ}
    (hz : ContDiff ℝ ∞ z) (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ fun x => vec (z x) (X x) (Y x) :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> assumption

/-- The angle by which the band has turned at the polar angle `θ`: it grows by half a turn over
every full turn, in a short interval about the odd multiples of `π`. -/
def twist (θ : ℝ) : ℝ :=
  π * (⌊θ / (2 * π)⌋ + smoothTransition (8 * (θ - ⌊θ / (2 * π)⌋ * (2 * π) - π) + 1 / 2))

/-- The twist of a parameter in a given turn. -/
theorem twist_of_mem {θ : ℝ} {k : ℤ} (h : θ - k * (2 * π) ∈ Ico 0 (2 * π)) :
    twist θ = π * (k + smoothTransition (8 * (θ - k * (2 * π) - π) + 1 / 2)) := by
  have hk : ⌊θ / (2 * π)⌋ = k := by
    rw [Int.floor_eq_iff, le_div_iff₀ two_pi_pos, div_lt_iff₀ two_pi_pos]
    constructor <;> linarith [h.1, h.2]
  rw [twist, hk]

/-- The twist grows by half a turn over a full turn. -/
theorem twist_add_two_pi (θ : ℝ) : twist (θ + 2 * π) = twist θ + π := by
  have hk : ⌊(θ + 2 * π) / (2 * π)⌋ = ⌊θ / (2 * π)⌋ + 1 := by
    rw [add_div, div_self two_pi_pos.ne', Int.floor_add_one]
  rw [twist, twist, hk]
  push_cast
  ring_nf

/-- The twist grows by `k` half turns over `k` full turns. -/
theorem twist_add_int_mul (θ : ℝ) (k : ℤ) : twist (θ + k * (2 * π)) = twist θ + k * π := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢
    rw [add_mul, one_mul, ← add_assoc, twist_add_two_pi, ih]
    ring
  | pred i ih =>
    push_cast at ih ⊢
    have h := twist_add_two_pi (θ + (-(i : ℝ) - 1) * (2 * π))
    rw [show θ + (-(i : ℝ) - 1) * (2 * π) + 2 * π = θ + -(i : ℝ) * (2 * π) by ring, ih] at h
    linarith

/-- Away from the odd multiples of `π` there is no twist. -/
theorem twist_eq_zero {θ : ℝ} (h : |θ| ≤ π - 1 / 16) : twist θ = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have := pi_pos
  rcases le_or_gt 0 θ with h0 | h0
  · rw [twist_of_mem (k := 0) (by constructor <;> norm_num <;> linarith),
      smoothTransition.zero_of_nonpos (by norm_num; linarith)]
    simp
  · rw [twist_of_mem (k := -1) (by constructor <;> norm_num <;> linarith),
      smoothTransition.one_of_one_le (by norm_num; linarith)]
    simp

/-- On the first turn the twist is between none and half a turn. -/
theorem twist_mem_Icc {θ : ℝ} (h : θ ∈ Ico 0 (2 * π)) : twist θ ∈ Icc 0 π := by
  rw [twist_of_mem (k := 0) (by simpa using h)]
  have h0 := smoothTransition.nonneg (8 * (θ - ((0 : ℤ) : ℝ) * (2 * π) - π) + 1 / 2)
  have h1 := smoothTransition.le_one (8 * (θ - ((0 : ℤ) : ℝ) * (2 * π) - π) + 1 / 2)
  push_cast at h0 h1 ⊢
  constructor <;> nlinarith [pi_pos]

/-- The twist is smooth. -/
theorem contDiff_twist : ContDiff ℝ ∞ twist := by
  refine contDiff_iff_contDiffAt.2 fun θ₀ => ?_
  have hp := pi_pos
  set k : ℤ := ⌊θ₀ / (2 * π)⌋ with hk
  have hk1 : (k : ℝ) * (2 * π) ≤ θ₀ := by
    rw [hk]; exact (le_div_iff₀ two_pi_pos).1 (Int.floor_le _)
  have hk2 : θ₀ < ((k : ℝ) + 1) * (2 * π) := by
    rw [hk]; exact (div_lt_iff₀ two_pi_pos).1 (Int.lt_floor_add_one _)
  have h16 : (1 : ℝ) / 16 < π := by linarith [pi_gt_three]
  rcases lt_or_ge |θ₀ - k * (2 * π)| (π - 1 / 16) with h | h
  · refine (contDiffAt_const (c := (k : ℝ) * π)).congr_of_eventuallyEq ?_
    filter_upwards [((by fun_prop : Continuous fun θ => |θ - k * (2 * π)|).continuousAt).eventually
      (eventually_lt_nhds h)] with θ hθ
    have := twist_add_int_mul (θ - k * (2 * π)) k
    rw [sub_add_cancel] at this
    rw [this, twist_eq_zero (le_of_lt hθ), zero_add]
  · have hlo : (k : ℝ) * (2 * π) < θ₀ := by
      rcases hk1.lt_or_eq with h' | h'
      · exact h'
      · rw [h', sub_self, abs_zero] at h; linarith
    refine (ContDiffAt.congr_of_eventuallyEq ?_ (f₁ := twist) (f := fun θ =>
      π * (k + smoothTransition (8 * (θ - k * (2 * π) - π) + 1 / 2))) ?_)
    · exact (contDiff_const.mul (contDiff_const.add (smoothTransition.contDiff.comp
        ((contDiff_const.mul ((contDiff_id.sub contDiff_const).sub contDiff_const)).add
          contDiff_const)))).contDiffAt
    · filter_upwards [Ioo_mem_nhds hlo hk2] with θ hθ
      exact twist_of_mem ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- Opposite directions of the band at the same point of the plane. -/
theorem cos_twist_add_two_pi (θ : ℝ) : cos (twist (θ + 2 * π)) = -cos (twist θ) := by
  rw [twist_add_two_pi, cos_add_pi]

/-- Opposite heights of the band at the same point of the plane. -/
theorem sin_twist_add_two_pi (θ : ℝ) : sin (twist (θ + 2 * π)) = -sin (twist θ) := by
  rw [twist_add_two_pi, sin_add_pi]

/-- The twist as a function of the slope `q` in the neck. -/
def neckTwist (q : ℝ) : ℝ := twist (π - arctan q)

/-- The twist in the neck is smooth. -/
theorem contDiff_neckTwist : ContDiff ℝ ∞ neckTwist :=
  contDiff_twist.comp (contDiff_const.sub contDiff_arctan)

/-- The angle of a slope of at least a tenth is at least a sixteenth. -/
theorem le_arctan_of_le {q : ℝ} (hq : 1 / 10 ≤ q) : 1 / 16 ≤ arctan q := by
  have h1 : sin (1 / 16 : ℝ) ≤ 1 / 16 := sin_le (by norm_num)
  have h2 := one_sub_sq_div_two_le_cos (x := (1 / 16 : ℝ))
  have h3 : tan (1 / 16 : ℝ) ≤ 1 / 10 := by
    rw [tan_eq_sin_div_cos, div_le_iff₀ (by nlinarith)]
    nlinarith
  rw [← arctan_tan (x := (1 / 16 : ℝ)) (by linarith [pi_gt_three]) (by linarith [pi_gt_three])]
  exact arctan_strictMono.monotone (h3.trans hq)

/-- Above the neck the band lies flat. -/
theorem neckTwist_of_ge {q : ℝ} (hq : 1 / 10 ≤ q) : neckTwist q = 0 := by
  refine twist_eq_zero (abs_le.2 ⟨?_, ?_⟩)
  · linarith [(arctan_mem_Ioo q).2, pi_gt_three]
  · linarith [le_arctan_of_le hq]

/-- Below the neck the band lies flat, turned over. -/
theorem neckTwist_of_le {q : ℝ} (hq : q ≤ -(1 / 10)) : neckTwist q = π := by
  have h := twist_add_two_pi (-π - arctan q)
  rw [show -π - arctan q + 2 * π = π - arctan q by ring] at h
  rw [neckTwist, h, twist_eq_zero (abs_le.2 ⟨?_, ?_⟩), zero_add]
  · have := le_arctan_of_le (q := -q) (by linarith)
    rw [arctan_neg] at this
    linarith
  · linarith [(arctan_mem_Ioo q).1, pi_gt_three]

/-- Outside the neck the band lies flat. -/
theorem sin_neckTwist {q : ℝ} (hq : 1 / 10 ≤ |q|) : sin (neckTwist q) = 0 := by
  rcases le_abs.1 hq with h | h
  · rw [neckTwist_of_ge h, sin_zero]
  · rw [neckTwist_of_le (by linarith), sin_pi]

/-- The radius of the hole as a function of the cosine of the angle. -/
def holeProfile (c : ℝ) : ℝ := 1 + smoothTransition (-10 * c - 8) * (-c⁻¹ - 1)

/-- The radius of the hole is smooth in the cosine. -/
theorem contDiff_holeProfile : ContDiff ℝ ∞ holeProfile := by
  refine contDiff_iff_contDiffAt.2 fun c => ?_
  rcases eq_or_ne c 0 with rfl | hc
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (show (-(4 / 5) : ℝ) < 0 by norm_num)] with x hx
    rw [holeProfile, smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
  · exact contDiffAt_const.add (((smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt).mul
        ((contDiffAt_inv ℝ hc).neg.sub contDiffAt_const))

/-- Bounds on the radius of the hole. -/
theorem holeProfile_bounds {c : ℝ} (h1 : -1 ≤ c) :
    1 ≤ holeProfile c ∧ holeProfile c ≤ 5 / 4 ∧ holeProfile c * -c ≤ 1 := by
  set β := smoothTransition (-10 * c - 8) with hβ
  have h0 : 0 ≤ β := smoothTransition.nonneg _
  have h01 : β ≤ 1 := smoothTransition.le_one _
  rcases lt_or_ge c (-(4 / 5)) with hc | hc
  · have hc0 : c < 0 := by linarith
    have hmul : c⁻¹ * c = 1 := inv_mul_cancel₀ hc0.ne
    have hi0 : c⁻¹ < 0 := inv_lt_zero.2 hc0
    have hi1 : c⁻¹ ≤ -1 := by nlinarith
    have hi2 : -(5 / 4) ≤ c⁻¹ := by nlinarith
    have he : holeProfile c * -c = -c + β * (1 + c) := by
      rw [holeProfile, ← hβ]; linear_combination β * hmul
    refine ⟨?_, ?_, he ▸ by nlinarith⟩ <;> rw [holeProfile, ← hβ] <;> nlinarith
  · have hz : β = 0 := smoothTransition.zero_of_nonpos (by linarith)
    simp only [holeProfile, ← hβ, hz, zero_mul, add_zero, one_mul]
    exact ⟨le_rfl, by norm_num, by linarith⟩

/-- In the neck the hole has a straight edge. -/
theorem holeProfile_of_le {c : ℝ} (h2 : c ≤ -(9 / 10)) : holeProfile c = -c⁻¹ := by
  rw [holeProfile, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The radius of the hole in the direction `θ`. -/
def holeRadius (θ : ℝ) : ℝ := holeProfile (cos θ)

/-- The radius of the hole is smooth. -/
theorem contDiff_holeRadius : ContDiff ℝ ∞ holeRadius :=
  contDiff_holeProfile.comp contDiff_cos

/-- The radius of the hole has period a full turn. -/
theorem holeRadius_add_two_pi (θ : ℝ) : holeRadius (θ + 2 * π) = holeRadius θ := by
  rw [holeRadius, holeRadius, cos_add_two_pi]

/-- Bounds on the radius of the hole in a direction. -/
theorem holeRadius_bounds (θ : ℝ) :
    1 ≤ holeRadius θ ∧ holeRadius θ ≤ 5 / 4 ∧ holeRadius θ * -cos θ ≤ 1 :=
  holeProfile_bounds (neg_one_le_cos θ)

/-- The distance from the axis of the model. -/
def planeRadius (θ a : ℝ) : ℝ := (3 / 2 + a * cos (twist θ)) * holeRadius θ

/-- The point at distance `a` from the core of the band, at the angle `θ`. -/
def bandPt (θ a : ℝ) : E3 :=
  vec (a * sin (twist θ)) (planeRadius θ a * cos θ) (planeRadius θ a * sin θ)

/-- The band closes up with a half turn. -/
theorem bandPt_add_two_pi (θ a : ℝ) : bandPt (θ + 2 * π) a = bandPt θ (-a) := by
  simp only [bandPt, planeRadius, cos_twist_add_two_pi, sin_twist_add_two_pi,
    holeRadius_add_two_pi, cos_add_two_pi, sin_add_two_pi, mul_neg, neg_mul]

/-- The band is smooth in the angle. -/
theorem contDiff_bandPt (a : ℝ) : ContDiff ℝ ∞ fun θ => bandPt θ a := by
  have hr : ContDiff ℝ ∞ fun θ => planeRadius θ a :=
    (contDiff_const.add (contDiff_const.mul contDiff_twist.cos)).mul contDiff_holeRadius
  exact contDiff_vec (contDiff_const.mul contDiff_twist.sin) (hr.mul contDiff_cos)
    (hr.mul contDiff_sin)

/-- Bounds on the distance from the axis along the band. -/
theorem planeRadius_bounds {θ a : ℝ} (ha : |a| ≤ 1 / 2) :
    1 ≤ planeRadius θ a ∧ planeRadius θ a ≤ 5 / 2 := by
  obtain ⟨h1, h2, -⟩ := holeRadius_bounds θ
  have hc : |a * cos (twist θ)| ≤ 1 / 2 := by
    rw [abs_mul]
    nlinarith [abs_nonneg a, abs_cos_le_one (twist θ), abs_nonneg (cos (twist θ))]
  obtain ⟨h3, h4⟩ := abs_le.1 hc
  constructor <;> unfold planeRadius <;> nlinarith

/-- The cosine in a direction of the neck. -/
theorem cos_pi_sub_arctan (q : ℝ) : cos (π - arctan q) = -(1 / √(1 + q ^ 2)) := by
  rw [cos_pi_sub, cos_arctan]

/-- The sine in a direction of the neck. -/
theorem sin_pi_sub_arctan (q : ℝ) : sin (π - arctan q) = q / √(1 + q ^ 2) := by
  rw [sin_pi_sub, sin_arctan]

/-- A direction of the neck has cosine close to `-1`. -/
theorem one_div_sqrt_ge {q : ℝ} (hq : |q| ≤ 1 / 4) : 9 / 10 ≤ 1 / √(1 + q ^ 2) := by
  have h2 : q ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs]; nlinarith [abs_nonneg q]
  rw [le_div_iff₀ (sqrt_pos.2 (by positivity))]
  have h3 : √(1 + q ^ 2) ≤ 10 / 9 := by
    rw [sqrt_le_iff]; exact ⟨by norm_num, by nlinarith⟩
  linarith

/-- The band in the neck: a segment across the ray of slope `q`, turned by `neckTwist q`. -/
theorem bandPt_neck {q : ℝ} (hq : |q| ≤ 1 / 4) (a : ℝ) :
    bandPt (π - arctan q) a = vec (a * sin (neckTwist q))
      (-(3 / 2 + a * cos (neckTwist q))) ((3 / 2 + a * cos (neckTwist q)) * q) := by
  have hs : 0 < √(1 + q ^ 2) := sqrt_pos.2 (by positivity)
  have hR : holeRadius (π - arctan q) = √(1 + q ^ 2) := by
    rw [holeRadius, cos_pi_sub_arctan, holeProfile_of_le (by linarith [one_div_sqrt_ge hq]),
      inv_neg, neg_neg, one_div, inv_inv]
  simp only [bandPt, planeRadius, hR, cos_pi_sub_arctan, sin_pi_sub_arctan, neckTwist]
  congr 1 <;> field_simp

/-- A slope in the neck comes from an angle next to `π`, and conversely away from the neck the
band lies flat. -/
theorem exists_neck_or_flat (θ : ℝ) :
    (∃ (q : ℝ) (k : ℤ), |q| ≤ 1 / 8 ∧ θ = π - arctan q + k * (2 * π)) ∨
      (sin (twist θ) = 0 ∧ -cos θ ≤ 8 * |sin θ|) := by
  have hp := pi_pos
  set k : ℤ := ⌊θ / (2 * π)⌋
  have hk1 : (k : ℝ) * (2 * π) ≤ θ := (le_div_iff₀ two_pi_pos).1 (Int.floor_le _)
  have hk2 : θ < ((k : ℝ) + 1) * (2 * π) := (div_lt_iff₀ two_pi_pos).1 (Int.lt_floor_add_one _)
  set a := π - (θ - k * (2 * π)) with ha
  have hθ : θ = π - a + k * (2 * π) := by rw [ha]; ring
  have hcos : cos θ = -cos a := by rw [hθ, cos_add_int_mul_two_pi, cos_pi_sub]
  have hsin : sin θ = sin a := by rw [hθ, sin_add_int_mul_two_pi, sin_pi_sub]
  have hflat : 1 / 16 ≤ |a| → sin (twist θ) = 0 := by
    intro h
    rw [hθ, twist_add_int_mul]
    rcases le_abs.1 h with h' | h'
    · rw [twist_eq_zero (abs_le.2 ⟨by linarith, by linarith⟩), zero_add]
      exact sin_int_mul_pi k
    · have h2 := twist_add_two_pi (-π - a)
      rw [show -π - a + 2 * π = π - a by ring] at h2
      rw [h2, twist_eq_zero (abs_le.2 ⟨by linarith, by linarith⟩), zero_add,
        show π + (k : ℝ) * π = ((1 + k : ℤ) : ℝ) * π by push_cast; ring]
      exact sin_int_mul_pi _
  by_cases hin : |a| < π / 2 ∧ |tan a| ≤ 1 / 8
  · obtain ⟨h1, h2⟩ := abs_lt.1 hin.1
    exact Or.inl ⟨tan a, k, hin.2, by rw [arctan_tan h1 h2]; exact hθ⟩
  · refine Or.inr ⟨hflat ?_, ?_⟩
    · by_contra h
      push Not at h
      obtain ⟨h1, h2⟩ := abs_lt.1 h
      refine hin ⟨by linarith [pi_gt_three], abs_le.2 ⟨?_, ?_⟩⟩
      · by_contra h'
        push Not at h'
        have := le_arctan_of_le (q := -tan a) (by linarith)
        rw [← tan_neg, arctan_tan (by linarith [pi_gt_three]) (by linarith [pi_gt_three])] at this
        linarith
      · by_contra h'
        push Not at h'
        have := le_arctan_of_le (q := tan a) (by linarith)
        rw [arctan_tan (by linarith [pi_gt_three]) (by linarith [pi_gt_three])] at this
        linarith
    · rw [hcos, hsin, neg_neg]
      rcases le_or_gt (cos a) 0 with hc | hc
      · linarith [abs_nonneg (sin a)]
      · have hlt : |a| < π / 2 := by
          by_contra h
          push Not at h
          have := cos_nonpos_of_pi_div_two_le_of_le h (show |a| ≤ π + π / 2 by
            rw [abs_le]; constructor <;> linarith)
          rw [cos_abs] at this
          linarith
        have ht : 1 / 8 < |tan a| := lt_of_not_ge fun h => hin ⟨hlt, h⟩
        rw [tan_eq_sin_div_cos, abs_div, abs_of_pos hc, lt_div_iff₀ hc] at ht
        linarith

end Knot.GordonLitherland.Crosscap
