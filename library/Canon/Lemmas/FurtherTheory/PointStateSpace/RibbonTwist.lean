/-
A twist of space along the first axis with compact support, by a full turn on a thin ellipse.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The ribbon twist

The points of `ℝ × ℝ × ℝ` are a height and two coordinates across.  The ribbon twist turns each
ellipse with the semiaxes `α` and `b h` at the height `h` by an angle which is a full turn from
the height `-δ` up to the height `1/256`, drops to none at `1/128`, and vanishes outside a box.
So it fixes every point of the rectangle `[-δ, 0] × [-α, α] × {0}`, and it winds the segment
`{h} × [-α, α] × {0}` once backwards as `h` runs from `0` to `1/128`.

## Main results

* `FurtherTheory.RibbonTwist.exists_diffeomorph`: such a twist.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherTheory.RibbonTwist

/-- The part of a turn made at the height `h` on the segment: none up to `1/256`, all from
`1/128` on. -/
def turn (h : ℝ) : ℝ := Real.smoothTransition (256 * h - 1)

/-- The turn is smooth. -/
theorem contDiff_turn : ContDiff ℝ ∞ turn :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- No turn is made up to `1/256`. -/
theorem turn_of_le {h : ℝ} (hh : h ≤ 1 / 256) : turn h = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The whole turn is made from `1/128` on. -/
theorem turn_of_ge {h : ℝ} (hh : 1 / 128 ≤ h) : turn h = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The shape of a twist: the semiaxis `α` along the segment, the thin semiaxis `β` across it, the
depth `δ`, and the margins `η` below and `ν` around. -/
structure Shape where
  /-- The semiaxis along the segment. -/
  α : ℝ
  /-- The semiaxis across, at the nonpositive heights. -/
  β : ℝ
  /-- The depth of the full turn. -/
  δ : ℝ
  /-- The margin below. -/
  η : ℝ
  /-- The margin around. -/
  ν : ℝ
  α_pos : 0 < α
  β_pos : 0 < β
  δ_nonneg : 0 ≤ δ
  η_pos : 0 < η
  one_lt_ν : 1 < ν

variable (S : Shape)

/-- The semiaxis across at the height `h`. -/
def Shape.width (h : ℝ) : ℝ := S.β + (S.α - S.β) * Real.smoothTransition (256 * h)

/-- The width is positive. -/
theorem Shape.width_pos (h : ℝ) : 0 < S.width h := by
  have h0 := Real.smoothTransition.nonneg (256 * h)
  have h1 := Real.smoothTransition.le_one (256 * h)
  simp only [Shape.width]
  nlinarith [S.α_pos, S.β_pos, mul_nonneg h0 S.α_pos.le,
    mul_nonneg (sub_nonneg.2 h1) S.β_pos.le]

/-- The width is smooth. -/
theorem Shape.contDiff_width : ContDiff ℝ ∞ S.width :=
  contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)))

/-- The square of the elliptic radius. -/
def Shape.radius (q : ℝ × ℝ × ℝ) : ℝ := (q.2.1 / S.α) ^ 2 + (q.2.2 / S.width q.1) ^ 2

/-- The angle of the twist. -/
def Shape.angle (q : ℝ × ℝ × ℝ) : ℝ :=
  2 * Real.pi * Real.smoothTransition ((q.1 + S.δ + S.η) / S.η) * (1 - turn q.1) *
    Real.smoothTransition ((S.ν ^ 2 - S.radius q) / (S.ν ^ 2 - 1))

/-- The elliptic rotation at the height of `q` by the angle `θ`. -/
def Shape.rotate (θ : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1, Real.cos θ * q.2.1 - S.α / S.width q.1 * (Real.sin θ * q.2.2),
    S.width q.1 / S.α * (Real.sin θ * q.2.1) + Real.cos θ * q.2.2)

/-- Rotations keep the elliptic radius. -/
theorem Shape.radius_rotate (θ : ℝ) (q : ℝ × ℝ × ℝ) :
    S.radius (S.rotate θ q) = S.radius q := by
  have ha := S.α_pos.ne'
  have hb := (S.width_pos q.1).ne'
  simp only [Shape.radius, Shape.rotate]
  field_simp
  linear_combination ((q.2.1 * S.width q.1) ^ 2 + (S.α * q.2.2) ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Opposite rotations cancel. -/
theorem Shape.rotate_rotate_neg (θ : ℝ) (q : ℝ × ℝ × ℝ) :
    S.rotate (-θ) (S.rotate θ q) = q := by
  have ha := S.α_pos.ne'
  have hb := (S.width_pos q.1).ne'
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [Shape.rotate, Real.cos_neg, Real.sin_neg]
    field_simp
    linear_combination q.2.1 * S.width q.1 * Real.cos_sq_add_sin_sq θ
  · simp only [Shape.rotate, Real.cos_neg, Real.sin_neg]
    field_simp
    linear_combination q.2.2 * S.α * Real.cos_sq_add_sin_sq θ

/-- The twist by the sign `e`. -/
def Shape.twist (e : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := S.rotate (e * S.angle q) q

/-- Opposite twists cancel. -/
theorem Shape.twist_neg_twist (e : ℝ) (q : ℝ × ℝ × ℝ) :
    S.twist (-e) (S.twist e q) = q := by
  have h : S.angle (S.twist e q) = S.angle q := by
    unfold Shape.angle Shape.twist
    rw [S.radius_rotate]
    rfl
  rw [Shape.twist, h, neg_mul]
  exact S.rotate_rotate_neg _ q

/-- The twist is smooth. -/
theorem Shape.contDiff_twist (e : ℝ) : ContDiff ℝ ∞ (S.twist e) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  have hw : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => S.width q.1 :=
    S.contDiff_width.comp contDiff_fst
  have hw0 : ∀ q : ℝ × ℝ × ℝ, S.width q.1 ≠ 0 := fun q => (S.width_pos q.1).ne'
  have hr : ContDiff ℝ ∞ S.radius :=
    ((h1.div_const _).pow 2).add ((h2.div hw hw0).pow 2)
  have ht : ContDiff ℝ ∞ fun q => e * S.angle q :=
    contDiff_const.mul (((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (((contDiff_fst.add contDiff_const).add contDiff_const).div_const _))).mul
        (contDiff_const.sub (contDiff_turn.comp contDiff_fst))).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub hr).div_const _)))
  have hc := Real.contDiff_cos.comp ht
  have hs := Real.contDiff_sin.comp ht
  exact contDiff_fst.prodMk (((hc.mul h1).sub ((contDiff_const.div hw hw0).mul (hs.mul h2))).prodMk
    (((hw.div_const _).mul (hs.mul h1)).add (hc.mul h2)))

/-- The box of the twist. -/
def Shape.box : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ∈ Icc (-S.δ - S.η) (1 / 128) ∧ q.2.1 ∈ Icc (-(S.ν * S.α)) (S.ν * S.α) ∧
    |q.2.2| ≤ S.ν * S.width q.1}

/-- The box is compact. -/
theorem Shape.isCompact_box : IsCompact S.box := by
  have hc : IsCompact ((fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2 * S.width q.1)) ''
      (Icc (-S.δ - S.η) (1 / 128) ×ˢ
        (Icc (-(S.ν * S.α)) (S.ν * S.α) ×ˢ Icc (-S.ν) S.ν))) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).mul
          (S.contDiff_width.continuous.comp continuous_fst))))
  convert hc using 1
  ext ⟨h, x, y⟩
  have hw := S.width_pos h
  constructor
  · rintro ⟨hh, hx, hy⟩
    refine ⟨(h, x, y / S.width h), ⟨hh, hx, ?_⟩, Prod.ext rfl (Prod.ext rfl ?_)⟩
    · rw [abs_le] at hy
      exact ⟨by rw [le_div_iff₀ hw]; linarith [hy.1],
        by rw [div_le_iff₀ hw]; linarith [hy.2]⟩
    · exact div_mul_cancel₀ _ hw.ne'
  · rintro ⟨⟨h', x', t⟩, ⟨hh, hx, ht⟩, he⟩
    obtain ⟨rfl, he'⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
    refine ⟨hh, hx, ?_⟩
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ht) hw.le

/-- The twist fixes the outside of the box. -/
theorem Shape.twist_eq_self_of_notMem {e : ℝ} {q : ℝ × ℝ × ℝ} (hq : q ∉ S.box) :
    S.twist e q = q := by
  have h0 : S.angle q = 0 := by
    unfold Shape.angle
    by_cases hlo : q.1 < -S.δ - S.η
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) S.η_pos.le), mul_zero, zero_mul, zero_mul]
    by_cases hhi : 1 / 128 < q.1
    · rw [turn_of_ge hhi.le, sub_self, mul_zero, zero_mul]
    have hν : (0 : ℝ) < S.ν ^ 2 - 1 := by nlinarith [S.one_lt_ν]
    have hν0 : 0 < S.ν := by linarith [S.one_lt_ν]
    have hbig : S.ν ^ 2 ≤ S.radius q := by
      by_cases hx : q.2.1 ∈ Icc (-(S.ν * S.α)) (S.ν * S.α)
      · have hy : S.ν * S.width q.1 < |q.2.2| :=
          not_le.1 fun hy => hq ⟨⟨not_lt.1 hlo, not_lt.1 hhi⟩, hx, hy⟩
        have h : S.ν ≤ |q.2.2 / S.width q.1| := by
          rw [abs_div, abs_of_pos (S.width_pos _), le_div_iff₀ (S.width_pos _)]
          exact hy.le
        unfold Shape.radius
        nlinarith [sq_nonneg (q.2.1 / S.α), sq_abs (q.2.2 / S.width q.1)]
      · have h : S.ν ≤ |q.2.1 / S.α| := by
          rw [abs_div, abs_of_pos S.α_pos, le_div_iff₀ S.α_pos]
          exact (not_le.1 fun h => hx (abs_le.1 h)).le
        unfold Shape.radius
        nlinarith [sq_nonneg (q.2.2 / S.width q.1), sq_abs (q.2.1 / S.α)]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hν.le), mul_zero]
  rw [Shape.twist, h0, mul_zero]
  simp [Shape.rotate]

/-- The angle of the twist on the segment. -/
theorem Shape.angle_segment {q : ℝ × ℝ × ℝ} (hh : -S.δ ≤ q.1) (hx : |q.2.1| ≤ S.α)
    (hy : q.2.2 = 0) : S.angle q = 2 * Real.pi * (1 - turn q.1) := by
  have hν : (0 : ℝ) < S.ν ^ 2 - 1 := by nlinarith [S.one_lt_ν]
  have hr : S.radius q ≤ 1 := by
    have h1 : |q.2.1 / S.α| ≤ 1 := by
      rw [abs_div, abs_of_pos S.α_pos]
      exact (div_le_one S.α_pos).2 hx
    rw [Shape.radius, hy, zero_div]
    nlinarith [sq_abs (q.2.1 / S.α), abs_nonneg (q.2.1 / S.α)]
  rw [Shape.angle,
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ S.η_pos]; linarith),
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hν]; linarith), mul_one, mul_one]

/-- **The ribbon twist.**  For every shape there is a diffeomorphism of space with support in a
compact box which fixes the rectangle at the nonpositive heights and winds the segment at the
height `h` by the angle `-2π · turn h`. -/
theorem exists_diffeomorph :
    ∃ Θ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      (∀ q ∉ S.box, Θ q = q) ∧
      (∀ h x, -S.δ ≤ h → h ≤ 0 → |x| ≤ S.α → Θ (h, x, 0) = (h, x, 0)) ∧
      ∀ h x, 0 ≤ h → |x| ≤ S.α → Θ (h, x, 0) =
        (h, x * Real.cos (2 * Real.pi * turn h), -(x * Real.sin (2 * Real.pi * turn h))) := by
  let Θ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    { toFun := S.twist 1
      invFun := S.twist (-1)
      left_inv := S.twist_neg_twist 1
      right_inv := fun q => by simpa using S.twist_neg_twist (-1) q
      contMDiff_toFun := (S.contDiff_twist 1).contMDiff
      contMDiff_invFun := (S.contDiff_twist (-1)).contMDiff }
  refine ⟨Θ, fun q hq => S.twist_eq_self_of_notMem hq, fun h x h0 h1 hx => ?_,
    fun h x h0 hx => ?_⟩ <;> show S.twist 1 (h, x, 0) = _
  · rw [Shape.twist, one_mul, S.angle_segment h0 hx rfl, turn_of_le (by linarith), sub_zero,
      mul_one]
    simp [Shape.rotate]
  · rw [Shape.twist, one_mul, S.angle_segment (by linarith [S.δ_nonneg]) hx rfl, mul_sub,
      mul_one]
    rcases le_or_gt h (1 / 256) with hh | hh
    · simp [turn_of_le hh, Shape.rotate]
    · have hw : S.width h = S.α := by
        rw [Shape.width, Real.smoothTransition.one_of_one_le (by linarith)]
        ring
      simp only [Shape.rotate, hw, Real.cos_two_pi_sub, Real.sin_two_pi_sub,
        div_self S.α_pos.ne', mul_zero, sub_zero, add_zero]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · ring
      · ring

end FurtherTheory.RibbonTwist
