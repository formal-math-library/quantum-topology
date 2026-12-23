/-
The plane arcs between a short arc of a circle and the complementary long arc.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Flipping an arc around the centre of a circle

Let an arc run clockwise through the angle `δ` slightly inside a circle of radius `r₀`, its angle
following the smooth transition and its distance from the circle being `sin (π x)` at the time
`x` of `[0, 1]`; the arc that runs counterclockwise through the complementary angle `2π - δ` with
the same distances ends at the same point.  This file shows that the segment between the two
arcs consists of embedded arcs: every convex combination of the two arcs is injective and its
velocity vanishes nowhere.  The combination with weight `1 / 2` passes through the centre.

## Main results

* `Grid.FlipArc.sq_add_sq`: the distance from the centre of a point of a combination.
* `Grid.FlipArc.eq_of_eq`: the combinations are injective on `[0, 1]`.
* `Grid.FlipArc.velocity_ne_zero`: the algebraic fact behind the nonvanishing of the velocity.
-/

open Real

namespace Grid

namespace FlipArc

/-- The first coordinate, divided by the distance of the two arcs from the centre, of the
combination with weight `a` of the point at the angle `θ` and the point at the angle `θ + φ`. -/
noncomputable def mixCos (a θ φ : ℝ) : ℝ := (1 - a) * cos θ + a * cos (θ + φ)

/-- The second coordinate, divided by the distance of the two arcs from the centre, of the
combination with weight `a` of the point at the angle `θ` and the point at the angle `θ + φ`. -/
noncomputable def mixSin (a θ φ : ℝ) : ℝ := (1 - a) * sin θ + a * sin (θ + φ)

/-- The square of the distance from the centre of the combination of two points of the unit
circle whose angles differ by `φ`. -/
theorem mixCos_sq_add_mixSin_sq (a θ φ : ℝ) :
    mixCos a θ φ ^ 2 + mixSin a θ φ ^ 2 = (1 - a) ^ 2 + a ^ 2 + 2 * a * (1 - a) * cos φ := by
  have h1 := cos_sq_add_sin_sq θ
  have h2 := cos_sq_add_sin_sq (θ + φ)
  have h3 : cos φ = cos (θ + φ) * cos θ + sin (θ + φ) * sin θ := by
    rw [← cos_sub]
    congr 1
    ring
  simp only [mixCos, mixSin]
  rw [h3]
  nlinarith

/-- Adding full turns to the difference of the angles does not change the combination. -/
theorem mixCos_add_int (a θ φ : ℝ) (m : ℤ) : mixCos a θ (2 * π * (m + φ)) =
    mixCos a θ (2 * π * φ) := by
  simp only [mixCos]
  rw [show θ + 2 * π * (m + φ) = θ + 2 * π * φ + m * (2 * π) by ring, cos_add_int_mul_two_pi]

/-- Adding full turns to the difference of the angles does not change the combination. -/
theorem mixSin_add_int (a θ φ : ℝ) (m : ℤ) : mixSin a θ (2 * π * (m + φ)) =
    mixSin a θ (2 * π * φ) := by
  simp only [mixSin]
  rw [show θ + 2 * π * (m + φ) = θ + 2 * π * φ + m * (2 * π) by ring, sin_add_int_mul_two_pi]

/-- The quantity that vanishes when the points at the times `x` and `1 - x` of a combination
agree is positive. -/
theorem mix_pos {a δ t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hδ0 : 0 < δ) (hδ : δ < 2 * π)
    (ht0 : 0 ≤ t) (ht : t < 1 / 2) :
    0 < (1 - a) * sin (δ * (1 / 2 - t)) + a * sin (δ * (1 / 2 - t) + 2 * π * t) := by
  have hπ := pi_pos
  have h1 : 0 < sin (δ * (1 / 2 - t)) := by
    apply sin_pos_of_pos_of_lt_pi
    · exact mul_pos hδ0 (by linarith)
    · nlinarith
  have h2 : 0 < sin (δ * (1 / 2 - t) + 2 * π * t) := by
    apply sin_pos_of_pos_of_lt_pi
    · have : 0 < δ * (1 / 2 - t) := mul_pos hδ0 (by linarith)
      have : 0 ≤ 2 * π * t := by positivity
      linarith
    · nlinarith
  rcases ha0.eq_or_lt with rfl | ha
  · simpa using h1
  · have := mul_pos ha h2
    have := mul_nonneg (sub_nonneg.2 ha1) h1.le
    linarith

/-- The points at the times `x` and `1 - x` of a combination are different, for `x < 1 / 2`:
written with the middle angle `ψ`, the half-difference `α` of the angles of the short arc and
the turn `φ` of the long arc. -/
theorem mix_ne {a ψ α φ : ℝ} (hK : 0 < (1 - a) * sin α + a * sin (α + φ))
    (hc : mixCos a (ψ + α) φ = mixCos a (ψ - α) (-φ))
    (hs : mixSin a (ψ + α) φ = mixSin a (ψ - α) (-φ)) : False := by
  simp only [mixCos, mixSin] at hc hs
  have e1 : cos (ψ + α) - cos (ψ - α) = -2 * sin ψ * sin α := by
    rw [cos_add, cos_sub]; ring
  have e2 : cos (ψ + α + φ) - cos (ψ - α + -φ) = -2 * sin ψ * sin (α + φ) := by
    rw [show ψ + α + φ = ψ + (α + φ) by ring, show ψ - α + -φ = ψ - (α + φ) by ring, cos_add,
      cos_sub]
    ring
  have e3 : sin (ψ + α) - sin (ψ - α) = 2 * cos ψ * sin α := by
    rw [sin_add, sin_sub]; ring
  have e4 : sin (ψ + α + φ) - sin (ψ - α + -φ) = 2 * cos ψ * sin (α + φ) := by
    rw [show ψ + α + φ = ψ + (α + φ) by ring, show ψ - α + -φ = ψ - (α + φ) by ring, sin_add,
      sin_sub]
    ring
  have h1 : sin ψ * ((1 - a) * sin α + a * sin (α + φ)) = 0 := by
    linear_combination (-1 / 2 : ℝ) * hc + ((1 - a) / 2) * e1 + (a / 2) * e2
  have h2 : cos ψ * ((1 - a) * sin α + a * sin (α + φ)) = 0 := by
    linear_combination (1 / 2 : ℝ) * hs + (-(1 - a) / 2) * e3 + (-a / 2) * e4
  have h3 : sin ψ = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h hK.ne'
  have h4 : cos ψ = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd h hK.ne'
  have := cos_sq_add_sin_sq ψ
  rw [h3, h4] at this
  norm_num at this

/-! ### The distance from the centre along a combination -/

/-- The square of the distance from the centre of the point at the time `x` of the combination
with weight `a` of the two arcs, for the circle of radius `r₀`. -/
noncomputable def modulus (a r₀ x : ℝ) : ℝ :=
  (r₀ - sin (π * x)) ^ 2 *
    ((1 - a) ^ 2 + a ^ 2 + 2 * a * (1 - a) * cos (2 * π * smoothTransition x))

/-- The distance from the centre is the same at the times `x` and `1 - x`. -/
theorem modulus_one_sub (a r₀ x : ℝ) : modulus a r₀ (1 - x) = modulus a r₀ x := by
  simp only [modulus]
  rw [show π * (1 - x) = π - π * x by ring, sin_pi_sub, smoothTransition_one_sub,
    show 2 * π * (1 - smoothTransition x) = 2 * π - 2 * π * smoothTransition x by ring,
    cos_two_pi_sub]

/-- The distance from the centre decreases strictly during the first half of the time. -/
theorem modulus_lt {a r₀ x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr₀ : 1 < r₀) (hx : 0 ≤ x)
    (hxy : x < y) (hy : y ≤ 1 / 2) : modulus a r₀ y < modulus a r₀ x := by
  have hπ := pi_pos
  have hTx0 : 0 ≤ smoothTransition x := smoothTransition.nonneg x
  have hTxy : smoothTransition x ≤ smoothTransition y := smoothTransition.monotone hxy.le
  have hTy : smoothTransition y ≤ 1 / 2 := by
    rw [← smoothTransition_half]
    exact smoothTransition.monotone hy
  have hTx : smoothTransition x < 1 / 2 := smoothTransition_lt_half (by linarith)
  -- the radius decreases strictly
  have hsin : sin (π * x) < sin (π * y) := by
    apply strictMonoOn_sin
    · constructor <;> nlinarith
    · constructor <;> nlinarith
    · nlinarith
  have hsy : sin (π * y) ≤ 1 := sin_le_one _
  have hsx : 0 ≤ sin (π * x) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
  -- the second factor does not increase
  have hcos : cos (2 * π * smoothTransition y) ≤ cos (2 * π * smoothTransition x) := by
    apply antitoneOn_cos
    · constructor <;> nlinarith
    · constructor <;> nlinarith
    · nlinarith
  have hcosx : -1 < cos (2 * π * smoothTransition x) := by
    rw [← cos_pi]
    apply strictAntiOn_cos
    · constructor <;> nlinarith
    · exact ⟨hπ.le, le_rfl⟩
    · nlinarith
  have hcosy : -1 ≤ cos (2 * π * smoothTransition y) := neg_one_le_cos _
  have ha : 0 ≤ a * (1 - a) := mul_nonneg ha0 (sub_nonneg.2 ha1)
  set Nx := (1 - a) ^ 2 + a ^ 2 + 2 * a * (1 - a) * cos (2 * π * smoothTransition x) with hNx
  set Ny := (1 - a) ^ 2 + a ^ 2 + 2 * a * (1 - a) * cos (2 * π * smoothTransition y) with hNy
  have hNyx : Ny ≤ Nx := by
    rw [hNx, hNy]
    nlinarith
  have hNy0 : 0 ≤ Ny := by
    rw [hNy]
    nlinarith [sq_nonneg (1 - 2 * a)]
  have hNx0 : 0 < Nx := by
    rw [hNx]
    rcases ha.eq_or_lt with h0 | h0
    · have h1 : 2 * a * (1 - a) * cos (2 * π * smoothTransition x) = 0 := by
        rw [show 2 * a * (1 - a) = 2 * (a * (1 - a)) by ring, ← h0]
        ring
      rw [h1]
      nlinarith [sq_nonneg (1 - 2 * a)]
    · nlinarith [sq_nonneg (1 - 2 * a)]
  have hρ : (r₀ - sin (π * y)) ^ 2 < (r₀ - sin (π * x)) ^ 2 := by
    apply pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  show (r₀ - sin (π * y)) ^ 2 * Ny < (r₀ - sin (π * x)) ^ 2 * Nx
  calc (r₀ - sin (π * y)) ^ 2 * Ny ≤ (r₀ - sin (π * y)) ^ 2 * Nx :=
        mul_le_mul_of_nonneg_left hNyx (sq_nonneg _)
    _ < (r₀ - sin (π * x)) ^ 2 * Nx := mul_lt_mul_of_pos_right hρ hNx0

/-- Two times of `[0, 1]` at which a combination is at the same distance from the centre are
equal or symmetric about `1 / 2`. -/
theorem eq_or_eq_one_sub_of_modulus_eq {a r₀ x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr₀ : 1 < r₀) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (h : modulus a r₀ x = modulus a r₀ y) : y = x ∨ y = 1 - x := by
  -- reduce both times to the first half
  have key : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 / 2 → 0 ≤ v → v ≤ 1 / 2 →
      modulus a r₀ u = modulus a r₀ v → u = v := by
    intro u v hu0 hu hv0 hv huv
    rcases lt_trichotomy u v with hlt | heq | hgt
    · exact absurd huv (modulus_lt ha0 ha1 hr₀ hu0 hlt hv).ne'
    · exact heq
    · exact absurd huv (modulus_lt ha0 ha1 hr₀ hv0 hgt hu).ne
  rcases le_total x (1 / 2) with hx | hx <;> rcases le_total y (1 / 2) with hy | hy
  · exact Or.inl (key x y hx0 hx hy0 hy h).symm
  · have := key x (1 - y) hx0 hx (by linarith) (by linarith) (by rw [modulus_one_sub]; exact h)
    exact Or.inr (by linarith)
  · have := key (1 - x) y (by linarith) (by linarith) hy0 hy (by rw [modulus_one_sub]; exact h)
    exact Or.inr (by linarith)
  · have := key (1 - x) (1 - y) (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [modulus_one_sub, modulus_one_sub]; exact h)
    exact Or.inl (by linarith)

/-! ### The combinations are embedded arcs -/

/-- **The combinations are injective.**  Let the short arc start at the angle `ψ₀` and run
clockwise through the angle `δ < 2π`.  If the combination with weight `a` of the short arc and
of the long arc is at the same point at two times of `[0, 1]`, the times are equal. -/
theorem eq_of_eq {a r₀ ψ₀ δ x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr₀ : 1 < r₀) (hδ0 : 0 < δ)
    (hδ : δ < 2 * π) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hc : (r₀ - sin (π * x)) * mixCos a (ψ₀ - δ * smoothTransition x)
        (2 * π * smoothTransition x) =
      (r₀ - sin (π * y)) * mixCos a (ψ₀ - δ * smoothTransition y) (2 * π * smoothTransition y))
    (hs : (r₀ - sin (π * x)) * mixSin a (ψ₀ - δ * smoothTransition x)
        (2 * π * smoothTransition x) =
      (r₀ - sin (π * y)) * mixSin a (ψ₀ - δ * smoothTransition y)
        (2 * π * smoothTransition y)) : x = y := by
  have hmod : modulus a r₀ x = modulus a r₀ y := by
    simp only [modulus]
    rw [← mixCos_sq_add_mixSin_sq a (ψ₀ - δ * smoothTransition x),
      ← mixCos_sq_add_mixSin_sq a (ψ₀ - δ * smoothTransition y)]
    have e1 : ∀ (ρ c s : ℝ), ρ ^ 2 * (c ^ 2 + s ^ 2) = (ρ * c) ^ 2 + (ρ * s) ^ 2 := by
      intro ρ c s
      ring
    rw [e1, e1, hc, hs]
  -- the symmetric case is impossible
  have key : ∀ u : ℝ, 0 ≤ u → u < 1 / 2 →
      (r₀ - sin (π * u)) * mixCos a (ψ₀ - δ * smoothTransition u)
        (2 * π * smoothTransition u) =
      (r₀ - sin (π * (1 - u))) * mixCos a (ψ₀ - δ * smoothTransition (1 - u))
        (2 * π * smoothTransition (1 - u)) →
      (r₀ - sin (π * u)) * mixSin a (ψ₀ - δ * smoothTransition u)
        (2 * π * smoothTransition u) =
      (r₀ - sin (π * (1 - u))) * mixSin a (ψ₀ - δ * smoothTransition (1 - u))
        (2 * π * smoothTransition (1 - u)) → False := by
    intro u hu0 hu hcu hsu
    have hρ : 0 < r₀ - sin (π * u) := by linarith [sin_le_one (π * u)]
    rw [show π * (1 - u) = π - π * u by ring, sin_pi_sub, smoothTransition_one_sub] at hcu hsu
    have hcu' := mul_left_cancel₀ hρ.ne' hcu
    have hsu' := mul_left_cancel₀ hρ.ne' hsu
    set t := smoothTransition u with ht
    have ht0 : 0 ≤ t := smoothTransition.nonneg u
    have ht1 : t < 1 / 2 := smoothTransition_lt_half hu
    have e1 : 2 * π * (1 - t) = 2 * π * (((1 : ℤ) : ℝ) + -t) := by push_cast; ring
    rw [e1, mixCos_add_int] at hcu'
    rw [e1, mixSin_add_int] at hsu'
    refine mix_ne (a := a) (ψ := ψ₀ - δ / 2) (α := δ * (1 / 2 - t)) (φ := 2 * π * t)
      (mix_pos ha0 ha1 hδ0 hδ ht0 ht1) ?_ ?_
    · rw [show ψ₀ - δ / 2 + δ * (1 / 2 - t) = ψ₀ - δ * t by ring,
        show ψ₀ - δ / 2 - δ * (1 / 2 - t) = ψ₀ - δ * (1 - t) by ring,
        show -(2 * π * t) = 2 * π * -t by ring]
      exact hcu'
    · rw [show ψ₀ - δ / 2 + δ * (1 / 2 - t) = ψ₀ - δ * t by ring,
        show ψ₀ - δ / 2 - δ * (1 / 2 - t) = ψ₀ - δ * (1 - t) by ring,
        show -(2 * π * t) = 2 * π * -t by ring]
      exact hsu'
  rcases eq_or_eq_one_sub_of_modulus_eq ha0 ha1 hr₀ hx0 hx1 hy0 hy1 hmod with h | h
  · exact h.symm
  · rcases lt_trichotomy x (1 / 2) with hlt | heq | hgt
    · exact absurd (key x hx0 hlt (h ▸ hc) (h ▸ hs)) not_false
    · rw [h, heq]; norm_num
    · have hx : x = 1 - y := by linarith
      exact absurd (key y hy0 (by linarith) (hx ▸ hc.symm) (hx ▸ hs.symm)) not_false

/-- **The velocity of a combination does not vanish**: the algebraic fact.  Let `r` be the
rate of change of the distance `ρ` of the two arcs from the centre, `t₀` and `t₁` their angular
velocities, and `c`, `s` the cosine and the sine of the difference of their angles.  The two
components of the velocity of the combination with weight `a`, in the frame of the first arc,
do not both vanish, if the arcs are at the same point and `r ≠ 0` or `t₀ = t₁ ≠ 0`, or if
`t₀ < 0 < t₁` and either `r` and `s` have opposite signs or `r = 0` and the arcs are at opposite
points. -/
theorem velocity_ne_zero {a r ρ t₀ t₁ c s : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hρ : 0 < ρ)
    (hR : r * ((1 - a) + a * c) - ρ * a * t₁ * s = 0)
    (hI : r * a * s + ρ * ((1 - a) * t₀ + a * t₁ * c) = 0)
    (h : (s = 0 ∧ c = 1 ∧ (r ≠ 0 ∨ (t₀ = t₁ ∧ t₀ ≠ 0))) ∨
      (t₀ < 0 ∧ 0 < t₁ ∧ (r * s < 0 ∨ (r = 0 ∧ s = 0 ∧ c = -1)))) : False := by
  rcases h with ⟨hs, hc, h⟩ | ⟨ht₀, ht₁, h⟩
  · subst hs hc
    have hr : r = 0 := by linear_combination hR
    rcases h with h | ⟨h1, h2⟩
    · exact h hr
    · subst h1
      have : ρ * t₀ = 0 := by linear_combination hI - a * hr * 0
      rcases mul_eq_zero.1 this with h3 | h3
      · exact hρ.ne' h3
      · exact h2 h3
  · rcases h with h | ⟨hr, hs, hc⟩
    · -- a combination of the two equations has a sign
      have hQ : (1 - a) * (r * (ρ * (t₁ - t₀))) - a * (s * ((ρ * t₁) ^ 2 + r ^ 2)) = 0 := by
        linear_combination (ρ * t₁) * hR - r * hI
      have hp : 0 < ρ * (t₁ - t₀) := mul_pos hρ (by linarith)
      have hsq : 0 < (ρ * t₁) ^ 2 + r ^ 2 := by positivity
      have h1a : 0 ≤ 1 - a := sub_nonneg.2 ha1
      rcases lt_trichotomy r 0 with hr | hr | hr
      · have hs : 0 < s := by
          by_contra hcon
          have := mul_nonneg_of_nonpos_of_nonpos hr.le (not_lt.1 hcon)
          linarith
        have h1 : (1 - a) * (r * (ρ * (t₁ - t₀))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos h1a (mul_nonpos_of_nonpos_of_nonneg hr.le hp.le)
        have h2 : 0 ≤ a * (s * ((ρ * t₁) ^ 2 + r ^ 2)) := mul_nonneg ha0 (mul_pos hs hsq).le
        have h3 : (1 - a) * (r * (ρ * (t₁ - t₀))) = 0 := by linarith
        have h4 : a * (s * ((ρ * t₁) ^ 2 + r ^ 2)) = 0 := by linarith
        have h5 : 1 - a = 0 := by
          rcases mul_eq_zero.1 h3 with h | h
          · exact h
          · exact absurd h (mul_neg_of_neg_of_pos hr hp).ne
        have h6 : a = 0 := by
          rcases mul_eq_zero.1 h4 with h | h
          · exact h
          · exact absurd h (mul_pos hs hsq).ne'
        linarith
      · rw [hr] at h
        simp at h
      · have hs : s < 0 := by
          by_contra hcon
          have := mul_nonneg hr.le (not_lt.1 hcon)
          linarith
        have h1 : 0 ≤ (1 - a) * (r * (ρ * (t₁ - t₀))) :=
          mul_nonneg h1a (mul_pos hr hp).le
        have h2 : a * (s * ((ρ * t₁) ^ 2 + r ^ 2)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ha0 (mul_neg_of_neg_of_pos hs hsq).le
        have h3 : (1 - a) * (r * (ρ * (t₁ - t₀))) = 0 := by linarith
        have h4 : a * (s * ((ρ * t₁) ^ 2 + r ^ 2)) = 0 := by linarith
        have h5 : 1 - a = 0 := by
          rcases mul_eq_zero.1 h3 with h | h
          · exact h
          · exact absurd h (mul_pos hr hp).ne'
        have h6 : a = 0 := by
          rcases mul_eq_zero.1 h4 with h | h
          · exact h
          · exact absurd h (mul_neg_of_neg_of_pos hs hsq).ne
        linarith
    · subst hr hs hc
      have h1 : (1 - a) * t₀ - a * t₁ = 0 := by
        have : ρ * ((1 - a) * t₀ - a * t₁) = 0 := by linear_combination hI
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hρ.ne'
        · exact h
      have h1a : 0 ≤ 1 - a := sub_nonneg.2 ha1
      have h2 : (1 - a) * t₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1a ht₀.le
      have h3 : 0 ≤ a * t₁ := mul_nonneg ha0 ht₁.le
      have h4 : (1 - a) * t₀ = 0 := by linarith
      have h5 : a * t₁ = 0 := by linarith
      have h6 : 1 - a = 0 := by
        rcases mul_eq_zero.1 h4 with h | h
        · exact h
        · exact absurd h ht₀.ne
      have h7 : a = 0 := by
        rcases mul_eq_zero.1 h5 with h | h
        · exact h
        · exact absurd h ht₁.ne'
      linarith

/-- The derivative of the first coordinate of a combination along two moving angles. -/
theorem hasDerivAt_mixCos (a : ℝ) {Θ Φ : ℝ → ℝ} {t₀ φ' x : ℝ} (hΘ : HasDerivAt Θ t₀ x)
    (hΦ : HasDerivAt Φ φ' x) :
    HasDerivAt (fun y => mixCos a (Θ y) (Φ y))
      (-(1 - a) * sin (Θ x) * t₀ - a * sin (Θ x + Φ x) * (t₀ + φ')) x := by
  have hsum : HasDerivAt (fun y => Θ y + Φ y) (t₀ + φ') x := hΘ.add hΦ
  have h1 : HasDerivAt (fun y => (1 - a) * cos (Θ y)) ((1 - a) * (-sin (Θ x) * t₀)) x :=
    (hΘ.cos).const_mul (1 - a)
  have h2 : HasDerivAt (fun y => a * cos (Θ y + Φ y))
      (a * (-sin (Θ x + Φ x) * (t₀ + φ'))) x := (hsum.cos).const_mul a
  have h3 : HasDerivAt (fun y => (1 - a) * cos (Θ y) + a * cos (Θ y + Φ y))
      ((1 - a) * (-sin (Θ x) * t₀) + a * (-sin (Θ x + Φ x) * (t₀ + φ'))) x := h1.add h2
  simp only [mixCos]
  refine h3.congr_deriv ?_
  ring

/-- The derivative of the second coordinate of a combination along two moving angles. -/
theorem hasDerivAt_mixSin (a : ℝ) {Θ Φ : ℝ → ℝ} {t₀ φ' x : ℝ} (hΘ : HasDerivAt Θ t₀ x)
    (hΦ : HasDerivAt Φ φ' x) :
    HasDerivAt (fun y => mixSin a (Θ y) (Φ y))
      ((1 - a) * cos (Θ x) * t₀ + a * cos (Θ x + Φ x) * (t₀ + φ')) x := by
  have hsum : HasDerivAt (fun y => Θ y + Φ y) (t₀ + φ') x := hΘ.add hΦ
  have h1 : HasDerivAt (fun y => (1 - a) * sin (Θ y)) ((1 - a) * (cos (Θ x) * t₀)) x :=
    (hΘ.sin).const_mul (1 - a)
  have h2 : HasDerivAt (fun y => a * sin (Θ y + Φ y))
      (a * (cos (Θ x + Φ x) * (t₀ + φ'))) x := (hsum.sin).const_mul a
  have h3 : HasDerivAt (fun y => (1 - a) * sin (Θ y) + a * sin (Θ y + Φ y))
      ((1 - a) * (cos (Θ x) * t₀) + a * (cos (Θ x + Φ x) * (t₀ + φ'))) x := h1.add h2
  simp only [mixSin]
  refine h3.congr_deriv ?_
  ring

/-- **The velocity of a combination does not vanish.**  Let the two arcs be at the distance
`ρ > 0` from the centre, changing at the rate `r`, at the angles `θ` and `θ + φ`, with the
angular velocities `t₀` and `t₁`.  The velocity of the combination with weight `a` is not zero,
if the arcs are at the same point and `r ≠ 0` or `t₀ = t₁ ≠ 0`, or if `t₀ < 0 < t₁` and either
`r` and `sin φ` have opposite signs or `r = 0` and the arcs are at opposite points. -/
theorem velocity_ne_zero' {a r ρ t₀ t₁ θ φ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hρ : 0 < ρ)
    (h : (sin φ = 0 ∧ cos φ = 1 ∧ (r ≠ 0 ∨ (t₀ = t₁ ∧ t₀ ≠ 0))) ∨
      (t₀ < 0 ∧ 0 < t₁ ∧ (r * sin φ < 0 ∨ (r = 0 ∧ sin φ = 0 ∧ cos φ = -1))))
    (h0 : r * mixCos a θ φ + ρ * (-(1 - a) * sin θ * t₀ - a * sin (θ + φ) * t₁) = 0)
    (h1 : r * mixSin a θ φ + ρ * ((1 - a) * cos θ * t₀ + a * cos (θ + φ) * t₁) = 0) : False := by
  have hcs := cos_sq_add_sin_sq θ
  have hc : cos φ = cos (θ + φ) * cos θ + sin (θ + φ) * sin θ := by
    rw [← cos_sub]
    congr 1
    ring
  have hs : sin φ = sin (θ + φ) * cos θ - cos (θ + φ) * sin θ := by
    rw [← sin_sub]
    congr 1
    ring
  simp only [mixCos, mixSin] at h0 h1
  refine velocity_ne_zero (a := a) (r := r) (ρ := ρ) (t₀ := t₀) (t₁ := t₁) (c := cos φ)
    (s := sin φ) ha0 ha1 hρ ?_ ?_ h
  · rw [hc, hs]
    linear_combination cos θ * h0 + sin θ * h1 - r * (1 - a) * hcs
  · rw [hc, hs]
    linear_combination -sin θ * h0 + cos θ * h1 - ρ * (1 - a) * t₀ * hcs

end FlipArc

end Grid
