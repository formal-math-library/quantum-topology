/-
The trace of a Möbius map which moves a point of an invariant domain little.
-/
import Canon.Lemmas.Kleinian.Gluing.NormalisedEntries

/-!
# A small displacement in an invariant domain makes the trace parabolic

A Möbius map preserves a simply connected domain, given by a holomorphic injection `h` of the
disc, without fixed points there, and moves `w = h 0` to `h u` with `u` small.  The fixed points
are roots of `c X² + (d - a) X - b`, whose value at `w` is the displacement times the denominator.
They keep at a distance comparable with `‖h' 0‖` from `w`, so this value is small in that scale
and the discriminant `tr² - 4` is small.

## Main results

* `Kleinian.Gluing.exists_displacement_bound`: both estimates.
-/

open Complex Metric Set Kleinian.Deformation Kleinian.Univalent
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- The discriminant of the polynomial is `tr² - 4`. -/
theorem sq_trace_sub_four (g : SL(2, ℂ)) (w : ℂ) :
    (g 0 0 + g 1 1) ^ 2 - 4 =
      (2 * g 1 0 * w + (g 1 1 - g 0 0)) ^ 2 - 4 * g 1 0 * fixedPolynomial g w := by
  rw [fixedPolynomial]
  linear_combination 4 * det_entries g

/-- If no root is in the disc of radius `s` about `w`, the discriminant is at most eight times the
square of the value at `w` divided by `s`. -/
theorem norm_sq_trace_sub_four_le (g : SL(2, ℂ)) {w : ℂ} {s : ℝ} (hs : 0 < s)
    (hroot : ∀ x ∈ ball w s, fixedPolynomial g x ≠ 0) :
    ‖(g 0 0 + g 1 1) ^ 2 - 4‖ ≤ 8 * (‖fixedPolynomial g w‖ / s) ^ 2 := by
  set c := g 1 0 with hc
  set Q := fixedPolynomial g w
  set Q' := 2 * c * w + (g 1 1 - g 0 0) with hQ'
  have hfar : ∀ p, fixedPolynomial g p = 0 → s ≤ ‖w - p‖ := fun p hp =>
    not_lt.1 fun h => hroot p (by rwa [mem_ball_iff_norm, norm_sub_rev]) hp
  have key : ‖Q'‖ * s ≤ 2 * ‖Q‖ ∧ ‖c‖ * s ^ 2 ≤ ‖Q‖ := by
    rcases eq_or_ne c 0 with h0 | h0
    · rw [h0, norm_zero, zero_mul]
      refine ⟨?_, norm_nonneg _⟩
      rcases eq_or_ne (g 1 1 - g 0 0) 0 with h1 | h1
      · simp [hQ', h0, h1]
      have h2 := hfar (g 0 1 / (g 1 1 - g 0 0))
        (by simp [fixedPolynomial, ← hc, h0, mul_div_cancel₀ _ h1])
      have h3 : Q = (g 1 1 - g 0 0) * (w - g 0 1 / (g 1 1 - g 0 0)) := by
        rw [mul_sub, mul_div_cancel₀ _ h1]
        simp [Q, fixedPolynomial, ← hc, h0]
      rw [show Q' = g 1 1 - g 0 0 by simp [hQ', h0], h3, norm_mul]
      nlinarith [norm_nonneg (g 1 1 - g 0 0),
        norm_nonneg (w - g 0 1 / (g 1 1 - g 0 0))]
    · obtain ⟨e, he⟩ := IsAlgClosed.exists_eq_mul_self ((g 0 0 + g 1 1) ^ 2 - 4)
      set p := (g 0 0 - g 1 1 + e) / (2 * c) with hp
      set q := (g 0 0 - g 1 1 - e) / (2 * c) with hq
      have hsum : c * (p + q) = g 0 0 - g 1 1 := by rw [hp, hq]; field_simp; ring
      have hprod : c * (p * q) = -g 0 1 := by
        rw [hp, hq]
        field_simp
        linear_combination he - 4 * det_entries g
      have hfac : ∀ x, fixedPolynomial g x = c * (x - p) * (x - q) := fun x => by
        rw [fixedPolynomial]
        linear_combination x * hsum - hprod
      have h1 := hfar p (by rw [hfac]; ring)
      have h2 := hfar q (by rw [hfac]; ring)
      have hQ'' : ‖Q'‖ ≤ ‖c‖ * (‖w - p‖ + ‖w - q‖) := by
        rw [show Q' = c * ((w - p) + (w - q)) by rw [hQ']; linear_combination hsum, norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      rw [show Q = c * (w - p) * (w - q) from hfac w, norm_mul, norm_mul]
      refine ⟨(mul_le_mul_of_nonneg_right hQ'' hs.le).trans ?_, ?_⟩
      · rw [mul_assoc ‖c‖ (‖w - p‖ + ‖w - q‖), mul_assoc ‖c‖ ‖w - p‖, mul_left_comm 2]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg (w - q)),
          mul_le_mul_of_nonneg_left h2 (norm_nonneg (w - p))]
      · rw [mul_assoc ‖c‖ ‖w - p‖]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [sq]
        exact mul_le_mul h1 h2 hs.le (norm_nonneg _)
  rw [sq_trace_sub_four g w]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, norm_mul, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num, div_pow, mul_div_assoc',
    le_div_iff₀ (by positivity)]
  nlinarith [pow_le_pow_left₀ (by positivity) key.1 2, key.2, norm_nonneg Q,
    mul_le_mul_of_nonneg_right key.2 (norm_nonneg Q)]

/-- A map which preserves the image of a holomorphic injection `h` of the disc without fixed
points there and moves `h 0` to `h u` with `u` small has its polynomial small at `h 0`, and its
`tr² - 4` small. -/
theorem exists_displacement_bound :
    ∃ C > 0, ∀ (h : ℂ → ℂ) (g : SL(2, ℂ)), DifferentiableOn ℂ h (ball 0 1) →
      InjOn h (ball 0 1) → (∀ ζ ∈ ball (0 : ℂ) 1, g 1 0 * h ζ + g 1 1 ≠ 0) →
      (∀ ζ ∈ ball (0 : ℂ) 1, moebiusMap g (h ζ) ≠ h ζ) →
      moebiusMap g '' (h '' ball 0 1) = h '' ball 0 1 →
      ∀ (u : ℂ) (τ : ℝ), ‖u‖ ≤ τ → τ ≤ 1 / 2 → h u = moebiusMap g (h 0) →
        ‖fixedPolynomial g (h 0)‖ ≤ C * τ * ‖deriv h 0‖ ∧
          ‖(g 0 0 + g 1 1) ^ 2 - 4‖ ≤ C * τ ^ 2 := by
  obtain ⟨K, hK, hgrowth⟩ := exists_forall_le (r := 1 / 2) (by norm_num)
  obtain ⟨A, hA0, hA⟩ := exists_entries_bound (ρ := 1 / 2) (by norm_num)
  set B := K * A with hB
  refine ⟨B + 8 * (320 * B) ^ 2, by positivity,
    fun h g hh hinj hpole hfix himage u τ hu hτ hmove => ?_⟩
  set w := h 0
  set s := ‖deriv h 0‖
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hs : 0 < s := norm_pos_iff.2
    (StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball hh hinj h0)
  have hden := hpole 0 h0
  obtain ⟨-, hlow, hlip⟩ := hgrowth h hh hinj u (mem_closedBall_zero_iff.2 (hu.trans hτ))
  have hd : ‖g 1 0 * w + g 1 1‖ ≤ A := by
    obtain ⟨-, h1⟩ := hA h g hh hinj hpole himage u (hu.trans hτ) hmove
      (Units.mk0 _ (norm_pos_iff.1 hs)) rfl
    simpa [w, (inCoordinate_apply _ _ g).2.2.2] using h1 1 1
  -- the value of the polynomial is small
  have hQ : ‖fixedPolynomial g w‖ ≤ B * τ * s := by
    rw [fixedPolynomial_eq hden, norm_mul, ← hmove, norm_sub_rev]
    calc ‖h u - w‖ * ‖g 1 0 * w + g 1 1‖ ≤ (K * s * τ) * A :=
          mul_le_mul (hlip.trans (mul_le_mul_of_nonneg_left hu (by positivity))) hd
            (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg u).trans hu))
      _ = B * τ * s := by rw [hB]; ring
  refine ⟨hQ.trans ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ((norm_nonneg u).trans hu))
      hs.le
    exact le_add_of_nonneg_right (by positivity)
  · have hball : ball w (s / 320) ⊆ h '' ball 0 1 := by
      simpa using ball_subset_image hh hinj
    have hroot : ∀ x ∈ ball w (s / 320), fixedPolynomial g x ≠ 0 := fun x hx => by
      obtain ⟨ζ, hζ, rfl⟩ := hball hx
      rw [fixedPolynomial_eq (hpole ζ hζ)]
      exact mul_ne_zero (sub_ne_zero.2 (hfix ζ hζ).symm) (hpole ζ hζ)
    refine (norm_sq_trace_sub_four_le g (by positivity) hroot).trans ?_
    have h1 : ‖fixedPolynomial g w‖ / (s / 320) ≤ 320 * B * τ := by
      rw [div_le_iff₀ (by positivity)]
      exact hQ.trans_eq (by ring)
    calc 8 * (‖fixedPolynomial g w‖ / (s / 320)) ^ 2 ≤ 8 * (320 * B * τ) ^ 2 := by gcongr
      _ = 8 * (320 * B) ^ 2 * τ ^ 2 := by ring
      _ ≤ (B + 8 * (320 * B) ^ 2) * τ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg τ)

end Kleinian.Gluing
