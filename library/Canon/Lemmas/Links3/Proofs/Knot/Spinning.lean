import Canon.Lemmas.Knot.SpunAnnulus
import Canon.Published3.Knot.Spinning

/-!
# Spinning an arc

A proof cuts an annulus from the sphere that an arc in a half-space sweeps out when the half-space
is turned about its boundary plane.  It parametrizes the sphere by latitude circles, not by the
angle of the turn.  The sphere is the surface that the official spinning of the arc gives.

## Main results

* `Published3.Links.Spinning.image_spinMap`: the two parametrizations have the same points.
-/

open Set Real Knot.Annulus

namespace Published3.Links.Spinning

/-- Polar coordinates in the plane. -/
theorem exists_angle {x y r : ℝ} (hr : 0 ≤ r) (h : x ^ 2 + y ^ 2 = r ^ 2) :
    ∃ φ, x = r * cos φ ∧ y = r * sin φ := by
  have hn : ‖(⟨x, y⟩ : ℂ)‖ = r := by
    rw [← pow_left_inj₀ (norm_nonneg _) hr two_ne_zero, Complex.sq_norm, Complex.normSq_mk, ← h]
    ring
  exact ⟨Complex.arg ⟨x, y⟩, by rw [← hn, Complex.norm_mul_cos_arg],
    by rw [← hn, Complex.norm_mul_sin_arg]⟩

variable {Ξ Y Z χ : ℝ → ℝ} {b₁ b₂ r₀ c₀ c₁ M : ℝ}

/-- Every point of the circle that a point of the arc runs through is reached. -/
theorem exists_spinMap_eq (hA : SpinArc Ξ Y Z b₁ b₂ r₀) (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M) {B : ℝ}
    (hB : B ∈ Icc (-1 : ℝ) 1) (φ : ℝ) : ∃ p : ℝ × ℝ, |p.2| ≤ 1 ∧ spinB p = B ∧
      spinX Ξ χ p = cos φ * (Ξ B * √(1 - B ^ 2)) ∧ spinH Ξ χ p = sin φ * (Ξ B * √(1 - B ^ 2)) := by
  have hB2 : 0 ≤ 1 - B ^ 2 := by nlinarith [hB.1, hB.2]
  set ρ := √(1 - B ^ 2) with hρ
  have hρ0 : 0 ≤ ρ := sqrt_nonneg _
  have hρ2 : ρ ^ 2 = 1 - B ^ 2 := sq_sqrt hB2
  have hr : 0 ≤ Ξ B * ρ := mul_nonneg (hA.pos B).le hρ0
  -- the height on the latitude circle of height `c`
  let h : ℝ → ℝ := fun c => Ξ B * c * exp (-(χ c * log (Ξ B)))
  have hend : ∀ c, |c| = ρ → h c = Ξ B * c := by
    intro c hc
    have : χ c * log (Ξ B) = 0 := by
      by_cases hw : b₁ < B ∧ B < b₂
      · refine mul_eq_zero_of_left (hC.zero c ?_) _
        have h₁ : B ^ 2 < b₂ ^ 2 := pow_lt_pow_left₀ hw.2 (hA.b₁_pos.trans hw.1).le two_ne_zero
        have h₂ : (1 : ℝ) ≤ exp (2 * M) := one_le_exp (by linarith [hC.M_nonneg])
        have h₃ := hC.c₁_small
        rw [hc]
        refine le_of_sq_le_sq ?_ hρ0
        nlinarith [sq_nonneg c₁]
      · rw [(hA.std B hw).1, log_one, mul_zero]
    simp [h, this]
  have hcont : ContinuousOn h (Icc (-ρ) ρ) := by
    have := hC.smooth.continuous
    fun_prop
  obtain ⟨c, hc, hhc⟩ : sin φ * (Ξ B * ρ) ∈ h '' Icc (-ρ) ρ := by
    refine intermediate_value_Icc (neg_le_self hρ0) hcont ?_
    rw [hend _ (by rw [abs_neg, abs_of_nonneg hρ0]), hend _ (abs_of_nonneg hρ0)]
    constructor <;> nlinarith [neg_one_le_sin φ, sin_le_one φ]
  have hc2 : c ^ 2 ≤ 1 - B ^ 2 := by
    rw [← hρ2]
    exact sq_le_sq' hc.1 hc.2
  have hc1 : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg B])
  -- the angle on the latitude circle, on the side of the plane that `cos φ` shows
  obtain ⟨ε, hε, hεφ⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ 0 ≤ ε * cos φ := by
    rcases le_total 0 (cos φ) with h | h
    · exact ⟨1, one_pow 2, by simpa⟩
    · exact ⟨-1, by norm_num, by simpa⟩
  obtain ⟨θ, hθ, hθ'⟩ := exists_angle (x := ε * √(1 - c ^ 2 - B ^ 2)) (y := B)
    (sqrt_nonneg (1 - c ^ 2)) (by
      rw [mul_pow, hε, sq_sqrt (by linarith), sq_sqrt (by nlinarith [sq_nonneg B])]
      ring)
  have hpB : spinB (θ, c) = B := hθ'.symm
  have hpA : spinA (θ, c) = ε * √(1 - c ^ 2 - B ^ 2) := hθ.symm
  have hH : spinH Ξ χ (θ, c) = sin φ * (Ξ B * ρ) := by
    rw [← hhc, spinH, spinE, hpB]
  refine ⟨(θ, c), hc1, hpB, ?_, hH⟩
  have hX := spinX_sq_add_spinH_sq hA hC (p := (θ, c)) hc1
  rw [hpB, hH, ← hρ2] at hX
  have hW : 0 ≤ spinW Ξ χ (θ, c) := mul_nonneg (hA.pos _).le (sqrt_nonneg _)
  have hX0 : 0 ≤ ε * spinX Ξ χ (θ, c) := by
    have : ε * spinX Ξ χ (θ, c) = spinW Ξ χ (θ, c) * √(1 - c ^ 2 - B ^ 2) := by
      rw [spinX, hpA]
      linear_combination spinW Ξ χ (θ, c) * √(1 - c ^ 2 - B ^ 2) * hε
    rw [this]
    exact mul_nonneg hW (sqrt_nonneg _)
  have hε0 : ε ≠ 0 := fun h0 => by simp [h0] at hε
  refine mul_left_cancel₀ hε0 ((pow_left_inj₀ hX0 ?_ two_ne_zero).1 ?_)
  · rw [← mul_assoc]
    exact mul_nonneg hεφ hr
  · rw [mul_pow, mul_pow, hε]
    linear_combination hX - (Ξ B * ρ) ^ 2 * sin_sq_add_cos_sq φ

/-- **Spinning an arc.** The sphere parametrized by latitude circles, with its coordinates in the
order `y, z, x, h`, is the surface that the arc `B ↦ (Y B, Z B, Ξ B √(1 - B²))` sweeps out. -/
theorem image_spinMap (hA : SpinArc Ξ Y Z b₁ b₂ r₀) (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M) :
    (fun p : ℝ × ℝ => !₂[(spinMap Ξ Y Z χ p).1 1, (spinMap Ξ Y Z χ p).1 2,
      (spinMap Ξ Y Z χ p).1 0, (spinMap Ξ Y Z χ p).2]) '' {p | |p.2| ≤ 1} =
      spin (fun B => !₂[Y B, Z B, Ξ B * √(1 - B ^ 2)]) '' (univ ×ˢ Icc (-1) 1) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hB := abs_le.1 (abs_spinB_le_one hp)
    obtain ⟨φ, h₁, h₂⟩ := exists_angle (r := Ξ (spinB p) * √(1 - spinB p ^ 2))
      (mul_nonneg (hA.pos _).le (sqrt_nonneg _)) (by
        rw [spinX_sq_add_spinH_sq hA hC hp, mul_pow, sq_sqrt (by nlinarith [hB.1, hB.2])])
    refine ⟨(φ, spinB p), ⟨mem_univ _, hB⟩, ?_⟩
    simp [spin, SurfaceKnot.spinPoint, spinMap, h₁, h₂, mul_comm]
  · rintro ⟨⟨φ, B⟩, ⟨-, hB⟩, rfl⟩
    obtain ⟨p, hp, rfl, h₁, h₂⟩ := exists_spinMap_eq hA hC hB φ
    refine ⟨p, hp, ?_⟩
    simp [spin, SurfaceKnot.spinPoint, spinMap, h₁, h₂]

end Published3.Links.Spinning
