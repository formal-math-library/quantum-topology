/-
Charts of a ring around the core circle by a distance and a Möbius angle.
-/
import Canon.Lemmas.Braid.ClosedBraid.TorusTrack
import Canon.Lemmas.Homfly.Satellite.ClosedBraidPush

/-!
# Charts of a ring in the half-plane

The point with the distance `σ` and the angle `ψ` has the height `σ V` and the squashed radius
`3/2 + ((1 - t) σ + t / 4) U`, where `(U, V)` is the Möbius image of `(sin ψ, cos ψ)` with the
parameter `a`.  For `t = 0` these are the polar coordinates of the ring; for `t = 1` the radius
depends only on the angle.

## Main definitions

* `Homfly.ringR`, `Homfly.ringZ`.

## Main results

* `Homfly.eq_of_ring_eq`: the point determines the distance and the angle.
-/

noncomputable section

namespace Homfly

open Set AnnulusLoop Braid.ClosedBraid
open scoped ContDiff

variable {a t σ σ' ψ ψ' : ℝ}

/-- The factor of the first coordinate. -/
def ringWeight (t σ : ℝ) : ℝ :=
  (1 - t) * σ + t / 4

/-- The radius, before squashing, of the point of the ring with the parameters `σ`, `ψ`. -/
def ringR (a t σ ψ : ℝ) : ℝ :=
  unsquash (3 / 2 + ringWeight t σ * trackU a ψ)

/-- The height of the point of the ring with the parameters `σ`, `ψ`. -/
def ringZ (a σ ψ : ℝ) : ℝ :=
  σ * trackV a ψ

/-- The first coordinate on the unit circle is at most `1` in size. -/
theorem abs_trackU_le (ha0 : 0 ≤ a) (ha1 : a < 1) (ψ : ℝ) : |trackU a ψ| ≤ 1 := by
  have h := trackU_sq_add_trackV_sq ha0 ha1 ψ
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (trackV a ψ)]

/-- A distance between `0` and `1/2` gives a positive factor below `1/2`. -/
theorem ringWeight_mem (ht : t ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Ioo (0 : ℝ) (1 / 2)) :
    ringWeight t σ ∈ Ioo (0 : ℝ) (1 / 2) := by
  obtain ⟨h0, h1⟩ := ht
  obtain ⟨h2, h3⟩ := hσ
  unfold ringWeight
  constructor
  · rcases h1.eq_or_lt with rfl | h
    · norm_num
    · nlinarith
  · rcases h1.eq_or_lt with rfl | h
    · norm_num
    · nlinarith

/-- The ring lies in the annulus. -/
theorem ring_mem_Ioo (ha0 : 0 ≤ a) (ha1 : a < 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) (1 / 2)) (ψ : ℝ) :
    3 / 2 + ringWeight t σ * trackU a ψ ∈ Ioo (1 : ℝ) 2 := by
  obtain ⟨h0, h1⟩ := ringWeight_mem ht hσ
  obtain ⟨h2, h3⟩ := abs_le.1 (abs_trackU_le ha0 ha1 ψ)
  constructor <;> nlinarith

/-- The radii are positive. -/
theorem ringR_pos (ha0 : 0 ≤ a) (ha1 : a < 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) (1 / 2)) (ψ : ℝ) : 0 < ringR a t σ ψ :=
  unsquash_pos (ring_mem_Ioo ha0 ha1 ht hσ ψ).1 (ring_mem_Ioo ha0 ha1 ht hσ ψ).2

/-- Full turns of the angle keep the point. -/
theorem ring_add_int_mul_two_pi (a t σ ψ : ℝ) (k : ℤ) :
    ringR a t σ (ψ + k * (2 * Real.pi)) = ringR a t σ ψ ∧
      ringZ a σ (ψ + k * (2 * Real.pi)) = ringZ a σ ψ := by
  simp only [ringR, ringZ, trackU_add_int_mul_two_pi, trackV_add_int_mul_two_pi, and_self]

/-- **The point determines the distance and the angle.**  Where the height coordinate vanishes
this needs `t = 0` or equal distances. -/
theorem eq_of_ring_eq (ha0 : 0 ≤ a) (ha1 : a < 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) (1 / 2)) (hσ' : σ' ∈ Ioo (0 : ℝ) (1 / 2))
    (h0 : trackV a ψ = 0 → trackV a ψ' = 0 → t = 0 ∨ σ = σ')
    (hR : ringR a t σ ψ = ringR a t σ' ψ') (hZ : ringZ a σ ψ = ringZ a σ' ψ') :
    σ = σ' ∧ ∃ k : ℤ, ψ - ψ' = k * (2 * Real.pi) := by
  have h1 := ring_mem_Ioo ha0 ha1 ht hσ ψ
  have h2 := ring_mem_Ioo ha0 ha1 ht hσ' ψ'
  have hW : ringWeight t σ * trackU a ψ = ringWeight t σ' * trackU a ψ' := by
    have := congrArg squash hR
    rw [ringR, ringR, squash_unsquash h1.2, squash_unsquash h2.2] at this
    linarith
  unfold ringZ at hZ
  have hu := trackU_sq_add_trackV_sq ha0 ha1 ψ
  have hu' := trackU_sq_add_trackV_sq ha0 ha1 ψ'
  have hw := (ringWeight_mem ht hσ).1
  have hw' := (ringWeight_mem ht hσ').1
  set U := trackU a ψ
  set U' := trackU a ψ'
  set V := trackV a ψ
  set V' := trackV a ψ'
  have hσeq : σ = σ' := by
    by_cases hV : V = 0
    · have hV' : V' = 0 := by
        rw [hV, mul_zero, eq_comm, mul_eq_zero] at hZ
        exact hZ.resolve_left hσ'.1.ne'
      rcases h0 hV hV' with rfl | h
      · simp only [ringWeight, sub_zero, one_mul, zero_div, add_zero] at hW
        rw [hV] at hu
        rw [hV'] at hu'
        have e : σ ^ 2 = σ' ^ 2 := by
          linear_combination (σ * U + σ' * U') * hW - σ ^ 2 * hu + σ' ^ 2 * hu'
        exact (pow_left_inj₀ hσ.1.le hσ'.1.le two_ne_zero).1 e
      · exact h
    · by_contra hne
      have hwe : ringWeight t σ - ringWeight t σ' = (1 - t) * (σ - σ') := by
        unfold ringWeight; ring
      have hV' : V' ≠ 0 := fun h => hV <| by
        rw [h, mul_zero] at hZ
        exact (mul_eq_zero.1 hZ).resolve_left hσ.1.ne'
      have hV2 : 0 < V ^ 2 := by positivity
      have hV2' : 0 < V' ^ 2 := by positivity
      have e1 : σ ^ 2 * V ^ 2 = σ' ^ 2 * V' ^ 2 := by
        linear_combination (σ * V + σ' * V') * hZ
      have e2 : ringWeight t σ ^ 2 * U ^ 2 = ringWeight t σ' ^ 2 * U' ^ 2 := by
        linear_combination (ringWeight t σ * U + ringWeight t σ' * U') * hW
      rcases lt_or_gt_of_ne hne with h | h
      · have g1 : V' ^ 2 < V ^ 2 := by
          have := pow_lt_pow_left₀ h hσ.1.le two_ne_zero
          nlinarith
        have g2 : ringWeight t σ ≤ ringWeight t σ' := by nlinarith [ht.2]
        have := pow_le_pow_left₀ hw.le g2 2
        nlinarith [pow_pos hw' 2, sq_nonneg U]
      · have g1 : V ^ 2 < V' ^ 2 := by
          have := pow_lt_pow_left₀ h hσ'.1.le two_ne_zero
          nlinarith
        have g2 : ringWeight t σ' ≤ ringWeight t σ := by nlinarith [ht.2]
        have := pow_le_pow_left₀ hw'.le g2 2
        nlinarith [pow_pos hw 2, sq_nonneg U']
  subst hσeq
  have hU : U = U' := mul_left_cancel₀ hw.ne' hW
  have hV : V = V' := mul_left_cancel₀ hσ.1.ne' hZ
  refine ⟨rfl, exists_int_of_track_eq ha0 ha1 ?_ ?_⟩
  · exact congrArg (fun y => 1 / (Real.sqrt 2 - y)) hU
  · exact congrArg₂ (fun x y => x / (Real.sqrt 2 - y)) hV hU

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g s p : E → ℝ}

/-- The radii are smooth in smooth parameters. -/
theorem contDiff_ringR (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hs : ContDiff ℝ ∞ s)
    (hp : ContDiff ℝ ∞ p) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x < 1)
    (hg' : ∀ x, g x ∈ Icc (0 : ℝ) 1) (hs' : ∀ x, s x ∈ Ioo (0 : ℝ) (1 / 2)) :
    ContDiff ℝ ∞ fun x => ringR (f x) (g x) (s x) (p x) := by
  have hy : ContDiff ℝ ∞ fun x => 3 / 2 + ringWeight (g x) (s x) * trackU (f x) (p x) :=
    contDiff_const.add ((((contDiff_const.sub hg).mul hs).add (hg.div_const _)).mul
      (contDiff_trackU hf hp hf0 hf1))
  exact (hy.sub contDiff_const).div (contDiff_const.sub hy) fun x =>
    (sub_pos.2 (ring_mem_Ioo (hf0 x) (hf1 x) (hg' x) (hs' x) (p x)).2).ne'

/-- The heights are smooth in smooth parameters. -/
theorem contDiff_ringZ (hf : ContDiff ℝ ∞ f) (hs : ContDiff ℝ ∞ s) (hp : ContDiff ℝ ∞ p)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x < 1) :
    ContDiff ℝ ∞ fun x => ringZ (f x) (s x) (p x) :=
  hs.mul (contDiff_trackV hf hp hf0 hf1)

end Smooth

end Homfly
