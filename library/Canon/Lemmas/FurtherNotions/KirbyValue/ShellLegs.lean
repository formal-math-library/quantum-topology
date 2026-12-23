/-
The radial legs of a framed link round a foot of a 1-handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.ShellStep

/-!
# Radial legs

Where a framed link is radial round a foot of a 1-handle it consists of legs, which are given by
their places in the plane of the picture and by their directions.

## Main definitions

* `FurtherNotions.RelativeHandlebody.IsLegFrame`: the velocity and the framing vector of a leg.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsRadialZone.exists_legPlace`: the cores are legs.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsRadialZone.exists_isFrame`: the legs are cores.
-/

open Set Function Metric Topology TopologicalSpace Skein Filter RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- In the coordinates of the foot `e` the vectors `τ` and `ν` are the velocity and the framing
vector of a leg at the place `x.1` with the direction `x.2`. -/
def IsLegFrame (e top : Bool) (x : ℝ × Bool) (τ ν : Space) : Prop :=
  (∃ k > (0 : ℝ), mirror e τ =
    (k * (outward x.2 * outward top)) • boxDirection top (1 / 2, x.1)) ∧
    ∃ b > (0 : ℝ), ∃ k : ℝ, mirror e ν =
      k • boxDirection top (1 / 2, x.1) - EuclideanSpace.single 1 b

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {n : ℕ} {g : Fin n → ℝ × ℝ → V.region.Front}
  {φ : AttachingMap} {e top : Bool} {J : Set ℝ} {r r' : ℝ} {v τ ν : Space}

/-- The reflection in the first component keeps the vectors along the second axis. -/
theorem mirror_single_one (e : Bool) (b : ℝ) :
    mirror e (EuclideanSpace.single 1 b) = EuclideanSpace.single 1 b := by
  ext i
  cases e <;> fin_cases i <;> simp [mirror]

/-- The points of a core in a radial zone lie on a leg. -/
theorem IsRadialZone.exists_legPlace (h : V.IsRadialZone g φ e J) (hv : ‖v‖ ∈ J) (hr : r ∈ J)
    (hr0 : 0 < r) (hf : V.region.IsFrame (φ e) g v τ ν) (hs : 0 < outward top * v 2) :
    ∃ x ∈ V.legPlaces g φ e top r, v = mirror e (‖v‖ • boxDirection top (1 / 2, x.1)) ∧
      IsLegFrame e top x τ ν := by
  obtain ⟨⟨h1, h2, ⟨a, ha, rfl⟩, b, hb, b', rfl⟩, h3⟩ := h v τ ν hv hf
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 fun h0 => by simp [h0] at hs
  obtain ⟨⟨q, y⟩, hq, -, h4⟩ := exists_boxDirection_eq (top := top) (v := mirror e v) hs
  obtain rfl : q = 1 / 2 := by
    have h5 : 0 = (2 - 4 * q) * (outward top * v 2) := h1.symm.trans h4
    have h6 := (mul_eq_zero.1 h5.symm).resolve_right hs.ne'
    linarith
  rw [norm_mirror] at hq
  set u := boxDirection top (1 / 2, y)
  have hvu : v = mirror e (‖v‖ • u) := by rw [hq, mirror_mirror]
  obtain ⟨σ, hσ⟩ : ∃ σ, 0 < a * (outward σ * outward top) := by
    rcases lt_or_gt_of_ne ha with h5 | h5
    · refine ⟨!top, ?_⟩
      cases top <;> simpa [outward] using h5
    · exact ⟨top, by rwa [outward_mul_self, mul_one]⟩
  have hσ2 : (outward σ * outward top) * (outward σ * outward top) = 1 := by
    rw [mul_mul_mul_comm, outward_mul_self, outward_mul_self, one_mul]
  have hau : ∀ x : ℝ, mirror e (x • a • v) =
      ((x * ‖v‖ * (a * (outward σ * outward top))) * (outward σ * outward top)) • u := fun x => by
    rw [mirror_smul, mirror_smul, ← hq, smul_smul, smul_smul]
    congr 1
    linear_combination -(x * ‖v‖ * a) * hσ2
  refine ⟨(y, σ), ?_, hvu, ⟨1 * ‖v‖ * (a * (outward σ * outward top)), by positivity, ?_⟩, b, hb,
    b' * ‖v‖, ?_⟩
  · have h5 : (r / ‖v‖) • v = mirror e (r • u) := by
      nth_rw 2 [hvu]
      rw [← mirror_smul, smul_smul, div_mul_cancel₀ _ hv0.ne']
    obtain ⟨x, hx, z, hz, k, h6⟩ := h3 (r / ‖v‖) (by positivity) (by
      rwa [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv0.ne'])
    refine ⟨x * ‖v‖ * (a * (outward σ * outward top)), by positivity,
      z • (b' • v - EuclideanSpace.single 1 b) + k • a • v, ?_⟩
    rw [← hau x, mirror_mirror, ← h5]
    exact h6
  · rw [← hau 1, one_smul]
  · rw [mirror_sub, mirror_smul, ← hq, smul_smul, mirror_single_one]

/-- The legs in a radial zone are cores. -/
theorem IsRadialZone.exists_isFrame (h : V.IsRadialZone g φ e J) (hr : r ∈ J) (hr0 : 0 < r)
    (hr' : r' ∈ J) (hr0' : 0 < r') {x : ℝ × Bool} (hx : x ∈ V.legPlaces g φ e top r) :
    ∃ τ ν, V.region.IsFrame (φ e) g (mirror e (r' • boxDirection top (1 / 2, x.1))) τ ν ∧
      IsLegFrame e top x τ ν := by
  obtain ⟨k, hk, ν, hf⟩ := hx
  set u := boxDirection top (1 / 2, x.1)
  have hn : ∀ {r : ℝ}, 0 < r → ‖mirror e (r • u)‖ = r := fun {r} hr => by
    rw [norm_mirror, norm_smul, norm_boxDirection, mul_one, Real.norm_of_nonneg hr.le]
  have h1 : (r' / r) • mirror e (r • u) = mirror e (r' • u) := by
    rw [← mirror_smul, smul_smul, div_mul_cancel₀ _ hr0.ne']
  obtain ⟨y, hy, z, hz, k', h2⟩ := (h _ _ _ (by rwa [hn hr0]) hf).2 (r' / r) (by positivity)
    (by rwa [h1, hn hr0'])
  rw [h1] at h2
  obtain ⟨-, -, -, b, hb, b', h3⟩ := (h _ _ _ (by rwa [hn hr0']) h2).1
  refine ⟨_, _, h2, ⟨y * k, by positivity, ?_⟩, b, hb, b' * r', ?_⟩
  · rw [mirror_smul, mirror_mirror, smul_smul, mul_assoc]
  · rw [h3, mirror_sub, mirror_smul, mirror_mirror, smul_smul, mirror_single_one]

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
