/-
The corners of the two smoothings of a crossing tell them apart.
-/
import Canon.Bridge.Proofs.Skein.Marked.CrossingPieces
import Canon.Published2.FramedCrossing.Basic

/-!
# Smoothings and their corners

A smoothing of a crossing joins each end of the upper strand to an end of the lower one by a corner.
The condition `Skein.MarkedBridge.IsSmoothedAt` asks of a set that it keeps the link outside the
ball, keeps the ends of the strands, and contains a given corner. Of the two official smoothings
exactly one does so: the one whose corners lie in the quadrant of the given signs or opposite to it.

## Main results

* `Published2.Links.FramedCrossing.isSmoothedAt_smoothing_iff`: which smoothing has a given corner.
* `Published2.Links.FramedCrossing.isSmoothedAt_iff_eq_smoothing`: a smoothing is determined by one
  of its corners.
-/

noncomputable section

open Set Skein Skein.MarkedBridge Canon.Skein

namespace Published2.Links.FramedCrossing

variable {F : Type*} {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ} {L L' : Set (F × ℝ)} {σ τ : ℝ}

/-- The product of two signs is a sign. -/
theorem mul_eq_one_or (hσ : |σ| = 1) (hτ : |τ| = 1) : σ * τ = 1 ∨ σ * τ = -1 :=
  eq_or_eq_neg_of_abs_eq (by rw [abs_mul, hσ, hτ, one_mul])

/-- The middle of a corner lies in only one of the two smoothings. -/
theorem cornerPatch_half_notMem (hτ : |τ| = 1) :
    (σ * τ = 1 → cornerPatch σ τ (1 / 2, 0) ∉ zeroSmoothing) ∧
      (σ * τ = -1 → cornerPatch σ τ (1 / 2, 0) ∉ inftySmoothing) := by
  have e0 : cornerPatch σ τ (1 / 2, 0) 0 = σ * (smoothAbs 0 / 2) := by
    norm_num [cornerPatch, axisVec]
  have e1 : cornerPatch σ τ (1 / 2, 0) 1 = τ * (smoothAbs 0 / 2) := by
    norm_num [cornerPatch, axisVec]
  have far : ∀ x u : ℝ, x = 0 → ¬ |(|x|) - smoothAbs u| ≤ 1 / 2 := fun x u hx h => by
    have := one_le_smoothAbs u
    rw [hx, abs_zero, zero_sub, abs_neg, abs_of_pos (by linarith)] at h
    linarith
  constructor <;> intro h hm <;> refine far _ _ ?_ hm.2 <;> rw [e0, e1] <;>
    rcases (abs_eq zero_le_one).1 hτ with rfl | rfl
  · obtain rfl : σ = 1 := by linarith
    ring
  · obtain rfl : σ = -1 := by linarith
    ring
  · obtain rfl : σ = -1 := by linarith
    ring
  · obtain rfl : σ = 1 := by linarith
    ring

/-- For a map `φ` which is injective on the standard ball, the smoothing of `L` in the ball `φ` has
the corner of the signs `σ` and `τ`, in the sense of `Skein.MarkedBridge.IsSmoothedAt`, if and only
if it is the `∞`-smoothing and the signs are equal, or the `0`-smoothing and they are opposite. -/
theorem isSmoothedAt_smoothing_iff (hφ : InjOn φ standardBall) (hσ : |σ| = 1) (hτ : |τ| = 1)
    (s : Bool) :
    IsSmoothedAt φ L (Published2.FramedCrossing.smoothing φ s L) σ τ ↔ (s = true ↔ σ * τ = 1) := by
  have hmid : ((1 / 2, 0) : ℝ × ℝ) ∈ bandRect := by
    constructor <;> constructor <;> norm_num
  have hball := (cornerPatch_mem hσ hτ hmid).1
  constructor
  · intro h
    have hm : cornerPatch σ τ (1 / 2, 0) ∈ if s then inftySmoothing else zeroSmoothing := by
      rcases h.corner _ hmid with h | ⟨p, hp, he⟩
      · exact absurd (mem_image_of_mem φ hball) h.2
      · exact hφ hp.2 hball he ▸ hp.1
    rcases mul_eq_one_or hσ hτ with hp | hp <;> cases s
    · exact absurd hm ((cornerPatch_half_notMem hτ).1 hp)
    · exact iff_of_true rfl hp
    · exact iff_of_false (by simp) (by rw [hp]; norm_num)
    · exact absurd hm ((cornerPatch_half_notMem hτ).2 hp)
  · intro h
    refine ⟨subset_union_left, fun P hP => .inr ⟨P, ⟨?_, hP.mem_smoothings.1⟩, rfl⟩,
      fun p hp => .inr ⟨_, ⟨?_, (cornerPatch_mem hσ hτ hp).1⟩, rfl⟩⟩
    · cases s
      exacts [hP.mem_smoothings.2.1, hP.mem_smoothings.2.2]
    · cases s
      · exact (cornerPatch_mem hσ hτ hp).2.1
          ((mul_eq_one_or hσ hτ).resolve_left fun h1 => Bool.noConfusion (h.2 h1))
      · exact (cornerPatch_mem hσ hτ hp).2.2 (h.1 rfl)

/-- Let the set `L'` be one of the two official smoothings of `L` in the ball `φ`. It has the corner
of the signs `σ` and `τ`, in the sense of `Skein.MarkedBridge.IsSmoothedAt`, if and only if it is
the `∞`-smoothing for equal signs and the `0`-smoothing for opposite ones. -/
theorem isSmoothedAt_iff_eq_smoothing (hφ : InjOn φ standardBall) (hσ : |σ| = 1) (hτ : |τ| = 1)
    (hL : ∃ s, L' = Published2.FramedCrossing.smoothing φ s L) :
    IsSmoothedAt φ L L' σ τ ↔
      L' = Published2.FramedCrossing.smoothing φ (decide (σ * τ = 1)) L := by
  obtain ⟨s, rfl⟩ := hL
  rw [isSmoothedAt_smoothing_iff hφ hσ hτ]
  constructor
  · intro h
    congr 1
    exact Bool.eq_iff_iff.2 (by simpa using h)
  · intro h
    rw [← isSmoothedAt_smoothing_iff hφ hσ hτ (L := L), h, isSmoothedAt_smoothing_iff hφ hσ hτ]
    simp

end Published2.Links.FramedCrossing
