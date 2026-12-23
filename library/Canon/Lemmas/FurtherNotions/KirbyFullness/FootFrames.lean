/-
The cores of a framed link near standard feet.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Clearing
import Canon.Lemmas.FurtherNotions.KirbyFullness.FanFrames
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardStrands
import Canon.Lemmas.Skein.LinkingSign.Defs

/-!
# The frames at standard feet

The fans of a framed link at the standard feet, in the coordinates of space.

## Main results

* `FurtherNotions.RelativeHandlebody.isFrame_near_standardFoot`
-/

open Set Function Filter Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The coordinates of a standard foot. -/
def footCoord (i : ℕ) (z : ℝ) (e : Bool) (p : Space) : Space :=
  !₂[(if e then -8 else 8) * (p 0 - ((2 * i + e.toNat : ℕ) + 1 / 2)), 8 * p 1, 8 * (p 2 - z)]

/-- A point is the image of its coordinates under the standard foot. -/
theorem standardFoot_footCoord (i : ℕ) (z : ℝ) (e : Bool) (p : Space) :
    standardFoot i z e (footCoord i z e p) = p := by
  ext l
  cases e <;> fin_cases l <;> simp [standardFoot, footCoord]
  ring

/-- The norm of the coordinates is eight times the distance from the middle of the foot. -/
theorem norm_footCoord_sq (i : ℕ) (z : ℝ) (e : Bool) (p : Space) :
    ‖footCoord i z e p‖ ^ 2 = 64 * distSq (2 * i + e.toNat) z p := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, distSq]
  cases e <;> simp [footCoord] <;> ring

/-- The coordinates of a standard foot are smooth functions. -/
theorem contDiff_footCoord (i : ℕ) (z : ℝ) (e : Bool) : ContDiff ℝ ∞ (footCoord i z e) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : Space => p i := fun i => by fun_prop
  refine contDiff_euclidean.2 fun l => ?_
  fin_cases l
  exacts [contDiff_const.mul ((hc 0).sub contDiff_const), contDiff_const.mul (hc 1),
    contDiff_const.mul ((hc 2).sub contDiff_const)]

/-- The linear part of a standard foot inverts the differential of the coordinates. -/
theorem footLinear_fderiv_footCoord (i : ℕ) (z : ℝ) (e : Bool) (p u : Space) :
    footLinear e (fderiv ℝ (footCoord i z e) p u) = u := by
  have h := fderiv_comp p
    ((contDiff_standardFoot i z e).differentiable (by simp) (footCoord i z e p))
    ((contDiff_footCoord i z e).differentiable (by simp) p)
  rw [show standardFoot i z e ∘ footCoord i z e = id from funext (standardFoot_footCoord i z e),
    fderiv_id, fderiv_standardFoot] at h
  exact (DFunLike.congr_fun h u).symm

/-- **The frames near a standard foot.**  The cores of a fan lie in the plane of the picture, on the
rays of the legs, and the framing vectors point to the viewer, up to multiples of the velocities. -/
theorem isFrame_near_standardFoot {R : Region} {i k n : ℕ} {z ε w : ℝ}
    {b : Fin n → ℝ × ℝ → R.Front} (h : KirbyFullness.RunsStraight R (standardFoot i z) b ε
      (fun j : Fin k => 8 / 3 * offset k j) w (7 / 2)) (hb : IsBandFamily (𝓡 3) b) (hw : 0 < w)
    (hi : standardFoot i z ∈ R.feet) {p τ ν : Space} (hp : R.IsFrame id b p τ ν) {e : Bool}
    (hpe : distSq (2 * i + e.toNat) z p < 49 / 256) :
    p 1 = 0 ∧ 0 < ε * (p 2 - z) ∧
      (∃ l < k, p 0 = ((2 * i + e.toNat : ℕ) : ℝ) + 1 / 2 + 8 / 3 * offset k l * (ε * (p 2 - z))) ∧
      ∃ x : ℝ, ∃ y > (0 : ℝ), ν = x • τ - EuclideanSpace.single 1 y := by
  have hn := norm_footCoord_sq i z e p
  have h1 : ‖footCoord i z e p‖ < 7 / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [hn]
    linarith
  have hout : p ∈ R.outside := by
    obtain ⟨j, s, κ, -, hev, rfl, -⟩ := hp
    exact hev.self_of_nhds.1
  have h2 : 1 / 2 < ‖footCoord i z e p‖ := not_le.1 fun h2 => hout.2 (mem_biUnion hi (mem_iUnion.2
    ⟨e, _, mem_closedBall_zero_iff.2 h2, standardFoot_footCoord i z e p⟩))
  have h3 : R.IsFrame (standardFoot i z e ∘ footCoord i z e) b p τ ν := by
    rwa [show standardFoot i z e ∘ footCoord i z e = id from funext (standardFoot_footCoord i z e)]
  obtain ⟨e1, e2, ⟨j, e0⟩, x, y, hy, hν⟩ := h.isFrame hb hw (contDiff_standardFoot i z e) h2 h1
    (h3.apply (contDiff_footCoord i z e))
  have e1' : 8 * p 1 = 0 := e1
  have e2' : 0 < ε * (8 * (p 2 - z)) := e2
  have e0' : (if e then -8 else 8) * (p 0 - ((2 * i + e.toNat : ℕ) + 1 / 2)) =
    8 / 3 * offset k j * (ε * (8 * (p 2 - z))) := e0
  refine ⟨by linarith, by linarith, ?_, x, y / 8, by positivity, ?_⟩
  · cases e
    · refine ⟨j, j.2, ?_⟩
      rw [if_neg Bool.false_ne_true] at e0'
      linarith
    · refine ⟨k - 1 - j, by omega, ?_⟩
      rw [offset_rev j.2]
      rw [if_pos rfl] at e0'
      linarith
  · have h4 := congrArg (footLinear e) hν
    rw [map_sub, map_smul, footLinear_fderiv_footCoord, footLinear_fderiv_footCoord] at h4
    rw [h4]
    congr 1
    ext l
    cases e <;> fin_cases l <;> simp [footLinear]

/-- Near a standard foot all points of the legs are points of the cores. -/
theorem mem_trace_coreSet_near_standardFoot {R : Region} {i k n : ℕ} {z ε w : ℝ}
    {b : Fin n → ℝ × ℝ → R.Front} (h : KirbyFullness.RunsStraight R (standardFoot i z) b ε
      (fun j : Fin k => 8 / 3 * offset k j) w (7 / 2)) (hi : standardFoot i z ∈ R.feet) {p : Space}
    (hp : p ∈ R.outside) {e : Bool} (hpe : distSq (2 * i + e.toNat) z p < 49 / 256)
    (h1 : p 1 = 0) (h2 : 0 < ε * (p 2 - z)) {l : ℕ} (hl : l < k)
    (h0 : p 0 = ((2 * i + e.toNat : ℕ) : ℝ) + 1 / 2 + 8 / 3 * offset k l * (ε * (p 2 - z))) :
    p ∈ R.trace (coreSet b) := by
  have hn := norm_footCoord_sq i z e p
  have h3 : ‖footCoord i z e p‖ < 7 / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [hn]
    linarith
  have h4 : 1 / 2 < ‖footCoord i z e p‖ := not_le.1 fun h2 => hp.2 (mem_biUnion hi (mem_iUnion.2
    ⟨e, _, mem_closedBall_zero_iff.2 h2, standardFoot_footCoord i z e p⟩))
  have h5 : standardFoot i z e (footCoord i z e p) ∈ R.outside := by
    rwa [standardFoot_footCoord]
  obtain ⟨j, s, hj⟩ := (h e _ h4 h3 h5 0 (by simp)).2 ⟨by
    show 0 < ε * (8 * (p 2 - z))
    linarith, by simp [footCoord, h1], by
    cases e
    · refine ⟨⟨l, hl⟩, ?_⟩
      show (if false then -8 else 8) * (p 0 - ((2 * i + false.toNat : ℕ) + 1 / 2)) =
        8 / 3 * offset k l * (ε * (8 * (p 2 - z)))
      rw [h0, if_neg Bool.false_ne_true]
      ring
    · refine ⟨⟨k - 1 - l, by omega⟩, ?_⟩
      show (if true then -8 else 8) * (p 0 - ((2 * i + true.toNat : ℕ) + 1 / 2)) =
        8 / 3 * offset k (k - 1 - l) * (ε * (8 * (p 2 - z)))
      rw [h0, if_pos rfl, offset_rev hl]
      ring⟩
  refine ⟨hp, j, s, hj.trans (congrArg R.toFront (Subtype.ext (standardFoot_footCoord i z e p)))⟩

/-- The points at which the cores are drawn are the points of frames. -/
theorem Region.mem_trace_coreSet_iff {R : Region} {n : ℕ} {b : Fin n → ℝ × ℝ → R.Front}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (b i)) {p : Space} :
    p ∈ R.trace (coreSet b) ↔ ∃ τ ν, R.IsFrame id b p τ ν := by
  constructor
  · rintro ⟨hp, i, s, hs⟩
    obtain ⟨κ, hκ, hev⟩ := Region.exists_lift (hb i) (q := (s, 0)) (p := p) ⟨hp, hs.symm⟩
    exact ⟨_, _, i, s, κ, hev.self_of_nhds.1, hev.mono fun q hq => hq.2, hκ, rfl, rfl⟩
  · rintro ⟨τ, ν, i, s, κ, -, hev, rfl, -⟩
    exact ⟨hev.self_of_nhds.1, i, s, hev.self_of_nhds.2.symm⟩

end FurtherNotions.RelativeHandlebody

end
