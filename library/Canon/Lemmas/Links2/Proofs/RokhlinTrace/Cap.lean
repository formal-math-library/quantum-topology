import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SplitTubes

/-!
# A smooth function on the sphere adapted to tubes

Let open tubes about the components of a link in the 3-sphere be given. There is a smooth function
on the sphere which is `1 - |w|²` at the distance `|w| ≤ 1` from the core of a tube and negative off
the closed unit tubes.

## Main definitions

* `Published2.Links.RokhlinTrace.cap`: the function.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Published2.Links.RokhlinTrace

open Canon (SphereThree)
open Canon.Link.IsOpenTubeFamily (sphereTube)

variable {L : Canon.Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- A smooth function of the real line which is `x` for `x ≥ 1`, less than `1` for `x < 1` and zero
for `x ≤ 0`. -/
def softLine (x : ℝ) : ℝ := x * Real.smoothTransition x

theorem softLine_of_one_le {x : ℝ} (hx : 1 ≤ x) : softLine x = x := by
  rw [softLine, Real.smoothTransition.one_of_one_le hx, mul_one]

theorem softLine_of_nonpos {x : ℝ} (hx : x ≤ 0) : softLine x = 0 := by
  rw [softLine, Real.smoothTransition.zero_of_nonpos hx, mul_zero]

theorem softLine_lt_one {x : ℝ} (hx : x < 1) : softLine x < 1 := by
  rcases le_or_gt x 0 with h | h
  · rw [softLine_of_nonpos h]
    exact one_pos
  · exact (mul_le_of_le_one_right h.le (Real.smoothTransition.le_one x)).trans_lt hx

theorem contDiff_softLine : ContDiff ℝ ∞ softLine :=
  contDiff_id.mul Real.smoothTransition.contDiff

/-- The weight of a tube: `2 - |w|²` for `|w| ≤ 1`. -/
def tubePart (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (i : Fin L.numComponents) : SphereThree → ℝ :=
  extend (sphereTube τ i) (fun p => softLine (2 - ‖p.2‖ ^ 2)) 0

/-- The smooth function adapted to the tubes. -/
def cap (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (y : SphereThree) : ℝ :=
  ∑ i, tubePart τ i y - 1

variable (h : L.IsOpenTubeFamily τ)

include h

theorem injective_sphereTube (i : Fin L.numComponents) : Injective (sphereTube τ i) :=
  fun _ _ e => (h.sphereTube_eq e).2

theorem contMDiff_tubePart (i : Fin L.numComponents) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (tubePart τ i) := by
  refine Manifold.contMDiff_extend_zero (h.isLocalDiffeomorph_sphereTube i)
    (injective_sphereTube h i) ?_ (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 2))
      fun p hp => softLine_of_nonpos ?_
  · exact (contDiff_softLine.comp (contDiff_const.sub (contDiff_id.norm_sq ℝ))).contMDiff.comp
      contMDiff_snd
  · have h1 : 2 < ‖p.2‖ := not_le.1 fun h1 => hp ⟨mem_univ _, mem_closedBall_zero_iff.2 h1⟩
    nlinarith

/-- The function adapted to the tubes is smooth. -/
theorem contMDiff_cap : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (cap τ) :=
  (contMDiff_finsetSum fun i _ => contMDiff_tubePart h i).sub contMDiff_const

/-- In a tube only the weight of this tube counts. -/
theorem cap_sphereTube_eq (i : Fin L.numComponents) (p : Circle × ℂ) :
    cap τ (sphereTube τ i p) = softLine (2 - ‖p.2‖ ^ 2) - 1 := by
  rw [cap, Finset.sum_eq_single i]
  · rw [tubePart, (injective_sphereTube h i).extend_apply]
  · exact fun j _ hj => extend_apply' _ _ _ fun ⟨q, hq⟩ => hj (h.sphereTube_eq hq).1
  · exact fun hi => absurd (Finset.mem_univ i) hi

theorem cap_sphereTube {i : Fin L.numComponents} {p : Circle × ℂ} (hp : ‖p.2‖ ≤ 1) :
    cap τ (sphereTube τ i p) = 1 - ‖p.2‖ ^ 2 := by
  rw [cap_sphereTube_eq h, softLine_of_one_le (by nlinarith [norm_nonneg p.2])]
  ring

/-- The function is negative off the closed unit tubes. -/
theorem exists_sphereTube_eq {y : SphereThree} (hy : 0 ≤ cap τ y) :
    ∃ i p, sphereTube τ i p = y ∧ ‖p.2‖ ≤ 1 := by
  by_cases h1 : ∃ i p, sphereTube τ i p = y
  · obtain ⟨i, p, rfl⟩ := h1
    refine ⟨i, p, rfl, not_lt.1 fun h2 => ?_⟩
    rw [cap_sphereTube_eq h] at hy
    linarith [softLine_lt_one (x := 2 - ‖p.2‖ ^ 2) (by nlinarith)]
  · have h2 : cap τ y = -1 := by
      rw [cap, Finset.sum_eq_zero (f := fun i => tubePart τ i y)
        fun i _ => extend_apply' _ _ _ fun ⟨p, hp⟩ => h1 ⟨i, p, hp⟩, zero_sub]
    linarith

theorem cap_le_one (y : SphereThree) : cap τ y ≤ 1 := by
  by_contra h1
  obtain ⟨i, p, rfl, hp⟩ := exists_sphereTube_eq h (by linarith)
  rw [cap_sphereTube h hp] at h1
  nlinarith [sq_nonneg ‖p.2‖]

end Published2.Links.RokhlinTrace
