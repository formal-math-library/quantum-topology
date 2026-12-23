/-
Discs of the sphere pushed into the ball are compact.
-/
import Canon.Published2.DottedLink.DottedBall
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Compactness of the discs pushed into the ball

* `Published2.DottedLink.isCompact_pushedDisc`: a continuous disc pushed into the ball is compact;
* `Published2.DottedLink.isOpen_dottedBall`: the ball without finitely many such discs is open;
* `Published2.DottedLink.ball_subset_dottedBall`: the ball of radius `r` is free of the discs.
-/

open Metric Set

namespace Published2.DottedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} {r : ℝ} {d : Set ι}
  {Δ : ι → ℂ → sphere (0 : E) 1}

/-- The dotted ball consists of the points of the open ball outside the pushed discs. -/
theorem mem_dottedBall_iff {x : E} :
    x ∈ dottedBall r d Δ ↔ x ∈ ball 0 1 ∧ ∀ i ∈ d, x ∉ pushedDisc r (Δ i) := by
  simp [dottedBall]

/-- A continuous disc pushed into the ball is compact. -/
theorem isCompact_pushedDisc {D : ℂ → sphere (0 : E) 1}
    (hc : ContinuousOn D (closedBall 0 1)) : IsCompact (pushedDisc r D) := by
  refine ((isCompact_Icc.prod (isCompact_sphere _ _)).union
    (isCompact_singleton.prod (isCompact_closedBall _ _))).image_of_continuousOn ?_
  refine continuous_fst.continuousOn.smul (continuous_subtype_val.comp_continuousOn
    (hc.comp continuous_snd.continuousOn ?_))
  rintro p (hp | hp)
  · exact sphere_subset_closedBall hp.2
  · exact hp.2

/-- The ball without finitely many continuous discs pushed into it is open. -/
theorem isOpen_dottedBall (hd : d.Finite)
    (hc : ∀ i ∈ d, ContinuousOn (Δ i) (closedBall 0 1)) : IsOpen (dottedBall r d Δ) :=
  isOpen_ball.sdiff (hd.isClosed_biUnion fun i hi => (isCompact_pushedDisc (hc i hi)).isClosed)

/-- The points of a disc pushed into the ball have norm at least `r`. -/
theorem le_norm_of_mem_pushedDisc {D : ℂ → sphere (0 : E) 1} {x : E}
    (hx : x ∈ pushedDisc r D) : r ≤ ‖x‖ := by
  obtain ⟨⟨s, z⟩, hs, rfl⟩ := hx
  have hs' : r ≤ s := by
    rcases hs with hs | hs
    · exact hs.1.1
    · exact (mem_singleton_iff.1 hs.1).ge
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one]
  exact hs'.trans (le_abs_self s)

/-- The ball of radius `r` lies in every dotted ball. -/
theorem ball_subset_dottedBall (hr1 : r ≤ 1) : ball 0 r ⊆ dottedBall r d Δ := by
  refine fun x hx => ⟨ball_subset_ball hr1 hx, fun h => ?_⟩
  obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 h
  exact (mem_ball_zero_iff.1 hx).not_ge (le_norm_of_mem_pushedDisc hi)

/-- The centre of the ball lies in every dotted ball. -/
theorem zero_mem_dottedBall (hr : 0 < r) (hr1 : r ≤ 1) : (0 : E) ∈ dottedBall r d Δ :=
  ball_subset_dottedBall hr1 (mem_ball_self hr)

end Published2.DottedLink
