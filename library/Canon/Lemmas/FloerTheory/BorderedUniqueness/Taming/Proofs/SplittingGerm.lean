/-
Extending a germ of the plane that preserves the two axes.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.CrossGerm
import Mathlib.Data.Sign.Basic

/-!
# Germs that preserve a cross

An injective map of a disc about the origin that keeps the four open quadrants and half axes is
near the origin the restriction of a homeomorphism of the plane that does so everywhere and moves
no point off a given disc.  A smaller disc is carried inside the given one, and from there
`Jordan.exists_homeomorph_extend_crossGerm` extends the map.

## Main results

* `FloerTheory.BorderedUniqueness.exists_homeomorph_extend_crossGerm`: the extension.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The map keeps the signs of both coordinates at the point. -/
def KeepsSigns (f : ℂ → ℂ) (z : ℂ) : Prop :=
  SignType.sign (f z).re = SignType.sign z.re ∧ SignType.sign (f z).im = SignType.sign z.im

/-- **A germ that keeps a cross extends**: an injective map of a disc about the origin that keeps
the quadrants and half axes agrees near the origin with a homeomorphism of the plane that keeps
them everywhere and is the identity off the disc of any given radius. -/
theorem exists_homeomorph_extend_crossGerm {G : ℂ → ℂ} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hG : ContinuousOn G (closedBall 0 r)) (hi : InjOn G (closedBall 0 r))
    (hsign : ∀ z ∈ closedBall (0 : ℂ) r, KeepsSigns G z) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ᶠ z in 𝓝 0, Φ z = G z) ∧ (∀ z, ρ ≤ ‖z‖ → Φ z = z) ∧
      ∀ z, KeepsSigns Φ z := by
  have h0 : G 0 = 0 := by
    obtain ⟨h1, h2⟩ := hsign 0 (mem_closedBall_self hr.le)
    rw [Complex.zero_re, sign_zero, sign_eq_zero_iff] at h1
    rw [Complex.zero_im, sign_zero, sign_eq_zero_iff] at h2
    exact Complex.ext h1 h2
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), G z ∈ ball (0 : ℂ) ρ :=
    (hG.continuousAt (closedBall_mem_nhds _ hr)).eventually
      (isOpen_ball.mem_nhds (by rw [h0]; exact mem_ball_self hρ))
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hnear
  set s := min (min r ε) (ρ / 2) with hs
  have hs0 : 0 < s := lt_min (lt_min hr hε) (half_pos hρ)
  have hsub : closedBall (0 : ℂ) s ⊆ closedBall 0 r :=
    closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨Φ, hΦG, hΦρ, hre, him⟩ := Jordan.exists_homeomorph_extend_crossGerm hs0
    ((min_le_right _ _).trans_lt (half_lt_self hρ)) (hG.mono hsub) (hi.mono hsub)
    (fun z hz => (hsign z (hsub hz)).1) (fun z hz => (hsign z (hsub hz)).2)
    fun z hz => hball (closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right _ _)) hz)
  refine ⟨Φ, ?_, hΦρ, fun z => ⟨hre z, him z⟩⟩
  filter_upwards [closedBall_mem_nhds (0 : ℂ) hs0] with z hz using hΦG hz

end FloerTheory.BorderedUniqueness
