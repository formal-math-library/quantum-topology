import Canon.Lemmas.Bordism.GluckCriterion.TubeCut
import Canon.Published3.Manifold.LevelBicollar

/-!
# Levels with a bicollar

A manifold is cut along the zero level of a continuous function with a bicollar.  The bicollars of
the proofs are the official ones of width `1 / 2`.

## Main results

* `Published3.Links.TubeLevel.isTubeLevel_iff`
-/

open BordismB Set
open scoped Manifold ContDiff

namespace Published3.Links.TubeLevel

variable {m : ℕ} {L : ClosedOrientedManifold m} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]

/-- **Levels with a bicollar.**  A continuous function has a bicollar in the proofs exactly when the
bicollar is one officially, of width `1 / 2`. -/
theorem isTubeLevel_iff (o : Manifold.Orientation I X) (β : ℝ × L.carrier → X) (g : X → ℝ) :
    IsTubeLevel o β g ↔ Continuous g ∧ IsLevelBicollar L.orientation o g (1 / 2) β := by
  have hset : {p : ℝ × L.carrier | |p.1| < 1 / 2} = Ioo (-(1 / 2)) (1 / 2) ×ˢ univ := by
    ext p
    simp [abs_lt]
  constructor
  · intro h
    refine ⟨h.continuous, one_half_pos, ⟨fun p hp => ?_, hset ▸ h.injOn,
      fun x hx => hset ▸ h.cover x (abs_lt.2 hx)⟩, fun p hp => ?_⟩
    · rw [← hset] at hp
      exact abs_lt.1 ((congrArg abs (h.eq p hp)).trans_lt hp)
    · rw [← hset] at hp
      exact ⟨h.smooth p hp, h.preserves p hp, h.eq p hp⟩
  · rintro ⟨hg, -, h, h'⟩
    rw [← hset] at h h'
    exact ⟨hg, fun p hp => (h' p hp).1, h.injOn, fun p hp => (h' p hp).2.1,
      fun p hp => (h' p hp).2.2, fun x hx => h.surjOn (abs_lt.1 hx)⟩

end Published3.Links.TubeLevel
