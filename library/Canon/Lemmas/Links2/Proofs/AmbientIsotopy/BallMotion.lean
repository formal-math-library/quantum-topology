import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.CapMotion
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Published2.AmbientIsotopy.Preserving

/-!
# Motions of the unit ball

The proofs on diffeomorphisms of the 3-sphere use compactly supported isotopies of `ℝ³` that keep
the closed unit ball all along, and may fix a given set too. The maps at their ends are the maps
that are officially isotopic to the identity through diffeomorphisms that preserve the ball,
`Published2.AmbientIsotopy.IsIsotopicToIdPreserving`.

## Main results

* `Published2.Links.BallMotion.isBallMotion_iff`: motions of the ball.
* `Published2.Links.BallMotion.isBallMotionFixing_iff`: motions of the ball that fix a set.
-/

open HandleCalculus.Gamma4 Metric
open scoped Manifold ContDiff

namespace Published2.Links.BallMotion

/-- For every set `A` and every map `h` of `ℝ³`, the map is the end of a motion of the unit ball
that fixes `A` in the sense of the proofs exactly when it is officially isotopic to the identity
through diffeomorphisms that preserve the ball and fix `A`. -/
theorem isBallMotionFixing_iff (A : Set (EuclideanSpace ℝ (Fin 3)))
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsBallMotionFixing A h ↔
      AmbientIsotopy.IsIsotopicToIdPreserving (𝓡 3) (closedBall 0 1) A h := by
  constructor
  · rintro ⟨Φ, hΦ, hΦ', h0, h1, ⟨K, hK, hKΦ⟩, hB, hA⟩
    obtain ⟨F, hF⟩ := AmbientIsotopy.exists_stage_eq_of_symm Φ hΦ hΦ' h0
    refine ⟨F, ⟨K, K.subset_univ, hK, fun t => ?_⟩, fun t => ?_, fun t => ?_, ?_⟩ <;> rw [hF]
    exacts [hKΦ t, hB t, hA t, h1]
  · rintro ⟨F, ⟨K, -, hK, hKF⟩, hB, hA, h1⟩
    exact ⟨F.stage, F.contMDiff_stage, F.contMDiff_stage_symm, fun x => by rw [F.stage_zero]; rfl,
      h1, ⟨K, hK, hKF⟩, hB, hA⟩

/-- For every map `h` of `ℝ³`, the map is the end of a motion of the unit ball in the sense of the
proofs exactly when it is officially isotopic to the identity through diffeomorphisms that preserve
the ball. -/
theorem isBallMotion_iff (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsBallMotion h ↔ AmbientIsotopy.IsIsotopicToIdPreserving (𝓡 3) (closedBall 0 1) ∅ h := by
  rw [← isBallMotionFixing_iff]
  exact ⟨fun ⟨Φ, h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨Φ, h₁, h₂, h₃, h₄, h₅, h₆, fun _ _ hx => hx.elim⟩,
    IsBallMotionFixing.isBallMotion⟩

end Published2.Links.BallMotion
