/-
A holed disc in the ball gives a movie to every diagram of its boundary link.
-/
import Canon.Lemmas.Kirby.ExoticTrace.PlanarMovie.Inversion
import Canon.Lemmas.Kirby.ExoticTrace.PlanarMovie.Movie
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Knot.Sphere

/-!
# The movie of a holed disc in the ball

A properly embedded holed disc in the unit ball of `ℝ⁴` with `m` holes gives, for every plane
diagram of its boundary link in any numbering, a connected movie of Euler characteristic `-m` from
a closed curve without crossings to a diagram related to it by moves and a renumbering.

## Main results

* `Kirby.ExoticTrace.exists_planeMovie_of_ball`.
-/

open Set Metric
open scoped ContDiff Manifold

noncomputable section

namespace Kirby.ExoticTrace

variable {m : ℕ} {c : Fin m → ℂ} {r : Fin m → ℝ}

/-- **The movie of a holed disc in the ball.** -/
theorem exists_planeMovie_of_ball (hd : IsRoundHoledDisc c r) {U : Set ℂ} (hU : IsOpen U)
    (hsub : roundHoledDisc c r ⊆ U) {D : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hD : ContDiffOn ℝ ∞ D U) (hinj : InjOn D (roundHoledDisc c r))
    (himm : ∀ z ∈ roundHoledDisc c r, Function.Injective (fderiv ℝ D z))
    (hlt : ∀ z ∈ ball (0 : ℂ) 1 \ ⋃ j, closedBall (c j) (r j), ‖D z‖ < 1)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (hK : ∀ l t, D (holeCircle c r l t) = (K l t : EuclideanSpace ℝ (Fin 4)))
    (hout₀ : ∀ z ∈ sphere (0 : ℂ) 1, 0 < fderiv ℝ (fun w => ‖D w‖ ^ 2) z z)
    (hout : ∀ j, ∀ z ∈ sphere (c j) (r j),
      fderiv ℝ (fun w => ‖D w‖ ^ 2) z (z - c j) < 0)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)} (π : Equiv.Perm (Fin (m + 1)))
    (hKL : (K.reindex π).IsotopicB L.toSphere) {Δ : Diagram.PlaneDiagram (m + 1)}
    (hΔ : Δ.IsDiagramOf L) :
    ∃ (M : Diagram.PlaneMovie) (D₀ : Diagram.PlaneDiagram 1)
      (D₁ : Diagram.PlaneDiagram (m + 1)) (σ : Equiv.Perm (Fin (m + 1))),
      D₀.crossings = ∅ ∧ M.level 0 = ⟨1, D₀⟩ ∧ M.level (Fin.last M.length) = ⟨m + 1, D₁⟩ ∧
      D₁.NumberedEquivalentWithin Set.univ (Δ.reindex σ) ∧ M.IsConnected ∧
      M.euler = -(m : ℤ) := by
  obtain ⟨k, f, h, hP, hk, hKk⟩ :=
    exists_isPlanarEmbedding_of_ball hd hU hsub hD hinj himm hlt hK hout₀ hout
  obtain ⟨M, D₀, D₁, σ, hD₀, h0, hN, hD₁, he, hconn⟩ := hP.exists_planeMovie k hk
  have h1 := (hKk.reindex π).symm.trans hKL
  rw [← Knot.Link.toSphere_reindex] at h1
  refine ⟨M, D₀, D₁, π⁻¹ * σ, hD₀, h0, hN, hD₁.numberedEquivalent (hΔ.reindex _) ?_, hconn, he⟩
  have h2 := (Knot.Link.isotopic_of_isotopic_toSphere h1).reindex (π⁻¹ * σ)
  rwa [Knot.Link.reindex_reindex, mul_inv_cancel_left] at h2

end Kirby.ExoticTrace
