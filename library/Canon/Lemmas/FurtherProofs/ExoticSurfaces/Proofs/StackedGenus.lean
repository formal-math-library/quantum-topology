/-
The genus of a surface in the four-ball that continues another one.
-/
import Canon.Knot.BallSurface.Proofs.BottomMeeting
import Canon.Knot.BallSurface.Proofs.SurfaceConnected
import Canon.Lemmas.FloerLinks.MovieDegree.Euler
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.TypeEuler

/-!
# The genus of a stacked surface in the four-ball

A cobordism from a knot to the empty link whose components all reach the knot is a connected
surface with one boundary circle, so its genus can be read off its Euler characteristic.  Euler
characteristics add up in a stack.

## Main results

* `FurtherProofs.ExoticSurfaces.isProperBallSurface_of_eulerCharacteristic`;
* `FurtherProofs.ExoticSurfaces.isProperBallSurface_stack`.
-/

open scoped Manifold
open AlgebraicTopology Knot Knot.LinkCobordism FarFloer.HaydenSundberg

noncomputable section

namespace FurtherProofs.ExoticSurfaces

variable {n : ℕ} {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {E : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}

/-- A cobordism from a knot to the empty link whose components reach the knot and whose surface has
Euler characteristic `1 - 2 g` is a surface of genus `g` in the ball. -/
theorem isProperBallSurface_of_eulerCharacteristic (C : LinkCobordism K E)
    (hC : ∀ p : C.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0) {g : ℕ}
    (h : eulerCharacteristic C.surface = 1 - 2 * g) :
    IsProperBallSurface K.toSphere C.ballSurface g := by
  obtain ⟨g', hg'⟩ := exists_isProperBallSurface_of_meetsBottom C hC
  have h' := eulerCharacteristic_eq_of_isOfType hg'.2.2
  rw [← eulerCharacteristic_eq_of_homeomorph C.ballSurfaceHomeomorph, h] at h'
  obtain rfl : g' = g := by
    push_cast at h'
    omega
  exact hg'

/-- **The genus of a stacked surface.**  A cobordism `R` from a knot and a cobordism `D` to the
empty link, in which every component reaches the lower end, form a surface of genus `g` in the
ball if the Euler characteristics are `-2 g` and `1`. -/
theorem isProperBallSurface_stack (R : LinkCobordism K J) (D : LinkCobordism J E)
    (hR : ∀ p : R.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0)
    (hD : ∀ p : D.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0) {g : ℕ}
    (eR : eulerCharacteristic R.surface = -2 * g) (eD : eulerCharacteristic D.surface = 1) :
    IsProperBallSurface K.toSphere (R.stack D).ballSurface g :=
  isProperBallSurface_of_eulerCharacteristic _ (exists_snd_eq_zero_of_stack hR hD) <| by
    rw [eulerCharacteristic_surface_stack, eR, eD]
    ring

end FurtherProofs.ExoticSurfaces

end
