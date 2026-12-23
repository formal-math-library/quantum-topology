/-
The angles of the phases between two framings of a Heegaard surface, and their jumps.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedPath

/-!
# Phases with jumps

Two framings which are loosely presented by one Heegaard diagram differ, up to paths of such
framings, by a map to the unit quaternions. Its two phases at the normal of the Heegaard surface
have angles which jump by integers along the lower circles, and along the upper circles. These
integers, and the integers between the two angles near the base points of the circles, say how the
framings are related.

## Main definitions

* `IsJumpSystem h α β χ a b`: functions on the surface which jump along the circles.
* `HasPhaseAngles F h f θ₁ θ₂ A B`: the angles of the two phases of `f`, up to `A` and `B`.
* `HasJumps F h α β χ a b f s r l u J`: the integers which belong to `f`.
-/

open Set Filter Kuperberg Manifold3.KKT
open scoped Manifold ContDiff Topology Quaternion

namespace FurtherProofs.KuperbergFramed

/-- The function `t` on the set `S` is continuous off the circle `c`; near the circle it takes the
values `0` and `1` only, and it takes both of them. -/
structure IsJump {M : Type*} [TopologicalSpace M] (S : Set M) (c : Circle → M) (t : M → ℝ) :
    Prop where
  continuousOn : ContinuousOn t (S \ range c)
  near : ∀ q ∈ range c, ∀ᶠ p in 𝓝[S] q, t p = 0 ∨ t p = 1
  jump : ∃ q ∈ range c, (∃ᶠ p in 𝓝[S \ range c] q, t p = 0) ∧ ∃ᶠ p in 𝓝[S \ range c] q, t p = 1

/-- The functions `a` and `b` on the surface `h = 0` jump along the circles `α` and `β`. They vanish
in the balls of the chart `χ` in which the fans start, and near the base points of the circles they
take the values `0` and `1` only. -/
structure IsJumpSystem {M : Type*} [TopologicalSpace M] (h : M → ℝ) {g : ℕ}
    (α β : Fin g → Circle → M) (χ : EuclideanSpace ℝ (Fin 3) → M) (a b : Fin g → M → ℝ) : Prop where
  lower : ∀ i, IsJump {p | h p = 0} (α i) (a i)
  upper : ∀ j, IsJump {p | h p = 0} (β j) (b j)
  start : ∀ i, ∀ p ∈ startSet χ, a i p = 0 ∧ b i p = 0
  base : ∀ q ∈ range (fun i => α i 1) ∪ range (fun j => β j 1), ∀ i, ∀ᶠ p in 𝓝[{p | h p = 0}] q,
    (a i p = 0 ∨ a i p = 1) ∧ (b i p = 0 ∨ b i p = 1)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Along the surface `h = 0` the phases of the quaternions `f` at the normal, seen in the framing
`F`, and at its opposite have the angles `θ₁ + A` and `θ₂ + B`, in units of a full turn, where the
functions `θ₁` and `θ₂` are continuous. -/
structure HasPhaseAngles (F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (h : M → ℝ)
    (f : M → ℍ[ℝ]) (θ₁ θ₂ A B : M → ℝ) : Prop where
  continuousOn_left : ContinuousOn θ₁ {p | h p = 0 ∧ unitNormal F h p 0 ≠ -1}
  continuousOn_right : ContinuousOn θ₂ {p | h p = 0 ∧ unitNormal F h p 0 ≠ 1}
  isAngle_left : ∀ p, h p = 0 → unitNormal F h p 0 ≠ -1 → IsAngle
    (phase (f p) (unitNormal F h p)).re (phase (f p) (unitNormal F h p)).im (θ₁ p + A p)
  isAngle_right : ∀ p, h p = 0 → unitNormal F h p 0 ≠ 1 → IsAngle
    (phase (f p) (-unitNormal F h p)).re (phase (f p) (-unitNormal F h p)).im (θ₂ p + B p)

/-- The phases of `f` have angles with the jumps `s i` along the lower circles and `r j` along the
upper ones. The angles start from zero in the balls of the chart `χ`, and near the base points of
the lower and the upper circles they differ by `l i` and by `u j`, up to numbers in the set `J`. -/
def HasJumps (F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (h : M → ℝ) {g : ℕ}
    (α β : Fin g → Circle → M) (χ : VecThree → M) (a b : Fin g → M → ℝ) (f : M → ℍ[ℝ])
    (s r l u : Fin g → ℤ) (J : Set ℝ) : Prop :=
  ∃ θ₁ θ₂ : M → ℝ, HasPhaseAngles F h f θ₁ θ₂ (fun p => ∑ i, s i * a i p)
      (fun p => ∑ j, r j * b j p) ∧
    (∀ p ∈ startSet χ, h p = 0 → θ₁ p = 0 ∧ θ₂ p = 0) ∧
    (∀ i, ∀ᶠ τ in 𝓝[≠] (0 : ℝ), θ₁ (α i (Circle.exp τ)) - θ₂ (α i (Circle.exp τ)) - l i ∈ J) ∧
    ∀ j, ∀ᶠ τ in 𝓝[≠] (0 : ℝ), θ₁ (β j (Circle.exp τ)) - θ₂ (β j (Circle.exp τ)) - u j ∈ J

end FurtherProofs.KuperbergFramed
