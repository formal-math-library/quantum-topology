/-
Collars of the necks in the place of the changes of a crossing.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Circles
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CubeNeck
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Surface

/-!
# Necks which move

A neck goes round a component of the link and round some changes in a ball.  Its time depends on
the place: off the ball it runs only while the first of the changes happens.  Round the ball the
neck consists of an early and of a late sheet.

## Main definitions

* `FurtherProofs.SingularCube.IsNeckCollar ε j f c`: collars of the neck `j`, in the coordinates
  of the place.
* `FurtherProofs.SingularCube.IsMovingNeck φ k a b Ψ s f c θ κ τ`: the neck with its two sheets,
  in its own time.
-/

open scoped ContDiff Manifold Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SingularCube

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The map `c` is a collar of the neck `j`, which consists of the zeros of `f`.  Off the ball its
middle is the neck, up to a half turn. -/
structure IsNeckCollar (ε : ℝ) (j : Circle × S2 → ℝ × (Circle × ℂ)) (f : ℝ × (Circle × ℂ) → ℝ)
    (c : ℝ × (Circle × S2) → ℝ × (Circle × ℂ)) : Prop where
  injOn : InjOn c (Ioo (-1) 1 ×ˢ univ)
  apply_zero (u : Circle × S2) :
    (∀ x, IsNeckPoint ε x (poleTurn u) → 5 ≤ ‖x‖) → c (0, u) = j (poleTurn u)
  range_eq : (range fun u => c (0, u)) = f ⁻¹' {0}
  isLocalDiffeomorphAt {p : ℝ × (Circle × S2)} : p.1 ∈ Ioo (-1 : ℝ) 1 →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 2)))
      (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞ c p
  neg_iff {p : ℝ × (Circle × S2)} : p.1 ∈ Ioo (-1 : ℝ) 1 → (f (c p) < 0 ↔ p.1 < 0)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {N m : ℕ}

/-- **A moving neck** round the changes from the picture `a + 1` to `a` and from `b + 1` to `b` in
the ball `k`, where `a = b + 1`.  The function `τ` is negative inside of the neck, and it is the
time on the collar.  Where `s` is not zero the neck consists of two sheets: the early one has a
constant time, and the late one is the graph of a function with the step `s`.  In the ball the
changes happen between them. -/
structure IsMovingNeck (φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y) (k : Fin N) (a b : Fin m)
    (Ψ : Circle × ℂ → Y) (s : Y → ℝ) (f : ℝ × (Circle × ℂ) → ℝ)
    (c : ℝ × (Circle × S2) → ℝ × (Circle × ℂ)) (θ : ℝ × Y → ℝ) (κ : ℝ) (τ : ℝ × Y → ℝ) : Prop
    extends IsNeckTime φ k a b θ where
  pos : 0 < κ
  continuous : Continuous τ
  isCompact : IsCompact {p | τ p ≤ 0}
  apply {p : ℝ × (Circle × S2)} : p.1 ∈ Ioo (-1 : ℝ) 1 →
    τ (θ ((c p).1, Ψ (c p).2), Ψ (c p).2) = p.1
  exists_eq {p : ℝ × Y} : |τ p| < 1 →
    ∃ u, p = (θ ((c (τ p, u)).1, Ψ (c (τ p, u)).2), Ψ (c (τ p, u)).2)
  exists_nonpos {p : ℝ × Y} : τ p ≤ 0 → ∃ x, f x ≤ 0 ∧ p = (θ (x.1, Ψ x.2), Ψ x.2)
  eq_or {p : ℝ × (Circle × S2)} : p.1 ∈ Ioo (-1 : ℝ) 1 → s (Ψ (c p).2) ≠ 0 →
    (c p).2 = (c (0, p.2)).2 ∧ (θ ((c p).1, Ψ (c p).2) = eventTime k a - 3 - κ * p.1 ∨
      θ ((c p).1, Ψ (c p).2) = eventTime k a + 9 / 2 +
        s (Ψ (c p).2) * (eventTime k b - eventTime k a) + κ * p.1)
  lt {p : ℝ × Y} : τ p < 1 →
    p.1 < eventTime k a + 5 + s p.2 * (eventTime k b - eventTime k a)
  le_neg_one {p : ℝ × Y} : p.2 ∈ φ k '' closedBall 0 1 →
    p.1 ∈ Icc (eventTime k a) (eventTime k b + 1) → τ p ≤ -1

end FurtherProofs.SingularCube
