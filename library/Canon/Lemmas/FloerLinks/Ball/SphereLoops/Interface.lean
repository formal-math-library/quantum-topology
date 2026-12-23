/-
Loops of links of space that move one arc.
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.FamilyIsotopy
import Canon.Lemmas.Lasagna.DiffeoIsotopy.LinearMaps

/-!
# Loops that move one arc

The values of isotopies in space do not see the point at infinity as soon as the loops that turn
an arc outside a ball once about an axis are forgotten.  Seen from a point inside the ball, a
sweep-around loop then moves one arc inside a ball, and once the arc has been made plane such loops
are forgotten as well.

## Main definitions

* `FloerLinks.SphereLoops.IsTurnedArc`, `FloerLinks.SphereLoops.HasTurnedArcs`: arcs in a
  half plane through the axis outside the unit ball, and values that forget their full turns.
* `FloerLinks.SphereLoops.IsBallArc`, `FloerLinks.SphereLoops.HasBallLoops`: arcs inside the
  unit ball, and values that forget the loops of a plane arc there.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Knot Set CategoryTheory

noncomputable section

namespace FloerLinks.SphereLoops

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L L' : Link (𝓡 3) E₃ n}

/-- The points of a link off the arc `a < θ < b` of the component `i`. -/
def OffArc (i : Fin n) (a b : ℝ) (j : Fin n) (θ : ℝ) : Prop :=
  j ≠ i ∨ θ ∈ Icc b (a + 2 * Real.pi)

/-- The isotopy moves no point off the arc. -/
def FixesOffArc (f : Link.Isotopy L L') (i : Fin n) (a b : ℝ) : Prop :=
  ∀ t j θ, OffArc i a b j θ → f.toFun t j θ = L j θ

/-- Every parameter is, up to periods, on the arc or off it. -/
theorem exists_param (a b θ : ℝ) :
    ∃ k : ℤ, θ + k * (2 * Real.pi) ∈ Ioo a b ∨
      θ + k * (2 * Real.pi) ∈ Icc b (a + 2 * Real.pi) := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨-toIocDiv hp a θ, ?_⟩
  have h := toIocMod_mem_Ioc hp a θ
  rw [show θ + ((-toIocDiv hp a θ : ℤ) : ℝ) * (2 * Real.pi) = toIocMod hp a θ by
    rw [toIocMod, zsmul_eq_mul]; push_cast; ring]
  rcases lt_or_ge (toIocMod hp a θ) b with hb | hb
  exacts [Or.inl ⟨h.1, hb⟩, Or.inr ⟨hb, h.2⟩]

/-- A property of the points of the arc and of the points off it holds of every point. -/
theorem forall_point {M : Link (𝓡 3) E₃ n} {i : Fin n} {a b : ℝ} {p : E₃ → Prop}
    (harc : ∀ θ ∈ Ioo a b, p (M i θ)) (hoff : ∀ j θ, OffArc i a b j θ → p (M j θ))
    (j : Fin n) (θ : ℝ) : p (M j θ) := by
  rcases eq_or_ne j i with rfl | hj
  · obtain ⟨k, hk⟩ := exists_param a b θ
    have e : M j (θ + k * (2 * Real.pi)) = M j θ := (M.periodic j).int_mul k θ
    rcases hk with hk | hk
    exacts [e ▸ harc _ hk, e ▸ hoff j _ (Or.inr hk)]
  · exact hoff j θ (Or.inl hj)

/-- The arc lies in the open unit ball, entering and leaving it transversally, and all other
points of the link lie outside it. -/
structure IsBallArc (L : Link (𝓡 3) E₃ n) (i : Fin n) (a b : ℝ) : Prop where
  lt : a < b
  lt_period : b < a + 2 * Real.pi
  inside : ∀ θ ∈ Ioo a b, ‖L i θ‖ < 1
  outside : ∀ j θ, OffArc i a b j θ → 1 ≤ ‖L j θ‖
  enters : ⟪deriv (L i) a, L i a⟫ < 0
  leaves : 0 < ⟪deriv (L i) b, L i b⟫

/-- The arc lies in a plane through the origin. -/
def IsPlaneArc (L : Link (𝓡 3) E₃ n) (i : Fin n) (a b : ℝ) : Prop :=
  ∃ v : E₃, v ≠ 0 ∧ ∀ θ ∈ Icc a b, ⟪L i θ, v⟫ = 0

/-- The arc runs outside the unit ball in the half plane of points `(x, 0, z)` with `0 < x`,
between two points of the vertical axis, radially without double points, and all other points
of the link lie in the closed ball. -/
structure IsTurnedArc (L : Link (𝓡 3) E₃ n) (i : Fin n) (a b : ℝ) : Prop where
  lt : a < b
  lt_period : b < a + 2 * Real.pi
  outside : ∀ θ ∈ Ioo a b, 1 < ‖L i θ‖
  inside : ∀ j θ, OffArc i a b j θ → ‖L j θ‖ ≤ 1
  plane : ∀ θ ∈ Icc a b, L i θ 1 = 0
  side : ∀ θ ∈ Ioo a b, 0 < L i θ 0
  axis_start : L i a 0 = 0
  axis_finish : L i b 0 = 0
  injOn : InjOn (fun θ => ‖L i θ‖⁻¹ • L i θ) (Icc a b)

variable {C : Type*} [Category C] (Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C)

/-- The values forget one full turn of such an arc about the axis, the rest standing still. -/
def HasTurnedArcs : Prop :=
  ∀ (L : Link (𝓡 3) E₃ n) (i : Fin n) (a b : ℝ), IsTurnedArc L i a b →
    ∀ f : Link.Isotopy L L, FixesOffArc f i a b →
      (∀ t, ∀ θ ∈ Icc a b,
        f.toFun t i θ = Lasagna.axisTurn (2 * Real.pi * Link.Isotopy.profile t) (L i θ)) →
      Ψ.map f = 𝟙 _

/-- The values forget the loops in which a plane arc of the unit ball moves inside it, the rest
standing still. -/
def HasBallLoops : Prop :=
  ∀ (L : Link (𝓡 3) E₃ n) (i : Fin n) (a b : ℝ), IsBallArc L i a b → IsPlaneArc L i a b →
    ∀ f : Link.Isotopy L L, FixesOffArc f i a b →
      (∀ t, ∀ θ ∈ Ioo a b, ‖f.toFun t i θ‖ < 1) → Ψ.map f = 𝟙 _

end FloerLinks.SphereLoops

end
