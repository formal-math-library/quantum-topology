/-
Families of folds of holomorphic functions with flat critical sets.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Family

/-!
# Families of folds with flat critical sets

For each parameter `p` the quadratic function `h y = B p (y - o p) (y - o p)` on the complex
submanifold `X = {y | g (p, y) = 0}` has the fibres `h = -(ρ p (1 - s))²`.  At the time `s = 1` the
fibre becomes singular along the points of `X` with `B p (y - o p) = 0`, across which `h` is a sum
of three squares.

## Main definitions

* `FurtherProofs.SeidelSmith.foldFibre`
* `FurtherProofs.SeidelSmith.IsFold`
-/

open Function Set SeidelSmith.Transport
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {P E W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The fibre at the time `s` of the quadratic function on the submanifold for the parameter
`p`. -/
def foldFibre (g : P × E → W) (B : P → E →L[ℂ] E →L[ℂ] ℂ) (o : P → E) (ρ : P → ℝ) (p : P) (s : ℝ) :
    Set E :=
  {y | g (p, y) = 0 ∧ B p (y - o p) (y - o p) = -((ρ p * (1 - s) : ℝ) : ℂ) ^ 2}

/-- The quadratic functions `B p (y - o p) (y - o p)` on the submanifolds `g (p, ·) = 0` have folds
at the points `(p, k)` of the compact set `K`.  The submanifold is smooth there, `κ (p, ·)` retracts
to the critical set, the form `B p` is minus the sum of the squares of the three coordinates
`N (p, k)` on tangent vectors, and in the fibres at times before `1` the motion of the time lifts
with linear growth. -/
structure IsFold (g : P × E → W) (B : P → E →L[ℂ] E →L[ℂ] ℂ) (o : P → E) (ρ : P → ℝ)
    (κ : P × E → E) (N : P × E → E →L[ℂ] Fin 3 → ℂ) (K : Set (P × E)) : Prop where
  contDiff : ContDiff ℝ ∞ g
  differentiable : ∀ p, Differentiable ℂ fun y => g (p, y)
  contDiff_form : ContDiff ℝ ∞ B
  symm : ∀ p v w, B p v w = B p w v
  contDiff_centre : ContDiff ℝ ∞ o
  contDiff_radius : ContDiff ℝ ∞ ρ
  contDiff_retract : ContDiff ℝ ∞ κ
  form_retract : ∀ z, B z.1 (κ z - o z.1) = 0
  contDiff_coord : ContDiff ℝ ∞ N
  isCompact : IsCompact K
  radius_ne_zero : ∀ z ∈ K, ρ z.1 ≠ 0
  map_eq_zero : ∀ z ∈ K, g z = 0
  retract_eq : ∀ z ∈ K, κ z = z.2
  surjective : ∀ z ∈ K, Surjective (slope g z)
  form_eq : ∀ z ∈ K, ∀ v, slope g z v = 0 → B z.1 v v = -∑ i, N z v i ^ 2
  exists_coord : ∀ z ∈ K, ∀ c, ∃ v, slope g z v = 0 ∧ N z v = c
  form_eq_zero : ∀ z ∈ K, ∀ v, slope g z v = 0 → N z v = 0 → B z.1 v = 0
  coord_eq_zero : ∀ z ∈ K, ∀ v, B z.1 v = 0 → N z v = 0
  exists_lift : ∃ C, ∀ z ∈ K, ∀ s ∈ Ico (0 : ℝ) 1, ∀ y ∈ foldFibre g B o ρ z.1 s,
    ∃ v, slope g (z.1, y) v = 0 ∧ B z.1 (y - o z.1) v = (ρ z.1 ^ 2 * (1 - s) : ℝ) ∧
      ‖v‖ ≤ C * (1 + ‖y‖)

end FurtherProofs.SeidelSmith

end
