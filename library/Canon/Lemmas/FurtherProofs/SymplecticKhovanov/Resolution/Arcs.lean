/-
Bundles of small spheres over arcs between three points.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.CoreCharts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Spheres
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Bundles of spheres over arcs

Three points near zero are the roots of `x ^ 3 + p x - q`.  Over an arc between two of them that
avoids the third there is a sphere of matrices for every projection of rank one, and so a bundle of
spheres over every subset of the fibre over the other points and zero.

## Main definitions

* `SymplecticKhovanov.arcMatrices P p q Γ`: the spheres of matrices.
* `SymplecticKhovanov.arcSet P Ψ p q Γ A`: the bundle of these spheres over `A` in coordinates `Ψ`.
* `SymplecticKhovanov.strandProjection c k`, `SymplecticKhovanov.strandChart c k`: the projections and
  the coordinates, when `c k` is zero.
* `SymplecticKhovanov.arcBundle c k p q Γ A`: the bundle of spheres in these coordinates.
* `SymplecticKhovanov.graphArc f l r`: arcs that are graphs.
* `SymplecticKhovanov.seenFrom k`, `SymplecticKhovanov.triplePoints k η`: the symmetric points as seen
  from one of them, and with two more points near it.
-/

open Matrix FurtherProofs.SeidelSmith SeidelSmith
open scoped Pointwise

noncomputable section

namespace SymplecticKhovanov

/-- The matrices over the arc `Γ`, for the three points that are the roots of `x ^ 3 + p x - q`: the
entry along the kernel of the projection `P` is `-x` for a point `x` of `Γ`, and the mixed blocks have
the same norm. -/
def arcMatrices (P : Matrix (Fin 2) (Fin 2) ℂ) (p q : ℂ) (Γ : Set ℂ) :
    Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {m | ∃ x ∈ Γ, ∃ (b : Matrix (Fin 2) (Fin 2) ℂ) (ζ : Circle), P * b * (1 - P) = b ∧
    (ζ : ℂ) • (blockAdjoint P b * b) = (-(x ^ 3 + p * x - q)) • (1 - P) ∧
    m = -x • (1 - P) + (x ^ 2 + p) • P + b + (ζ : ℂ) • blockAdjoint P b}

/-- The bundle of these spheres over `A`, in the coordinates `Ψ`. -/
def arcSet {V E : Type*} (P : V → Matrix (Fin 2) (Fin 2) ℂ) (Ψ : V × Matrix (Fin 2) (Fin 2) ℂ → E)
    (p q : ℂ) (Γ : Set ℂ) (A : Set V) : Set E :=
  {y | ∃ Q ∈ A, ∃ m ∈ arcMatrices (P Q) p q Γ, y = Ψ (Q, m)}

variable {n : ℕ}

/-- The projection to the kernel of the value at the point of index `k`, when this point is zero. -/
def strandProjection (c : Fin (2 * n) → ℂ) (k : Fin (2 * n)) (Q : Slice n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  rootProjection (place c) 0 (rootWeight c k) Q

/-- The coordinates near the double locus when the point of index `k` is zero. -/
def strandChart (c : Fin (2 * n) → ℂ) (k : Fin (2 * n))
    (z : Slice n × Matrix (Fin 2) (Fin 2) ℂ) : Slice (n + 1) :=
  cubicChart (place c) 0 (rootWeight c k) z

/-- The bundle of these spheres over the subset `A` of the fibre over `c`, when `c k` is zero. -/
def arcBundle (c : Fin (2 * n) → ℂ) (k : Fin (2 * n)) (p q : ℂ) (Γ : Set ℂ) (A : Set (Slice n)) :
    Set (Slice (n + 1)) :=
  arcSet (strandProjection c k) (strandChart c k) p q Γ A

/-- The point of this bundle over `Q` and the end `x` of the arc. -/
def arcPole (c : Fin (2 * n) → ℂ) (k : Fin (2 * n)) (p x : ℂ) (Q : Slice n) : Slice (n + 1) :=
  strandChart c k (Q, -x • (1 - strandProjection c k Q) + (x ^ 2 + p) • strandProjection c k Q)

/-- The arc that is the graph of the function `f` over the interval from `l` to `r`. -/
def graphArc (f : ℝ → ℝ) (l r : ℝ) : Set ℂ :=
  (fun x : ℝ => (⟨x, f x⟩ : ℂ)) '' Set.Icc l r

/-- The segment between zero and `η`, or between `-η` and zero. -/
def sideArc (ε : Bool) (η : ℝ) : Set ℂ :=
  if ε then graphArc 0 0 η else graphArc 0 (-η) 0

/-- The arc `Γ`, or the arc turned by half a circle about zero. -/
def turnedArc (ε : Bool) (Γ : Set ℂ) : Set ℂ :=
  if ε then Γ else -Γ

/-- The symmetric points as seen from the point of index `k`. -/
def seenFrom (k l : Fin (2 * n)) : ℂ :=
  (symmetricPoints n l - symmetricPoints n k : ℝ)

/-- These points, with two more points at the distance `η` on both sides of zero. -/
def triplePoints (k : Fin (2 * n)) (η : ℝ) (l : Fin (2 * (n + 1))) : ℝ :=
  if h : l.val < k then symmetricPoints n ⟨l, by omega⟩ - symmetricPoints n k
  else if l.val = k then -η else if l.val = k + 1 then 0 else if l.val = k + 2 then η
  else symmetricPoints n ⟨l.val - 2, by omega⟩ - symmetricPoints n k

end SymplecticKhovanov
