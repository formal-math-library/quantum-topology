/-
Configurations on a thin ring blown up at clusters of the size of its distance.
-/
import Canon.Lemmas.Jacobi.Invariance.Coordinates
import Canon.Lemmas.Jacobi.Ring.Curve
import Canon.Lemmas.Jacobi.Invariance.Renaming
import Canon.Lemmas.Jacobi.Ring.Pullback
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Patterns of clusters on a thin ring

A pattern gives every vertex an anchor, the first leg of its cluster or else the first vertex, and
every leg the number of laps from its anchor.  The blown up coordinates keep the anchors and
measure every other vertex from its anchor in units of `ε`: legs by the rest of the parameter,
trivalent vertices by the point.  In them the difference of two vertices of a cluster is `ε` times
a function, and that of two clusters a function, both continuously differentiable up to `ε = 0`.

## Main definitions

* `Jacobi.ThinRing.Pattern`, `Jacobi.ThinRing.Pattern.Valid`: the patterns.
* `Jacobi.ThinRing.Pattern.blowUp`: the configuration with given coordinates.
* `Jacobi.ThinRing.Pattern.edgeValue`: the function of an edge.
* `Jacobi.ThinRing.Pattern.density`: the form in the coordinates.
* `Jacobi.ThinRing.Pattern.limitDomain`: the coordinates allowed at `ε = 0`.

This file contains lemmas and auxiliary definitions only.
-/

open Set

noncomputable section

namespace Jacobi.ThinRing

open Convergence (Config configBasis pairForm pair_involutive)

/-- An anchor for every vertex and a number of laps for every leg. -/
structure Pattern (t s n : ℕ) where
  /-- The anchor of the cluster of a vertex. -/
  anchor : Fin t ⊕ Fin s → Fin t ⊕ Fin s
  /-- The laps from the anchor to a leg, plus `n`. -/
  lap : Fin s → Fin (2 * n + 1)

namespace Pattern

variable {t s n : ℕ}

instance : Finite (Pattern t s n) :=
  Finite.of_injective (fun P => (P.anchor, P.lap)) fun P Q h => by
    cases P
    cases Q
    simp_all

/-- The laps from the anchor to a leg. -/
def winding (P : Pattern t s n) (l : Fin s) : ℤ := (P.lap l : ℕ) - (n : ℤ)

/-- The place of a vertex in the list of the legs and then the trivalent vertices. -/
def rank : Fin t ⊕ Fin s → ℕ :=
  Sum.elim (fun i => s + i) fun l => l

/-- An anchor is its own anchor, without laps, and first in its cluster. -/
structure Valid (P : Pattern t s n) : Prop where
  idem : ∀ v, P.anchor (P.anchor v) = P.anchor v
  first : ∀ v, rank (P.anchor v) ≤ rank v
  lap_self : ∀ l, P.anchor (Sum.inr l) = Sum.inr l → P.winding l = 0

variable (P : Pattern t s n)

/-- A vertex that is its own anchor. -/
def IsAnchor (v : Fin t ⊕ Fin s) : Prop := P.anchor v = v

instance (v : Fin t ⊕ Fin s) : Decidable (P.IsAnchor v) :=
  inferInstanceAs (Decidable (P.anchor v = v))

/-- The parameter of the anchor of a leg. -/
def anchorParam (y : Config t s) (l : Fin s) : ℝ :=
  Sum.elim (fun _ => 0) y.1 (P.anchor (Sum.inr l))

/-- The offset of a leg from its anchor in units of the distance. -/
def offset (y : Config t s) (l : Fin s) : ℝ :=
  if P.IsAnchor (Sum.inr l) then 0 else y.1 l

/-- The parameter of a leg at the distance `ε`. -/
def param (ε : ℝ) (y : Config t s) (l : Fin s) : ℝ :=
  if P.IsAnchor (Sum.inr l) then y.1 l
  else P.anchorParam y l + P.winding l * (2 * Real.pi / n) + ε * y.1 l

variable {R : RingData} {t s : ℕ} (P : Pattern t s R.laps)

variable (R) in
/-- The point of an anchor. -/
def basePoint (ε : ℝ) (y : Config t s) : Fin t ⊕ Fin s → Space :=
  Sum.elim y.2 fun l => ringCurve R ε (y.1 l)

/-- The point of a vertex relative to its anchor in units of the distance. -/
def shape (ε : ℝ) (y : Config t s) (v : Fin t ⊕ Fin s) : Space :=
  if P.IsAnchor v then 0
  else Sum.elim y.2 (fun l =>
    stepDifference R (P.winding l) (P.anchorParam y l) (ε * y.1 l) (y.1 l) 1) v

/-- The configuration with given coordinates at the distance `ε`. -/
def blowUp (ε : ℝ) (y : Config t s) : Config t s :=
  (P.param ε y, fun v => if P.IsAnchor (Sum.inl v) then y.2 v
    else basePoint R ε y (P.anchor (Sum.inl v)) + ε • y.2 v)

/-- The function of an edge: in a cluster the difference in units of the distance, else the
difference. -/
def edgeValue (D : Diagram (Fin t) (Fin s)) (ε : ℝ) (y : Config t s)
    (h : HalfEdge (Fin t) (Fin s)) : Space :=
  if P.anchor (Diagram.vertexOf (D.pair h)) = P.anchor (Diagram.vertexOf h) then
    P.shape ε y (Diagram.vertexOf (D.pair h)) - P.shape ε y (Diagram.vertexOf h)
  else (basePoint R ε y (P.anchor (Diagram.vertexOf (D.pair h))) +
      ε • P.shape ε y (Diagram.vertexOf (D.pair h))) -
    (basePoint R ε y (P.anchor (Diagram.vertexOf h)) + ε • P.shape ε y (Diagram.vertexOf h))

/-- The product of the direction forms on the functions of the edges, in the coordinates. -/
def density (D : Diagram (Fin t) (Fin s)) (ε : ℝ) (y : Config t s) : ℝ :=
  ((2 : ℝ) ^ D.edgeTails.card)⁻¹ * pairForm (pair_involutive D)
    (Convergence.mem_iff_pair_notMem (Invariance.isEdgeDirection_edgeTails D))
    (fun h => P.edgeValue D ε y h)
    (fun h => (fderiv ℝ (fun z => P.edgeValue D ε z h) y : Config t s →ₗ[ℝ] Space)) configBasis

/-- The order of the legs at `ε = 0`: by the parameter, then by the offset. -/
def LimitBefore (y : Config t s) (a b : Fin s) : Prop :=
  P.param 0 y a < P.param 0 y b ∨ P.param 0 y a = P.param 0 y b ∧ P.offset y a < P.offset y b

/-- The coordinates allowed at `ε = 0`: parameters inside one period with the cyclic order of the
legs, anchors at different points and each cluster at different points. -/
def limitDomain : Set (Config t s) :=
  {y | (∀ l, P.param 0 y l ∈ Ioo 0 (2 * Real.pi)) ∧
    (∃ r : List (Fin s), r.IsRotated (List.finRange s) ∧ r.Pairwise (P.LimitBefore y)) ∧
    ∀ v w, v ≠ w →
      if P.anchor v = P.anchor w then P.shape 0 y v ≠ P.shape 0 y w
      else basePoint R 0 y (P.anchor v) ≠ basePoint R 0 y (P.anchor w)}

end Pattern

end Jacobi.ThinRing

end
