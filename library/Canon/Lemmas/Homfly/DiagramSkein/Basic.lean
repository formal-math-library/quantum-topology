/-
The framed Homfly skein of oriented link diagrams in a plane surface.
-/
import Canon.Diagram.PlaneMoves
import Canon.Diagram.Projection
import Canon.Lemmas.Homfly.Writhe.Points

/-!
# The skein of link diagrams in a plane surface

Aiston and Morton build the framed Homfly skein of a plane surface from oriented link diagrams in
the surface, up to isotopy and the second and third Reidemeister move.  The skeins
`Homfly.CrossingCurlSkein` and `Homfly.ClosedSkein` are built from framed links over the surface.
This file has the skein of the diagrams, for the comparison.

## Main definitions

* `Homfly.DiagramIn U`: the oriented link diagrams in an open subset `U` of the plane.
* `Homfly.IsotopicIn U D D'`: isotopy of diagrams in `U`.
* `Homfly.ShowsFromAbove g P D`: in a coordinate square the diagram shows a picture of the skein
  relations, seen from above.
* `Homfly.diagramRelators U x v z`, `Homfly.DiagramSkein U x v z`: the relations, and the skein.
* `Homfly.diagramCircleRelators U x v z`: the relations of the trivial circles.
-/

open Diagram Set
open scoped ContDiff Manifold

noncomputable section

namespace Homfly

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The oriented link diagrams in the subset `U` of the plane, with any number of components. -/
abbrev DiagramIn (U : Set R2) : Type :=
  {D : Σ n, PlaneDiagram n // ∀ i t, D.2 i t ∈ U}

variable {U : Set R2} {n : ℕ}

/-- The diagrams `D` and `D'` are isotopic in `U`: an isotopy of the plane that moves only points of
`U` carries the curves of `D` onto the curves of `D'`, with their directions and overcrossings. -/
def IsotopicIn (U : Set R2) (D D' : PlaneDiagram n) : Prop :=
  ∃ (ψ : ℝ → R2 ≃ₘ⟮𝓘(ℝ, R2), 𝓘(ℝ, R2)⟯ R2) (σ : Equiv.Perm (Fin n)) (φ : Fin n → ℝ → ℝ),
    ContDiff ℝ ∞ (fun p : ℝ × R2 => ψ p.1 p.2) ∧ (∀ p, ψ 0 p = p) ∧ (∀ u, ∀ p ∉ U, ψ u p = p) ∧
    (∀ i, IsCircleReparam (φ i)) ∧
    ∀ i t, ψ 1 (D (σ i) (φ i t)) = D' i t ∧ (D.IsOver (σ i) (φ i t) ↔ D'.IsOver i t)

/-- The strands of a diagram: its points, each with the positive multiples of the velocity there,
and with the statement that the curve passes over another one there. -/
def strands (D : PlaneDiagram n) : Set (R2 × R2 × Prop) :=
  {q | ∃ i t, ∃ a > (0 : ℝ), q = (D i t, a • deriv (D i) t, D.IsOver i t)}

/-- The strands of the framed points `P` of a picture in space, seen from above. -/
def fromAbove (P : Set (R3 × R3 × R3)) : Set (R2 × R2 × Prop) :=
  (fun q => (vertProj q.1, vertProj q.2.1,
    ∃ q' ∈ P, vertProj q'.1 = vertProj q.1 ∧ q'.1 2 < q.1 2)) '' P

/-- The standard square of the plane. -/
def standardSquare : Set R2 :=
  {p | ∀ k, |p k| ≤ 3}

/-- The map `g` is an oriented coordinate square in `U`. -/
def IsSquareIn (U : Set R2) (g : R2 → R2) : Prop :=
  ContDiff ℝ ∞ g ∧ (∀ p, 0 < (fderiv ℝ g p).det) ∧ InjOn g standardSquare ∧
    g '' standardSquare ⊆ U

/-- In the coordinate square `g` the diagram `D` is the picture `P`, seen from above. -/
def ShowsFromAbove (g : R2 → R2) (P : Set (R3 × R3 × R3)) (D : PlaneDiagram n) : Prop :=
  strands D ∩ Prod.fst ⁻¹' (g '' standardSquare) =
    (fun q => (g q.1, fderiv ℝ g q.1 q.2.1, q.2.2)) ''
      (fromAbove P ∩ Prod.fst ⁻¹' standardSquare)

/-- Outside the coordinate square `g` the diagrams `D` and `D'` are the same. -/
def SameOff (g : R2 → R2) {m : ℕ} (D : PlaneDiagram n) (D' : PlaneDiagram m) : Prop :=
  strands D \ Prod.fst ⁻¹' (g '' standardSquare) = strands D' \ Prod.fst ⁻¹' (g '' standardSquare)

/-- The diagrams `D` and `D'` differ only inside a round disc in `U`. -/
def DifferInDisc (U : Set R2) (D D' : PlaneDiagram n) : Prop :=
  ∃ c r, Metric.closedBall c r ⊆ U ∧
    ∀ i t, D i t = D' i t ∨ D i t ∈ Metric.closedBall c r ∧ D' i t ∈ Metric.closedBall c r

variable {R : Type*} [CommRing R]

open Finsupp in
/-- The relations between the diagrams in `U`:

* diagrams that are isotopic in `U`, or related by the second or the third Reidemeister move in
  `U`, are equal;
* a curl is `x v⁻¹` times the strand if its crossing is positive, and `x⁻¹ v` times the strand if it
  is negative;
* `x⁻¹ D₁ - x D₂ = z D₃` for diagrams that in one coordinate square in `U` show a positive crossing,
  a negative crossing and its smoothing, and are the same outside. -/
def diagramRelators (U : Set R2) (x v : Rˣ) (z : R) : Set (DiagramIn U →₀ R) :=
  {w | ∃ (n : ℕ) (D D' : PlaneDiagram n) (h : ∀ i t, D i t ∈ U) (h' : ∀ i t, D' i t ∈ U),
    (IsotopicIn U D D' ∨ (D.IsOmega2 D' ∨ D.IsOmega3 D') ∧ DifferInDisc U D D') ∧
      w = single ⟨⟨n, D⟩, h⟩ 1 - single ⟨⟨n, D'⟩, h'⟩ 1} ∪
  {w | ∃ (n : ℕ) (D D' : PlaneDiagram n) (h : ∀ i t, D i t ∈ U) (h' : ∀ i t, D' i t ∈ U),
    ∃ c r i a b s t, D.AddsKink D' c r i a b s t ∧ DifferInDisc U D D' ∧
      w = single ⟨⟨n, D'⟩, h'⟩ 1 -
        single ⟨⟨n, D⟩, h⟩ (((x * v⁻¹) ^ D'.localWrithe (D' i s) : Rˣ) : R)} ∪
  {w | ∃ (g : R2 → R2) (D₁ D₂ D₃ : DiagramIn U), IsSquareIn U g ∧
      ShowsFromAbove g positiveCrossing D₁.1.2 ∧ ShowsFromAbove g negativeCrossing D₂.1.2 ∧
      ShowsFromAbove g orientedSmoothing D₃.1.2 ∧ SameOff g D₁.1.2 D₂.1.2 ∧
      SameOff g D₁.1.2 D₃.1.2 ∧
      w = single D₁ (↑x⁻¹ : R) - single D₂ (x : R) - single D₃ z}

/-- The framed Homfly skein of the oriented link diagrams in `U`. -/
def DiagramSkein (U : Set R2) (x v : Rˣ) (z : R) : Type _ :=
  (DiagramIn U →₀ R) ⧸ Submodule.span R (diagramRelators U x v z)
deriving AddCommGroup, Module R

/-- The element of the skein that a diagram represents. -/
def DiagramSkein.mk (x v : Rˣ) (z : R) (D : DiagramIn U) : DiagramSkein U x v z :=
  Submodule.Quotient.mk (Finsupp.single D 1)

/-- The relations of the trivial circles: a diagram with a small circle, times `z`, is `v⁻¹ - v`
times the diagram without it. -/
def diagramCircleRelators (U : Set R2) (x v : Rˣ) (z : R) : Set (DiagramSkein U x v z) :=
  {a | ∃ (g : R2 → R2) (D D' : DiagramIn U), IsSquareIn U g ∧ ShowsFromAbove g ∅ D.1.2 ∧
    ShowsFromAbove g trivialCircle D'.1.2 ∧ SameOff g D.1.2 D'.1.2 ∧
    a = ((↑v⁻¹ : R) - v) • DiagramSkein.mk x v z D - z • DiagramSkein.mk x v z D'}

/-- The interior of the subset `F` of the complex numbers, as a subset of the plane of the
diagrams. -/
def planeInterior (F : Set ℂ) : Set R2 :=
  {p | (⟨p 0, p 1⟩ : ℂ) ∈ interior F}

/-- The interior of a surface in the plane is open. -/
theorem isOpen_planeInterior (F : Set ℂ) : IsOpen (planeInterior F) := by
  have h : Continuous fun p : R2 => (⟨p 0, p 1⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  exact isOpen_interior.preimage h

variable {F : Set ℂ}

/-- The framed link `L` lies over the diagram `D`: the diagram is its vertical projection, and its
field is vertical, as for the framing by parallel curves of the diagram. -/
def LiesOver (L : ClosedLink F) (D : PlaneDiagram n) : Prop :=
  ∃ K : Knot.Link (𝓡 3) R3 n, D.IsProjectionOf K ∧
    L.1 = ⟨0, n, Fin.elim0, fun j => (fun t => K j (2 * Real.pi * t), fun _ => vertical)⟩

/-- Without regard to the framing, the link `L` has the diagram `D`: an isotopy over `F` carries
its curves to curves with the vertical projection `D`. -/
def HasDiagram (L : ClosedLink F) (D : PlaneDiagram L.1.2.1) : Prop :=
  ∃ G : ℝ → Knot.Link (𝓡 3) R3 L.1.2.1,
    (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) ∧ (∀ u i t, G u i t ∈ thickening F) ∧
    G 0 = L.2.link ∧ D.IsProjectionOf (G 1)

end Homfly
